#!/usr/bin/env python3
"""
Full PostgreSQL Workload Analyzer & Flink CDC Partial Materialization Pipeline.

Consumes an **entire PostgreSQL workload** (DDL + INSERT + UPSERT + UPDATE +
DELETE + TRUNCATE + hundreds of SELECT queries — from .sql files, directories,
or a live PostgreSQL database schema) and:

  1. Parses every statement via `pglast` (`libpg_query`).
  2. Extracts table schemas (`CREATE TABLE`, `ALTER TABLE ... PRIMARY KEY`, or
     live `information_schema` / `pg_index` introspection).
  3. Performs **DML Mutation Inference** per table:
     - Plain `INSERT`-only tables with a timestamp → `appendStream` + `WATERMARK`
       (enables bounded `TUMBLE` windows & `FOR SYSTEM_TIME AS OF` temporal joins).
     - Tables receiving `UPDATE`, `DELETE`, `TRUNCATE`, or `ON CONFLICT DO UPDATE`
       → mutable `versionedTable` (requires Flink retract-capable `streamJoin`,
       `upsertAgg`, and PK-keyed PostgreSQL upsert sinks to maintain exact state).
     - Read-only tables → `versionedTable` lookup or `static`.
  4. Compiles all `SELECT` queries (with deduplication & graceful pass-through)
     via `.lake/build/bin/flink-workload` into one unified Flink SQL DAG.
  5. Writes deployable artifacts (`flink_pipeline.sql`, `pg_sinks.sql`,
     `pg_rewritten.sql`, `workload_report.json`) and optionally materializes &
     verifies the new tables directly against a live PostgreSQL database!
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import pglast
from pglast import ast as pg_ast

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pg_workload_opt import optimize_pg_workload_resilient

TIMESTAMP_NAME_PREFERENCE = (
    "event_time",
    "created_at",
    "occurred_at",
    "ts",
    "timestamp",
    "order_time",
    "updated_at",
)


@dataclass
class TableProfile:
    name: str
    columns: list[dict[str, Any]] = field(default_factory=list)
    primary_key: list[str] = field(default_factory=list)
    inserts: int = 0
    upserts: int = 0
    updates: int = 0
    deletes: int = 0
    truncates: int = 0
    reads: int = 0
    pk_join_targets: int = 0
    inferred_kind: str = "static"
    watermark_col: str | None = None
    flink_strategy: str = ""
    warnings: list[str] = field(default_factory=list)

    @property
    def is_mutable(self) -> bool:
        return (self.upserts + self.updates + self.deletes + self.truncates) > 0

    @property
    def is_append_only(self) -> bool:
        return self.inserts > 0 and not self.is_mutable


def _map_pg_type(type_name: str) -> str:
    t = type_name.lower().strip()
    if t in ("int2", "int4", "int8", "smallint", "integer", "int", "bigint", "serial", "bigserial", "smallserial"):
        return "int64"
    if t in ("float4", "float8", "real", "double precision", "numeric", "decimal"):
        return "double"
    if t in ("bool", "boolean"):
        return "boolean"
    if t in ("timestamp", "timestamptz", "timestamp without time zone", "timestamp with time zone"):
        return "timestamp"
    if t == "date":
        return "date"
    return "text"


def _sval(node: Any) -> str:
    if isinstance(node, pg_ast.String):
        return node.sval
    if isinstance(node, str):
        return node
    return str(node)


def _extract_type_name(tn: pg_ast.TypeName) -> str:
    names = [_sval(n) for n in (tn.names or ())]
    # Strip pg_catalog prefix
    filtered = [n for n in names if n != "pg_catalog"]
    return filtered[-1] if filtered else "text"


def _collect_alias_table_map(node: Any, out: dict[str, str]) -> None:
    if node is None:
        return
    if isinstance(node, pg_ast.RangeVar) and node.relname:
        alias = node.alias.aliasname if node.alias else node.relname
        out[alias] = node.relname
        return
    if isinstance(node, (list, tuple)):
        for x in node:
            _collect_alias_table_map(x, out)
        return
    if isinstance(node, pg_ast.Node):
        for attr in node:
            _collect_alias_table_map(getattr(node, attr, None), out)


def _record_fk_pk_joins(
    node: Any,
    alias_to_table: dict[str, str],
    profiles: dict[str, TableProfile],
) -> None:
    """Detect `t1.fk = t2.pk` join predicates to identify dimension lookup tables."""
    if node is None:
        return
    if isinstance(node, pg_ast.A_Expr) and node.name and _sval(node.name[0]) == "=":
        if isinstance(node.lexpr, pg_ast.ColumnRef) and isinstance(node.rexpr, pg_ast.ColumnRef):
            lparts = [_sval(f) for f in node.lexpr.fields]
            rparts = [_sval(f) for f in node.rexpr.fields]
            if len(lparts) == 2 and len(rparts) == 2:
                lt = alias_to_table.get(lparts[0])
                rt = alias_to_table.get(rparts[0])
                if lt and rt and lt != rt and lt in profiles and rt in profiles:
                    lp, rp = profiles[lt], profiles[rt]
                    l_is_pk = lp.primary_key == [lparts[1]]
                    r_is_pk = rp.primary_key == [rparts[1]]
                    if r_is_pk and not l_is_pk:
                        rp.pk_join_targets += 1
                    elif l_is_pk and not r_is_pk:
                        lp.pk_join_targets += 1
    if isinstance(node, (list, tuple)):
        for x in node:
            _record_fk_pk_joins(x, alias_to_table, profiles)
        return
    if isinstance(node, pg_ast.Node):
        for attr in node:
            _record_fk_pk_joins(getattr(node, attr, None), alias_to_table, profiles)


def introspect_pg_schema(
    database: str = "postgres",
    schema: str = "public",
    host: str | None = None,
    port: int | None = None,
    user: str | None = None,
) -> dict[str, TableProfile]:
    """Introspect live PostgreSQL tables, columns, and primary keys."""
    sql = f"""
    SELECT
        c.table_name,
        c.column_name,
        c.udt_name,
        (c.is_nullable = 'YES') AS is_nullable,
        COALESCE(pk.is_pk, FALSE) AS is_pk
    FROM information_schema.columns c
    JOIN information_schema.tables t
      ON t.table_schema = c.table_schema AND t.table_name = c.table_name
     AND t.table_type = 'BASE TABLE'
    LEFT JOIN (
        SELECT
            cls.relname AS table_name,
            att.attname AS column_name,
            TRUE AS is_pk
        FROM pg_index idx
        JOIN pg_class cls ON cls.oid = idx.indrelid
        JOIN pg_namespace ns ON ns.oid = cls.relnamespace
        JOIN pg_attribute att ON att.attrelid = cls.oid AND att.attnum = ANY(idx.indkey)
        WHERE idx.indisprimary AND ns.nspname = '{schema}'
    ) pk ON pk.table_name = c.table_name AND pk.column_name = c.column_name
    WHERE c.table_schema = '{schema}'
    ORDER BY c.table_name, c.ordinal_position;
    """
    cmd = ["psql", "-d", database, "-t", "-A", "-F", "\t", "-v", "ON_ERROR_STOP=1"]
    if host:
        cmd += ["-h", host]
    if port:
        cmd += ["-p", str(port)]
    if user:
        cmd += ["-U", user]
    proc = subprocess.run(cmd, input=sql, text=True, capture_output=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"PostgreSQL schema introspection failed:\n{proc.stderr}")

    profiles: dict[str, TableProfile] = {}
    for line in proc.stdout.splitlines():
        if not line.strip():
            continue
        tname, cname, udt, is_null, is_pk = line.split("\t")
        prof = profiles.setdefault(tname, TableProfile(name=tname))
        prof.columns.append({
            "name": cname,
            "type": _map_pg_type(udt),
            "nullable": is_null == "t",
        })
        if is_pk == "t" and cname not in prof.primary_key:
            prof.primary_key.append(cname)
    return profiles


def analyze_sql_workload(
    sql_texts: list[str],
    initial_profiles: dict[str, TableProfile] | None = None,
) -> dict[str, Any]:
    """
    Parse one or more SQL scripts containing DDL + INSERT/UPDATE/DELETE/TRUNCATE + SELECT.
    Returns:
      - `profiles`: dict[table_name, TableProfile]
      - `ddl_stmts`: list[str]
      - `dml_stmts`: list[str]
      - `select_stmts`: list[str]
      - `mapping`: CypherLean Mapping dict with inferred `StreamMeta`
      - `has_mutable_tables`: bool
    """
    profiles: dict[str, TableProfile] = dict(initial_profiles or {})
    ddl_stmts: list[str] = []
    dml_stmts: list[str] = []
    select_stmts: list[str] = []

    from pglast.stream import RawStream

    for script in sql_texts:
        # Strip Goose `-- +goose Down` rollback sections if present
        import re
        m_down = re.search(r"^\s*--\s*\+goose\s+Down\b", script, flags=re.IGNORECASE | re.MULTILINE)
        if m_down:
            script = script[: m_down.start()]
        parsed = pglast.parse_sql(script)
        for raw_stmt in parsed:
            stmt = raw_stmt.stmt
            stmt_sql = RawStream()(stmt).strip()
            if stmt_sql.endswith(";"):
                stmt_sql = stmt_sql[:-1].strip()

            if isinstance(stmt, pg_ast.CreateStmt):
                ddl_stmts.append(stmt_sql)
                tname = stmt.relation.relname
                prof = profiles.setdefault(tname, TableProfile(name=tname))
                prof.columns = []
                prof.primary_key = []
                for elt in stmt.tableElts or ():
                    if isinstance(elt, pg_ast.ColumnDef):
                        cname = elt.colname
                        ctype = _map_pg_type(_extract_type_name(elt.typeName))
                        nullable = True
                        for cons in elt.constraints or ():
                            if cons.contype == pglast.enums.ConstrType.CONSTR_NOTNULL:
                                nullable = False
                            elif cons.contype == pglast.enums.ConstrType.CONSTR_PRIMARY:
                                nullable = False
                                if cname not in prof.primary_key:
                                    prof.primary_key.append(cname)
                        prof.columns.append({"name": cname, "type": ctype, "nullable": nullable})
                    elif isinstance(elt, pg_ast.Constraint):
                        if elt.contype == pglast.enums.ConstrType.CONSTR_PRIMARY:
                            for k in elt.keys or ():
                                kname = _sval(k)
                                if kname not in prof.primary_key:
                                    prof.primary_key.append(kname)
                            for c in prof.columns:
                                if c["name"] in prof.primary_key:
                                    c["nullable"] = False

            elif isinstance(stmt, pg_ast.AlterTableStmt):
                ddl_stmts.append(stmt_sql)
                tname = stmt.relation.relname
                prof = profiles.setdefault(tname, TableProfile(name=tname))
                for cmd in stmt.cmds or ():
                    if not isinstance(cmd, pg_ast.AlterTableCmd):
                        continue
                    if cmd.subtype == pglast.enums.AlterTableType.AT_AddColumn and isinstance(cmd.def_, pg_ast.ColumnDef):
                        cname = cmd.def_.colname
                        ctype = _map_pg_type(_extract_type_name(cmd.def_.typeName))
                        nullable = True
                        for cons in cmd.def_.constraints or ():
                            if cons.contype == pglast.enums.ConstrType.CONSTR_NOTNULL:
                                nullable = False
                            elif cons.contype == pglast.enums.ConstrType.CONSTR_PRIMARY:
                                nullable = False
                                if cname not in prof.primary_key:
                                    prof.primary_key.append(cname)
                        if not any(c["name"] == cname for c in prof.columns):
                            prof.columns.append({"name": cname, "type": ctype, "nullable": nullable})
                    elif cmd.subtype == pglast.enums.AlterTableType.AT_DropColumn and cmd.name:
                        prof.columns = [c for c in prof.columns if c["name"] != cmd.name]
                    elif isinstance(cmd.def_, pg_ast.Constraint):
                        if cmd.def_.contype == pglast.enums.ConstrType.CONSTR_PRIMARY:
                            for k in cmd.def_.keys or ():
                                kname = _sval(k)
                                if kname not in prof.primary_key:
                                    prof.primary_key.append(kname)
                            for c in prof.columns:
                                if c["name"] in prof.primary_key:
                                    c["nullable"] = False

            elif isinstance(stmt, pg_ast.InsertStmt):
                dml_stmts.append(stmt_sql)
                tname = stmt.relation.relname
                prof = profiles.setdefault(tname, TableProfile(name=tname))
                is_upsert = (
                    stmt.onConflictClause is not None
                    and stmt.onConflictClause.action == pglast.enums.OnConflictAction.ONCONFLICT_UPDATE
                )
                if is_upsert:
                    prof.upserts += 1
                else:
                    prof.inserts += 1

            elif isinstance(stmt, pg_ast.UpdateStmt):
                dml_stmts.append(stmt_sql)
                tname = stmt.relation.relname
                prof = profiles.setdefault(tname, TableProfile(name=tname))
                prof.updates += 1

            elif isinstance(stmt, pg_ast.DeleteStmt):
                dml_stmts.append(stmt_sql)
                tname = stmt.relation.relname
                prof = profiles.setdefault(tname, TableProfile(name=tname))
                prof.deletes += 1

            elif isinstance(stmt, pg_ast.TruncateStmt):
                dml_stmts.append(stmt_sql)
                for rel in stmt.relations or ():
                    if isinstance(rel, pg_ast.RangeVar) and rel.relname:
                        prof = profiles.setdefault(rel.relname, TableProfile(name=rel.relname))
                        prof.truncates += 1

            elif isinstance(stmt, pg_ast.SelectStmt):
                select_stmts.append(stmt_sql)
                alias_to_table: dict[str, str] = {}
                _collect_alias_table_map(stmt, alias_to_table)
                for tname in set(alias_to_table.values()):
                    if tname in profiles:
                        profiles[tname].reads += 1
                _record_fk_pk_joins(stmt, alias_to_table, profiles)

            elif isinstance(stmt, (pg_ast.IndexStmt, pg_ast.ViewStmt)):
                ddl_stmts.append(stmt_sql)

    # Infer Flink StreamMeta & strategy per table from observed DML profile
    tables_mapping: list[dict[str, Any]] = []
    has_mutable_tables = False
    has_mutable_dims = False

    for tname, prof in profiles.items():
        ts_cols = [c["name"] for c in prof.columns if c["type"] == "timestamp"]
        best_ts: str | None = None
        for pref in TIMESTAMP_NAME_PREFERENCE:
            if pref in ts_cols:
                best_ts = pref
                break
        if best_ts is None and ts_cols:
            best_ts = ts_cols[0]

        if prof.is_mutable:
            has_mutable_tables = True
            has_mutable_dims = True
            prof.inferred_kind = "versionedTable"
            prof.watermark_col = best_ts
            if not prof.primary_key:
                prof.warnings.append(
                    f"Table '{tname}' receives UPDATE/DELETE but has no PRIMARY KEY; "
                    f"set REPLICA IDENTITY FULL in Postgres or add a PK for Flink CDC."
                )
                prof.flink_strategy = "mutable-no-pk (kept in Postgres unless PK added)"
            else:
                prof.flink_strategy = (
                    "mutable CDC (postgres-cdc → retract streamJoin + upsertAgg + PK-upsert sink)"
                )
        elif prof.pk_join_targets > 0 and prof.primary_key:
            prof.inferred_kind = "versionedTable"
            prof.watermark_col = best_ts
            prof.flink_strategy = (
                f"append-only dimension (looked up by PK {prof.pk_join_targets}x → FOR SYSTEM_TIME AS OF temporalJoin)"
            )
        elif prof.is_append_only:
            prof.inferred_kind = "appendStream"
            prof.watermark_col = best_ts
            if best_ts:
                prof.flink_strategy = (
                    f"append-only fact stream (WATERMARK on {best_ts} → bounded TUMBLE + temporalJoin)"
                )
            else:
                prof.flink_strategy = (
                    "append-only fact stream (no timestamp column → PK-keyed upsertAgg / streamJoin)"
                )
        else:
            # Read-only / never mutated in workload
            if prof.primary_key:
                prof.inferred_kind = "versionedTable"
                prof.watermark_col = best_ts
                prof.flink_strategy = (
                    "read-only dimension (postgres-cdc initial snapshot → temporal/stream lookup)"
                )
            else:
                prof.inferred_kind = "static"
                prof.watermark_col = None
                prof.flink_strategy = "static (PostgreSQL-only, no PK)"

        stream_meta: dict[str, Any] = {
            "kind": prof.inferred_kind,
            "primaryKey": prof.primary_key,
        }
        if prof.watermark_col is not None:
            out_of_order = 5000 if prof.inferred_kind == "appendStream" else 0
            stream_meta["watermark"] = {
                "column": prof.watermark_col,
                "outOfOrdernessMs": out_of_order,
            }

        tables_mapping.append({
            "name": prof.name,
            "columns": prof.columns,
            "stream": stream_meta,
        })

    mapping = {
        "nodes": [],
        "edges": [],
        "computed": [],
        "tables": tables_mapping,
    }
    return {
        "profiles": profiles,
        "ddl_stmts": ddl_stmts,
        "dml_stmts": dml_stmts,
        "select_stmts": select_stmts,
        "mapping": mapping,
        "has_mutable_tables": has_mutable_tables,
        "has_mutable_dims": has_mutable_dims,
    }


def compile_full_workload(
    sql_texts: list[str],
    initial_profiles: dict[str, TableProfile] | None = None,
    sink_prefix: str = "mat_fw_",
    tumble_window_ms: int = 60000,
    pg_host: str = "localhost",
    pg_port: int = 5432,
    pg_database: str = "postgres",
    pg_schema: str = "public",
    target: str = "postgres",
    exact_current_state: bool | None = None,
    max_shapes: int | None = None,
    min_frequency: int = 1,
    soft_delete: bool = False,
    state_ttl: str | None = None,
    skip_single_table_project: bool = True,
    max_stream_join_depth: int = 2,
    keep_left_joins_in_pg: bool = True,
) -> dict[str, Any]:
    """Analyze a full DML + SELECT PostgreSQL workload and compile the optimal Flink DAG.

    When `soft_delete=True`, fact tables with soft-delete columns (`deleted_at` / `is_deleted`)
    and a timestamp watermark are planned as append-only streams (`FOR SYSTEM_TIME AS OF`
    temporal joins + `AppendOnlyTopNFunction` = `O(K)` state) rather than retracting stream joins.
    """
    analysis = analyze_sql_workload(sql_texts, initial_profiles=initial_profiles)
    if soft_delete:
        # Promote soft-delete fact tables (with a timestamp column and no hard DELETEs) to appendStream
        # so Flink uses bounded `FOR SYSTEM_TIME AS OF` temporal joins and `AppendOnlyTopN` (O(K) state)!
        soft_cols = {"deleted_at", "is_deleted", "archived_at"}
        for tbl_meta in analysis["mapping"]["tables"]:
            prof = analysis["profiles"].get(tbl_meta["name"])
            if prof is None:
                continue
            cnames = {c["name"].lower() for c in prof.columns}
            if prof.deletes == 0 and (cnames & soft_cols) and prof.watermark_col and prof.pk_join_targets == 0:
                tbl_meta["stream"]["kind"] = "appendStream"
                tbl_meta["stream"]["watermark"] = {
                    "column": prof.watermark_col,
                    "outOfOrdernessMs": 5000,
                }
                prof.inferred_kind = "appendStream"
                prof.flink_strategy = (
                    f"soft-delete appendStream (WATERMARK on {prof.watermark_col} → bounded temporalJoin + O(K) AppendOnlyTopN)"
                )

    use_exact_current = (
        (False if soft_delete else analysis["has_mutable_dims"])
        if exact_current_state is None
        else exact_current_state
    )

    compiled = optimize_pg_workload_resilient(
        analysis["mapping"],
        analysis["select_stmts"],
        config={
            "sinkPrefix": sink_prefix,
            "tumbleWindowMs": tumble_window_ms,
            "allowUpsertAgg": True,
            "allowMutableDrive": True,
            "exactCurrentState": use_exact_current,
            "mergeDisjunctiveFilters": True,
            "skipSingleTableProject": skip_single_table_project,
            "maxStreamJoinDepth": max_stream_join_depth,
            "keepLeftJoinsInPg": keep_left_joins_in_pg,
            "optimizeSql": True,
            "source": "postgres-cdc",
            "pgHost": pg_host,
            "pgPort": pg_port,
            "pgDatabase": pg_database,
            "pgSchema": pg_schema,
            "target": target,
        },
        max_shapes=max_shapes,
        min_frequency=min_frequency,
    )
    if state_ttl:
        cfg_stmts = [
            s for s in compiled.get("flinkConfigStatements", [])
            if "table.exec.state.ttl" not in s
        ]
        cfg_stmts.append(f"SET 'table.exec.state.ttl' = '{state_ttl}';")
        compiled["flinkConfigStatements"] = cfg_stmts
    if soft_delete:
        # Append partial indexes `WHERE "deleted_at" IS NULL` on PostgreSQL sinks that carry `deleted_at`
        extra_ddls = []
        for ddl in compiled.get("targetSinkDDLs", []):
            extra_ddls.append(ddl)
            if '"deleted_at"' in ddl and "CREATE TABLE" in ddl:
                import re as _re
                m_tbl = _re.search(r'CREATE TABLE IF NOT EXISTS\s+"([^"]+)"', ddl)
                if m_tbl:
                    sname = m_tbl.group(1)
                    extra_ddls.append(
                        f'CREATE INDEX IF NOT EXISTS "idx_{sname}_active" ON "{sname}" ("deleted_at") WHERE "deleted_at" IS NULL;'
                    )
        compiled["targetSinkDDLs"] = extra_ddls
    return {
        "analysis": analysis,
        "compiled": compiled,
        "exactCurrentState": use_exact_current,
        "softDelete": soft_delete,
    }


def write_workload_artifacts(result: dict[str, Any], out_dir: Path) -> None:
    """Write deployable Flink SQL, PostgreSQL sink DDLs, rewritten queries, and JSON report."""
    out_dir.mkdir(parents=True, exist_ok=True)
    comp = result["compiled"]
    analysis = result["analysis"]

    # 1. Unified Flink SQL pipeline
    flink_parts: list[str] = [
        "-- ============================================================================",
        "-- Generated Flink SQL CDC Partial Materialization Pipeline",
        f"-- Queries: {comp['stats']['totalQueries']} ({comp['stats']['compiledQueries']} compiled, "
        f"{comp['stats']['uniqueCompiledShapes']} unique shapes, {comp['stats']['passthroughQueries']} passthrough)",
        f"-- DAG: {comp['dagNodes']} nodes → {comp['dagSinks']} coalesced sinks",
        "-- ============================================================================\n",
        "-- 0. Flink Runtime & RocksDB State-Hygiene Configuration",
        *comp.get("flinkConfigStatements", []),
        "\n-- 1. Postgres-CDC Source Tables",
        *comp["flinkSourceDDLs"],
        "\n-- 2. Shared Intermediate Views (CSE)",
        *comp["flinkViewDDLs"],
        "\n-- 3. Materialized Sink Tables",
        *comp["flinkSinkDDLs"],
    ]
    if comp["flinkStatementSet"]:
        flink_parts += ["\n-- 4. Unified Statement Set", comp["flinkStatementSet"]]
    (out_dir / "flink_pipeline.sql").write_text("\n\n".join(flink_parts) + "\n")

    # 2. Target PostgreSQL sink DDLs + auto-indexes
    (out_dir / "pg_sinks.sql").write_text("\n\n".join(comp["targetSinkDDLs"]) + "\n")

    # 3. Rewritten PostgreSQL serving queries
    rewritten_lines = [
        f"-- Query {i + 1}\n{sql.rstrip(';')};"
        for i, sql in enumerate(comp["residualQueries"])
    ]
    (out_dir / "pg_rewritten.sql").write_text("\n\n".join(rewritten_lines) + "\n")

    # 4. Human & machine-readable workload report
    report = {
        "stats": comp["stats"],
        "dagNodes": comp["dagNodes"],
        "dagSinks": comp["dagSinks"],
        "exactCurrentState": result["exactCurrentState"],
        "dmlSummary": {
            "ddlStatements": len(analysis["ddl_stmts"]),
            "dmlStatements": len(analysis["dml_stmts"]),
            "selectStatements": len(analysis["select_stmts"]),
        },
        "tables": {
            name: {
                "primaryKey": p.primary_key,
                "inserts": p.inserts,
                "upserts": p.upserts,
                "updates": p.updates,
                "deletes": p.deletes,
                "truncates": p.truncates,
                "reads": p.reads,
                "inferredKind": p.inferred_kind,
                "watermarkCol": p.watermark_col,
                "flinkStrategy": p.flink_strategy,
                "warnings": p.warnings,
            }
            for name, p in analysis["profiles"].items()
        },
        "sinks": comp.get("sinkSummaries", []),
        "passthroughReasons": comp.get("passthroughReasons", []),
    }
    (out_dir / "workload_report.json").write_text(json.dumps(report, indent=2) + "\n")


def apply_sinks_to_postgres(
    compiled: dict[str, Any],
    database: str = "postgres",
    schema: str = "public",
    drop_existing: bool = True,
) -> None:
    """Create the materialized tables + auto-indexes and populate them in PostgreSQL."""
    stmts: list[str] = [f"SET search_path TO {schema};"]
    if drop_existing:
        for s in compiled.get("sinkSummaries", []):
            stmts.append(f'DROP TABLE IF EXISTS "{s["tableName"]}" CASCADE;')
    stmts.extend(compiled["targetSinkDDLs"])
    stmts.extend(compiled["backfillSqls"])
    stmts.append("ANALYZE;")
    proc = subprocess.run(
        ["psql", "-d", database, "-v", "ON_ERROR_STOP=1", "-q"],
        input="\n".join(stmts),
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Failed applying materialized tables to PostgreSQL:\n{proc.stderr}")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Analyze a full PostgreSQL DML+SELECT workload and compile an optimal Flink CDC DAG."
    )
    parser.add_argument("inputs", nargs="+", help="SQL file(s) or directories containing the PostgreSQL workload")
    parser.add_argument("--out-dir", type=Path, default=Path("build/flink_workload"), help="Output directory for generated SQL & report")
    parser.add_argument("--pg-database", default="postgres")
    parser.add_argument("--pg-schema", default="public")
    parser.add_argument("--pg-host", default="localhost")
    parser.add_argument("--pg-port", type=int, default=5432)
    parser.add_argument("--introspect-pg", action="store_true", help="Introspect table schemas from live PostgreSQL")
    parser.add_argument("--apply-pg", action="store_true", help="Create & populate the materialized sink tables in PostgreSQL")
    parser.add_argument("--sink-prefix", default="mat_fw_")
    parser.add_argument("--tumble-ms", type=int, default=60000)
    parser.add_argument("--target", default="postgres", choices=["postgres", "iceberg-duckdb", "iceberg-trino", "kafka-ksql"])
    parser.add_argument("--max-shapes", type=int, default=None, help="Cost-based budget: materialize at most N highest-impact query shapes")
    parser.add_argument("--min-frequency", type=int, default=1, help="Only materialize query shapes appearing at least K times")
    parser.add_argument("--soft-delete", action="store_true", help="Treat soft-delete fact tables as appendStream (enables bounded temporalJoin + O(K) AppendOnlyTopN)")
    parser.add_argument("--state-ttl", type=str, default=None, help="Override Flink table.exec.state.ttl (e.g. '7 d', '24 h')")
    args = parser.parse_args()

    sql_texts: list[str] = []
    for inp in args.inputs:
        p = Path(inp)
        if p.is_dir():
            for f in sorted(p.glob("*.sql")):
                sql_texts.append(f.read_text())
        else:
            sql_texts.append(p.read_text())

    init_profiles = (
        introspect_pg_schema(args.pg_database, args.pg_schema, args.pg_host, args.pg_port)
        if args.introspect_pg
        else None
    )

    res = compile_full_workload(
        sql_texts,
        initial_profiles=init_profiles,
        sink_prefix=args.sink_prefix,
        tumble_window_ms=args.tumble_ms,
        pg_host=args.pg_host,
        pg_port=args.pg_port,
        pg_database=args.pg_database,
        pg_schema=args.pg_schema,
        target=args.target,
        max_shapes=args.max_shapes,
        min_frequency=args.min_frequency,
        soft_delete=args.soft_delete,
        state_ttl=args.state_ttl,
    )
    write_workload_artifacts(res, args.out_dir)

    comp = res["compiled"]
    analysis = res["analysis"]
    print(f"Analyzed {len(analysis['ddl_stmts'])} DDL, {len(analysis['dml_stmts'])} DML, {len(analysis['select_stmts'])} SELECT statements.")
    print(f"Compiled {comp['stats']['compiledQueries']}/{comp['stats']['totalQueries']} queries "
          f"({comp['stats']['uniqueCompiledShapes']} unique shapes, {comp['stats']['passthroughQueries']} passthrough) "
          f"in {comp['stats']['compileMs']:.1f} ms → {comp['dagNodes']} Flink DAG nodes, {comp['dagSinks']} coalesced sinks.")
    print("\nInferred Table Mutation Profiles:")
    for name, p in analysis["profiles"].items():
        print(f"  {name:<20} INS={p.inserts:<4} UPS={p.upserts:<3} UPD={p.updates:<3} DEL={p.deletes:<3} READ={p.reads:<4} → {p.flink_strategy}")
    print(f"\nArtifacts written to: {args.out_dir}/")

    if args.apply_pg:
        apply_sinks_to_postgres(comp, database=args.pg_database, schema=args.pg_schema)
        print(f"Materialized {comp['dagSinks']} tables + auto-indexes into PostgreSQL ({args.pg_database}.{args.pg_schema}).")


if __name__ == "__main__":
    main()
