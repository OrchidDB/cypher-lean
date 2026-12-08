#!/usr/bin/env python3
"""
Config-driven Flink partial-materialization planner for a PostgreSQL application.

    .venv/bin/python tools/flink_plan.py --config path/to/flink_plan.yaml

Reads one YAML config (connections + where the workload lives), analyzes the whole
application workload, compiles the SELECT queries through the Lean `flink-workload`
lowering, and writes a deployable bundle:

  pg_setup.sql        REPLICA IDENTITY FULL for captured tables (UPDATE/DELETE carry
                      before-images, so Flink retracts exactly and needs no
                      ChangelogNormalize state) + one publication shared by all slots.
  flink_pipeline.sql  Flink SQL job: postgres-cdc sources (one logical replication slot
                      per captured table, pgoutput) with event-time watermarks, shared
                      views, JDBC sinks, one STATEMENT SET.
  pg_sinks.sql        PostgreSQL DDL + indexes for the materialized tables.
  queries/...         The application's sqlc query files, mirrored: each SELECT that
                      a materialized table serves faster is rewritten to read it
                      (named parameters preserved); every other statement is unchanged.
  workload_report.json  Per-table event-time classification, per-sink state profile,
                      per-query decision (materialized / source tables + reason).

Event-time model (what makes the plan production-safe):
  * Column-level mutability is inferred from every runtime writer: sqlc query files,
    inline SQL in application code (Go / Python string literals), and trigger / function
    bodies. Migration DML is history, not workload, and is ignored.
  * appendStream: insert-only tables (never updated / deleted at runtime) with a NOT NULL
    insert-time column -> WATERMARK with bounded out-of-orderness.
  * Every row has an event time (EVENT_TIME.md): event tables (rows never updated) their insert
    time, state tables (versioned by primary key) the time of their latest change.
  * Joins: a query drives from an event table; the state tables it reaches on their primary key
    decorate it as of its event time (event-time temporal joins, FOR SYSTEM_TIME AS OF). Two
    event tables join by a bounded interval join. A regular join keeps both sides in state, so
    it never keeps an event table's rows unless project.retention bounds them (a STATE_TTL
    hint); otherwise the join is served by PostgreSQL over the materialized rows.
  * A sink is emitted only when it beats PostgreSQL serving the query from its source
    tables (aggregates, append-only Top-N, cross-table filter/order over a temporal join).
"""

from __future__ import annotations

import argparse
import fnmatch
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import pglast
import yaml
from pglast import ast as pg_ast
from pglast import enums as pg_enums
from pglast.stream import RawStream

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pg_workload_opt import optimize_pg_workload_resilient  # noqa: E402

ALL = "*"  # sentinel: every column of the table may change

# Columns that record a row's last change (preferred event time of state tables, in order).
UPDATE_TIME_NAMES = (
    "event_time", "updated_at", "modified_at", "modified", "updated", "last_modified",
    "last_updated", "last_modified_at", "changed_at",
)
# Name of the column proposed for tables without a usable event time.
PROPOSED_EVENT_TIME = "event_time"

INSERT_TIME_NAMES = (
    "event_time", "occurred_at", "recorded_at", "observed_at", "created_at", "created",
    "inserted_at", "ts", "timestamp", "received_at", "started_at", "at",
    "uploaded_at", "completed_at", "verified_at", "acked_at", "cancelled_at",
    "added_at", "assigned_at", "logged_at", "captured_at", "sent_at", "published_at",
    "decided_at", "evaluated_at", "detected_at", "queued_at", "arrived_at",
    "reversed_at", "approved_at", "reviewed_at", "submitted_at", "signed_at",
    "closed_at", "resolved_at",
)

TRIGGER_TYPE_INSERT = 1 << 2
TRIGGER_TYPE_DELETE = 1 << 3
TRIGGER_TYPE_UPDATE = 1 << 4
TRIGGER_TYPE_TRUNCATE = 1 << 5


# --------------------------------------------------------------------------- config

def load_config(path: Path) -> dict[str, Any]:
    cfg = yaml.safe_load(path.read_text()) or {}
    base = path.resolve().parent
    proj = cfg.setdefault("project", {})
    root = Path(proj.get("root", ".")).expanduser()
    if not root.is_absolute():
        root = (base / root).resolve()
    proj["root"] = root
    out = Path(cfg.get("output", {}).get("dir", "generated")).expanduser()
    if not out.is_absolute():
        out = (base / out).resolve()
    cfg.setdefault("output", {})["dir"] = out
    for key in ("source", "sink", "flink", "policy", "stats", "rules"):
        cfg.setdefault(key, {})
    return cfg


def _resolve_paths(root: Path, entries: list[str]) -> list[Path]:
    return [(root / e).resolve() if not Path(e).is_absolute() else Path(e) for e in entries]


def _iter_files(paths: list[Path], suffixes: tuple[str, ...], excludes: list[str], root: Path) -> list[Path]:
    out: list[Path] = []
    for p in paths:
        cands = [p] if p.is_file() else sorted(x for x in p.rglob("*") if x.is_file())
        for f in cands:
            if not f.name.endswith(suffixes):
                continue
            rel = str(f.relative_to(root)) if f.is_relative_to(root) else str(f)
            if any(fnmatch.fnmatch(rel, pat) for pat in excludes):
                continue
            out.append(f)
    return out


# --------------------------------------------------------------------------- model

@dataclass
class TableInfo:
    name: str
    columns: list[dict[str, Any]] = field(default_factory=list)
    primary_key: list[str] = field(default_factory=list)
    mutable: set[str] | str = field(default_factory=set)   # set of columns, or ALL
    hard_deletes: bool = False
    inserts: int = 0
    writers: set[str] = field(default_factory=set)
    kind: str = "static"
    time_col: str | None = None
    retention_ms: int | None = None
    est_rows: int | None = None
    distinct: dict[str, int] = field(default_factory=dict)
    # Plain-column btree-usable indexes (PK, UNIQUE, CREATE INDEX without WHERE), by name;
    # an index's columns stop at its first expression key.
    indexes: dict[str, list[str]] = field(default_factory=dict)
    notes: list[str] = field(default_factory=list)
    # Columns each runtime UPDATE path sets (ALL: unknown), by writer; columns BEFORE UPDATE
    # triggers assign on every update.
    update_sets: list[tuple[str, set[str] | str]] = field(default_factory=list)
    trigger_sets: set[str] = field(default_factory=set)
    # Event time: ("column", c) | ("coalesce", (update_col, insert_col)) | ("proposed", c) | None
    event_time: tuple[str, Any] | None = None
    event_time_reason: str = ""

    def col(self, name: str) -> dict[str, Any] | None:
        return next((c for c in self.columns if c["name"] == name), None)

    def mark_mutable(self, cols: list[str] | str, origin: str) -> None:
        self.writers.add(origin)
        if origin.startswith("trigger "):
            self.trigger_sets |= set(cols) if cols != ALL else set()
        else:
            self.update_sets.append((origin, ALL if cols == ALL else set(cols)))
        if self.mutable == ALL:
            return
        if cols == ALL:
            self.mutable = ALL
        else:
            self.mutable |= set(cols)


@dataclass
class QueryStmt:
    file: Path
    name: str | None
    sqlc_kind: str | None
    start: int          # character offset in the file (pglast offsets are characters)
    end: int
    sql: str


def _sval(node: Any) -> str:
    if isinstance(node, pg_ast.String):
        return node.sval
    return str(node)


def _map_pg_type(type_name: str, is_array: bool) -> str:
    if is_array:
        return "text"
    t = type_name.lower()
    if t in ("int2", "int4", "int8", "smallint", "integer", "int", "bigint", "serial", "bigserial", "smallserial"):
        return "int64"
    if t in ("float4", "float8", "real", "double precision", "numeric", "decimal"):
        return "double"
    if t in ("bool", "boolean"):
        return "boolean"
    if t in ("timestamp", "timestamptz"):
        return "timestamp"
    if t == "date":
        return "date"
    return "text"


def _type_of(tn: pg_ast.TypeName) -> tuple[str, bool]:
    names = [_sval(n) for n in (tn.names or ()) if _sval(n) != "pg_catalog"]
    return (names[-1] if names else "text", bool(tn.arrayBounds))


def _sql_type(tn: pg_ast.TypeName) -> str:
    """Declared type as PostgreSQL spells it (`uuid`, `timestamptz`, `numeric(12, 2)`, `text[]`)."""
    sql = re.sub(r"^pg_catalog\.", "", RawStream()(tn).strip())
    return {"serial": "integer", "bigserial": "bigint", "smallserial": "smallint",
            "serial4": "integer", "serial8": "bigint", "serial2": "smallint"}.get(sql.lower(), sql)


def _strip_goose_down(text: str) -> str:
    m = re.search(r"^\s*--\s*\+goose\s+Down\b", text, flags=re.IGNORECASE | re.MULTILINE)
    return text[: m.start()] if m else text


# --------------------------------------------------------------------------- schema

class Workload:
    def __init__(self) -> None:
        self.tables: dict[str, TableInfo] = {}
        self.views: dict[str, Any] = {}                 # view name -> pg_ast.SelectStmt
        self.functions: dict[str, str] = {}             # name -> body
        self.triggers: list[tuple[str, str, int]] = []  # (table, function, events)
        # (child, child_cols, parent, parent_cols, on_delete, on_update); actions per pg: c/n/d/a/r
        self.fks: list[tuple[str, list[str], str, list[str], str, str]] = []
        self.queries: list[QueryStmt] = []
        self.warnings: list[str] = []
        self.statistics: dict[str, Any] = {"tables": [], "relationships": []}
        self.runtime_dml = 0

    def table(self, name: str) -> TableInfo:
        return self.tables.setdefault(name, TableInfo(name=name))

    # ---- DDL
    def apply_schema_file(self, path: Path) -> None:
        text = _strip_goose_down(path.read_text())
        try:
            stmts = pglast.parse_sql(text)
        except pglast.parser.ParseError as exc:
            self.warnings.append(f"{path}: schema parse error: {exc}")
            return
        for raw in stmts:
            self._apply_ddl(raw.stmt, path)

    def _apply_ddl(self, stmt: Any, path: Path) -> None:
        if isinstance(stmt, pg_ast.ViewStmt) and stmt.view is not None and isinstance(stmt.query, pg_ast.SelectStmt):
            self.views[stmt.view.relname] = stmt.query
            return
        if isinstance(stmt, pg_ast.DropStmt) and stmt.removeType == pg_enums.ObjectType.OBJECT_VIEW:
            for obj in stmt.objects or ():
                names = [_sval(n) for n in obj] if isinstance(obj, (list, tuple)) else [_sval(obj)]
                if names:
                    self.views.pop(names[-1], None)
            return
        if isinstance(stmt, pg_ast.CreateStmt):
            t = TableInfo(name=stmt.relation.relname)
            self.tables[t.name] = t
            for elt in stmt.tableElts or ():
                if isinstance(elt, pg_ast.ColumnDef):
                    self._add_column(t, elt)
                elif isinstance(elt, pg_ast.Constraint) and elt.contype == pg_enums.ConstrType.CONSTR_PRIMARY:
                    self._set_pk(t, [_sval(k) for k in elt.keys or ()])
                elif isinstance(elt, pg_ast.Constraint) and elt.contype == pg_enums.ConstrType.CONSTR_UNIQUE:
                    t.indexes[elt.conname or f"{t.name}_uq{len(t.indexes)}"] = [_sval(k) for k in elt.keys or ()]
                elif isinstance(elt, pg_ast.Constraint) and elt.contype == pg_enums.ConstrType.CONSTR_FOREIGN:
                    self._add_fk(t.name, None, elt)
        elif isinstance(stmt, pg_ast.AlterTableStmt) and stmt.relation is not None:
            t = self.tables.get(stmt.relation.relname)
            if t is None:
                return
            for cmd in stmt.cmds or ():
                if not isinstance(cmd, pg_ast.AlterTableCmd):
                    continue
                st = cmd.subtype
                if st == pg_enums.AlterTableType.AT_AddColumn and isinstance(cmd.def_, pg_ast.ColumnDef):
                    if t.col(cmd.def_.colname) is None:
                        self._add_column(t, cmd.def_)
                elif st == pg_enums.AlterTableType.AT_DropColumn and cmd.name:
                    t.columns = [c for c in t.columns if c["name"] != cmd.name]
                    t.indexes = {n: cs for n, cs in t.indexes.items() if cmd.name not in cs}
                    t.primary_key = [k for k in t.primary_key if k != cmd.name]
                elif st == pg_enums.AlterTableType.AT_AlterColumnType and cmd.name and isinstance(cmd.def_, pg_ast.ColumnDef):
                    c = t.col(cmd.name)
                    if c is not None and cmd.def_.typeName is not None:
                        c["type"] = _map_pg_type(*_type_of(cmd.def_.typeName))
                        c["sqlType"] = _sql_type(cmd.def_.typeName)
                elif st == pg_enums.AlterTableType.AT_SetNotNull and cmd.name:
                    c = t.col(cmd.name)
                    if c is not None:
                        c["nullable"] = False
                elif st == pg_enums.AlterTableType.AT_DropNotNull and cmd.name:
                    c = t.col(cmd.name)
                    if c is not None and cmd.name not in t.primary_key:
                        c["nullable"] = True
                elif isinstance(cmd.def_, pg_ast.Constraint) and cmd.def_.contype == pg_enums.ConstrType.CONSTR_PRIMARY:
                    self._set_pk(t, [_sval(k) for k in cmd.def_.keys or ()])
                elif isinstance(cmd.def_, pg_ast.Constraint) and cmd.def_.contype == pg_enums.ConstrType.CONSTR_UNIQUE:
                    t.indexes[cmd.def_.conname or f"{t.name}_uq{len(t.indexes)}"] = [_sval(k) for k in cmd.def_.keys or ()]
                elif isinstance(cmd.def_, pg_ast.Constraint) and cmd.def_.contype == pg_enums.ConstrType.CONSTR_FOREIGN:
                    self._add_fk(t.name, None, cmd.def_)
        elif isinstance(stmt, pg_ast.IndexStmt) and stmt.relation is not None:
            t = self.tables.get(stmt.relation.relname)
            if t is not None and stmt.whereClause is None and (stmt.accessMethod or "btree") == "btree":
                cols: list[str] = []
                for el in stmt.indexParams or ():
                    if not isinstance(el, pg_ast.IndexElem) or not el.name:
                        break
                    cols.append(el.name)
                if cols:
                    t.indexes[stmt.idxname or f"{t.name}_idx{len(t.indexes)}"] = cols
        elif isinstance(stmt, pg_ast.DropStmt) and stmt.removeType == pg_enums.ObjectType.OBJECT_INDEX:
            for obj in stmt.objects or ():
                parts = [_sval(x) for x in obj] if isinstance(obj, (list, tuple)) else [_sval(obj)]
                for t in self.tables.values():
                    t.indexes.pop(parts[-1], None)
        elif isinstance(stmt, pg_ast.DropStmt) and stmt.removeType == pg_enums.ObjectType.OBJECT_TABLE:
            for obj in stmt.objects or ():
                parts = [_sval(x) for x in obj] if isinstance(obj, (list, tuple)) else [_sval(obj)]
                self.tables.pop(parts[-1], None)
        elif isinstance(stmt, pg_ast.RenameStmt):
            if stmt.renameType == pg_enums.ObjectType.OBJECT_TABLE and stmt.relation is not None:
                t = self.tables.pop(stmt.relation.relname, None)
                if t is not None:
                    t.name = stmt.newname
                    self.tables[t.name] = t
            elif stmt.renameType == pg_enums.ObjectType.OBJECT_COLUMN and stmt.relation is not None:
                t = self.tables.get(stmt.relation.relname)
                if t is not None:
                    c = t.col(stmt.subname)
                    if c is not None:
                        c["name"] = stmt.newname
                    t.primary_key = [stmt.newname if k == stmt.subname else k for k in t.primary_key]
                    t.indexes = {n: [stmt.newname if k == stmt.subname else k for k in cs] for n, cs in t.indexes.items()}
            elif stmt.renameType == pg_enums.ObjectType.OBJECT_INDEX and stmt.relation is not None:
                for t in self.tables.values():
                    if stmt.relation.relname in t.indexes:
                        t.indexes[stmt.newname] = t.indexes.pop(stmt.relation.relname)
        elif isinstance(stmt, pg_ast.CreateFunctionStmt):
            name = _sval(stmt.funcname[-1])
            body = ""
            for opt in stmt.options or ():
                if isinstance(opt, pg_ast.DefElem) and opt.defname == "as":
                    arg = opt.arg
                    parts = arg if isinstance(arg, (list, tuple)) else [arg]
                    body = "\n".join(_sval(p) for p in parts)
            if stmt.sql_body is not None:
                body = RawStream()(stmt.sql_body)
            self.functions[name] = body
        elif isinstance(stmt, pg_ast.CreateTrigStmt) and stmt.relation is not None:
            self.triggers.append((stmt.relation.relname, _sval(stmt.funcname[-1]), stmt.events or 0))

    def _add_column(self, t: TableInfo, cd: pg_ast.ColumnDef) -> None:
        ty, arr = _type_of(cd.typeName)
        nullable = True
        is_pk = False
        for cons in cd.constraints or ():
            if cons.contype == pg_enums.ConstrType.CONSTR_NOTNULL:
                nullable = False
            elif cons.contype == pg_enums.ConstrType.CONSTR_PRIMARY:
                nullable = False
                is_pk = True
            elif cons.contype == pg_enums.ConstrType.CONSTR_UNIQUE:
                t.indexes[cons.conname or f"{t.name}_{cd.colname}_key"] = [cd.colname]
        for cons in cd.constraints or ():
            if cons.contype == pg_enums.ConstrType.CONSTR_FOREIGN:
                self._add_fk(t.name, cd.colname, cons)
        t.columns.append({"name": cd.colname, "type": _map_pg_type(ty, arr), "nullable": nullable,
                          "sqlType": _sql_type(cd.typeName)})
        if is_pk and cd.colname not in t.primary_key:
            t.primary_key.append(cd.colname)

    def _add_fk(self, child: str, col: str | None, c: pg_ast.Constraint) -> None:
        cols = [col] if col else [_sval(x) for x in c.fk_attrs or ()]
        parent = c.pktable.relname if c.pktable is not None else ""
        pcols = [_sval(x) for x in c.pk_attrs or ()]
        self.fks.append((child, cols, parent, pcols, c.fk_del_action or "a", c.fk_upd_action or "a"))

    def propagate_fk_actions(self) -> None:
        """Referential actions are writes too: a CASCADE / SET NULL / SET DEFAULT foreign key
        turns deletes (or key updates) of the parent into deletes / column updates of the child.
        Iterate to a fixpoint so cascades chain through grandchildren."""
        changed = True
        while changed:
            changed = False
            for child, cols, parent, pcols, on_del, on_upd in self.fks:
                ct, pt = self.tables.get(child), self.tables.get(parent)
                if ct is None or pt is None:
                    continue
                before = (ct.hard_deletes, ct.mutable if ct.mutable == ALL else frozenset(ct.mutable))
                if pt.hard_deletes:
                    if on_del == "c":
                        ct.hard_deletes = True
                        ct.writers.add(f"fk cascade from {parent}")
                    elif on_del in ("n", "d"):
                        ct.mark_mutable(cols, f"fk set-null from {parent}")
                keys = pcols or pt.primary_key
                parent_key_mutable = pt.mutable == ALL or bool(set(keys) & set(pt.mutable))
                if parent_key_mutable and on_upd in ("c", "n", "d"):
                    ct.mark_mutable(cols, f"fk on-update from {parent}")
                after = (ct.hard_deletes, ct.mutable if ct.mutable == ALL else frozenset(ct.mutable))
                changed |= before != after

    def _set_pk(self, t: TableInfo, keys: list[str]) -> None:
        t.primary_key = keys
        for c in t.columns:
            if c["name"] in keys:
                c["nullable"] = False

    # ---- runtime DML
    def record_dml(self, stmt: Any, origin: str) -> None:
        """Record the mutation effect of one runtime statement (recursing into CTEs)."""
        with_clause = getattr(stmt, "withClause", None)
        if with_clause is not None:
            for cte in with_clause.ctes or ():
                if isinstance(cte, pg_ast.CommonTableExpr):
                    self.record_dml(cte.ctequery, origin)
        if isinstance(stmt, pg_ast.UpdateStmt):
            self.runtime_dml += 1
            t = self.tables.get(stmt.relation.relname)
            if t is not None:
                t.mark_mutable([rt.name for rt in stmt.targetList or () if isinstance(rt, pg_ast.ResTarget)], origin)
        elif isinstance(stmt, pg_ast.InsertStmt):
            self.runtime_dml += 1
            t = self.tables.get(stmt.relation.relname)
            if t is not None:
                t.inserts += 1
                oc = stmt.onConflictClause
                if oc is not None and oc.action == pg_enums.OnConflictAction.ONCONFLICT_UPDATE:
                    t.mark_mutable([rt.name for rt in oc.targetList or () if isinstance(rt, pg_ast.ResTarget)], origin)
            if stmt.selectStmt is not None:
                self.record_dml(stmt.selectStmt, origin)
        elif isinstance(stmt, pg_ast.DeleteStmt):
            self.runtime_dml += 1
            t = self.tables.get(stmt.relation.relname)
            if t is not None:
                t.hard_deletes = True
                t.writers.add(origin)
        elif isinstance(stmt, pg_ast.TruncateStmt):
            self.runtime_dml += 1
            for rel in stmt.relations or ():
                t = self.tables.get(getattr(rel, "relname", ""))
                if t is not None:
                    t.hard_deletes = True
                    t.writers.add(origin)
        elif isinstance(stmt, pg_ast.MergeStmt):
            self.runtime_dml += 1
            t = self.tables.get(stmt.relation.relname)
            if t is not None:
                t.inserts += 1
                t.hard_deletes = True
                t.mark_mutable(ALL, origin)

    def record_dml_text(self, sql: str, origin: str) -> None:
        """Record DML from a SQL fragment; unparseable fragments degrade to table-level marks."""
        try:
            for raw in pglast.parse_sql(sql):
                self.record_dml(raw.stmt, origin)
            return
        except Exception:
            pass
        for m in re.finditer(r"\bUPDATE\s+(?:ONLY\s+)?\"?(\w+)\"?", sql, re.IGNORECASE):
            t = self.tables.get(m.group(1))
            if t is not None:
                t.mark_mutable(ALL, origin)
        for m in re.finditer(r"\bDELETE\s+FROM\s+(?:ONLY\s+)?\"?(\w+)\"?", sql, re.IGNORECASE):
            t = self.tables.get(m.group(1))
            if t is not None:
                t.hard_deletes = True
                t.writers.add(origin)
        for m in re.finditer(r"\bINSERT\s+INTO\s+\"?(\w+)\"?", sql, re.IGNORECASE):
            t = self.tables.get(m.group(1))
            if t is not None:
                t.inserts += 1
                if re.search(r"ON\s+CONFLICT[^;]*DO\s+UPDATE", sql[m.end():], re.IGNORECASE):
                    t.mark_mutable(ALL, origin)
        for m in re.finditer(r"\bTRUNCATE\s+(?:TABLE\s+)?\"?(\w+)\"?", sql, re.IGNORECASE):
            t = self.tables.get(m.group(1))
            if t is not None:
                t.hard_deletes = True

    # ---- query files
    def load_query_file(self, path: Path) -> None:
        text = path.read_text()
        try:
            stmts = pglast.parse_sql(text)
        except pglast.parser.ParseError as exc:
            self.warnings.append(f"{path}: query file parse error: {exc}")
            return
        prev_end = 0
        for raw in stmts:
            start, end = raw.stmt_location, raw.stmt_location + raw.stmt_len
            head = text[prev_end:start]
            prev_end = end
            names = re.findall(r"--\s*name:\s*(\w+)\s+(:\w+)", head)
            name, kind = names[-1] if names else (None, None)
            sql = text[start:end]
            if isinstance(raw.stmt, pg_ast.SelectStmt) and not _has_modifying_cte(raw.stmt):
                self.queries.append(QueryStmt(path, name, kind, start, end, sql))
            else:
                self.record_dml(raw.stmt, f"{path.name}:{name or start}")

    # ---- application code
    def scan_writer_file(self, path: Path) -> None:
        text = path.read_text(errors="replace")
        for lit in _string_literals(text, path.suffix):
            if not re.match(r"\s*(WITH|INSERT|UPDATE|DELETE|MERGE|TRUNCATE)\b", lit, re.IGNORECASE):
                continue
            sql = re.sub(r"%\[?\d*\]?[sdvq]", "__fmt", lit)
            sql = re.sub(r"\{[^{}]*\}", "__fmt", sql) if path.suffix == ".py" else sql
            self.record_dml_text(sql, f"{path.name}")

    # ---- triggers / functions
    def apply_functions(self) -> None:
        for name, body in self.functions.items():
            for frag in re.findall(r"\b(?:INSERT|UPDATE|DELETE|TRUNCATE)\b[^;]*", body, re.IGNORECASE | re.DOTALL):
                self.record_dml_text(frag, f"function {name}")
        for table, fn, events in self.triggers:
            if not events & TRIGGER_TYPE_UPDATE:
                continue
            body = self.functions.get(fn, "")
            assigned = set(re.findall(r"\bNEW\.(\w+)\s*:?=", body, re.IGNORECASE))
            t = self.tables.get(table)
            if t is not None and assigned:
                t.mark_mutable(sorted(assigned), f"trigger {fn}")


def _has_modifying_cte(stmt: Any) -> bool:
    wc = getattr(stmt, "withClause", None)
    if wc is None:
        return False
    return any(
        isinstance(c, pg_ast.CommonTableExpr) and not isinstance(c.ctequery, pg_ast.SelectStmt)
        for c in wc.ctes or ()
    )


def _unescape(s: str) -> str:
    return re.sub(r"\\(.)", lambda m: {"n": "\n", "t": "\t"}.get(m.group(1), m.group(1)), s)


def _string_literals(text: str, suffix: str) -> list[str]:
    out: list[str] = []
    if suffix == ".go":
        out += re.findall(r"`([^`]*)`", text)
        out += [_unescape(s) for s in re.findall(r'"((?:[^"\\\n]|\\.)*)"', text)]
    elif suffix == ".py":
        out += re.findall(r'"""(.*?)"""', text, re.DOTALL)
        out += re.findall(r"'''(.*?)'''", text, re.DOTALL)
        out += re.findall(r'"((?:[^"\\\n]|\\.)*)"', text)
        out += re.findall(r"'((?:[^'\\\n]|\\.)*)'", text)
    return out


# --------------------------------------------------------------------------- classification

def _extract_table_aliases(node: Any, valid_tables: set[str], out: dict[str, str]) -> None:
    """Collect `{alias_or_table: table_name}` from RangeVars in a parsed SELECT AST."""
    if node is None:
        return
    if isinstance(node, pg_ast.RangeVar):
        if node.relname in valid_tables:
            al = node.alias.aliasname if node.alias else node.relname
            out[al] = node.relname
            out.setdefault(node.relname, node.relname)
        return
    if isinstance(node, pg_ast.JoinExpr):
        _extract_table_aliases(node.larg, valid_tables, out)
        _extract_table_aliases(node.rarg, valid_tables, out)
        return
    if isinstance(node, pg_ast.RangeSubselect):
        _extract_table_aliases(node.subquery, valid_tables, out)
        return
    if isinstance(node, pg_ast.SelectStmt):
        if node.withClause:
            for cte in node.withClause.ctes or ():
                _extract_table_aliases(cte.ctequery, valid_tables, out)
        for f in node.fromClause or ():
            _extract_table_aliases(f, valid_tables, out)
        _extract_table_aliases(node.larg, valid_tables, out)
        _extract_table_aliases(node.rarg, valid_tables, out)


def _find_any_param_cols(node: Any, out: list[tuple[str | None, str]]) -> None:
    """Find `col = ANY($param)` expressions in a parsed AST."""
    if node is None:
        return
    if isinstance(node, pg_ast.A_Expr) and node.kind == pg_enums.A_Expr_Kind.AEXPR_OP_ANY:
        op = node.name[0].sval if node.name and hasattr(node.name[0], "sval") else ""
        if op == "=" and isinstance(node.lexpr, pg_ast.ColumnRef):
            fields = [f.sval for f in node.lexpr.fields if hasattr(f, "sval")]
            if len(fields) == 2:
                out.append((fields[0], fields[1]))
            elif len(fields) == 1:
                out.append((None, fields[0]))
        return
    if isinstance(node, (list, tuple)):
        for x in node:
            _find_any_param_cols(x, out)
        return
    if isinstance(node, pg_ast.Node):
        for attr in node.__slots__:
            val = getattr(node, attr, None)
            if val is not None:
                _find_any_param_cols(val, out)


def detect_batch_hints(w: Workload, default_batch_size: int = 50) -> list[dict[str, Any]]:
    """Auto-detect GraphQL / DataLoader `WHERE fk = ANY($ids)` batch queries from SQL files
    (no GraphQL parser required) and emit reusable `Statistics.batches` entries."""
    valid_tables = set(w.tables.keys())
    hints: list[dict[str, Any]] = []
    seen: set[tuple[str, str, str]] = set()
    for q in w.queries:
        if "ANY(" not in q.sql.upper():
            continue
        try:
            stmts = pglast.parse_sql(q.sql)
        except Exception:
            continue
        if len(stmts) != 1 or not isinstance(stmts[0].stmt, pg_ast.SelectStmt):
            continue
        stmt = stmts[0].stmt
        aliases: dict[str, str] = {}
        _extract_table_aliases(stmt, valid_tables, aliases)
        any_cols: list[tuple[str | None, str]] = []
        _find_any_param_cols(stmt, any_cols)
        for al, col in any_cols:
            tname: str | None = None
            if al and al in aliases:
                tname = aliases[al]
            elif al is None:
                cands = [t for t in set(aliases.values()) if any(c["name"] == col for c in w.tables[t].columns)]
                if len(cands) == 1:
                    tname = cands[0]
            if not tname or tname not in w.tables:
                continue
            tinfo = w.tables[tname]
            if not any(c["name"] == col for c in tinfo.columns):
                continue
            # Single-table PK batch lookups (`WHERE id = ANY($ids)`) are 1:1 `loadByID` fetches,
            # not 1:N child rollups; mark them `flat`, and mark FK / multi-table batches `auto`.
            is_single_table_pk = (len(set(aliases.values())) == 1 and tinfo.primary_key == [col])
            key = (q.name, tname, col)
            if key in seen:
                continue
            seen.add(key)
            hints.append({
                "query": q.name,
                "table": tname,
                "keyColumn": col,
                "expectedBatchSize": default_batch_size,
                "rollupMode": "flat" if is_single_table_pk else "auto",
            })
    return hints


def load_stats(w: Workload, cfg: dict[str, Any]) -> None:
    """Row estimates (`pg_class.reltuples`) and per-column distinct values (`pg_stats.n_distinct`):
    inline `stats.tableRows` / `stats.distinct`, a JSON file ({"tableRows": .., "distinct":
    {table: {col: n}}}, or a flat {table: rows} map), and/or a live `stats.postgresDsn`."""
    st = cfg["stats"]
    rows: dict[str, int] = {}
    distinct: dict[str, dict[str, int]] = {}
    col_stats: dict[str, dict[str, dict[str, Any]]] = {}
    if st.get("file"):
        f = Path(st["file"]).expanduser()
        data = json.loads(f.read_text())
        if "statistics" in data and isinstance(data["statistics"], dict):
            w.statistics = data["statistics"]
        if "tableRows" in data or "distinct" in data:
            rows.update(data.get("tableRows") or {})
            distinct.update(data.get("distinct") or {})
        elif "statistics" not in data:
            rows.update(data)
    if st.get("postgresDsn"):
        import subprocess
        schema = cfg["source"].get("schema", "public")
        q = ("SELECT c.relname, c.reltuples::bigint FROM pg_class c "
             f"JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = '{schema}' "
             "AND c.relkind IN ('r','p') AND c.reltuples >= 0")
        proc = subprocess.run(["psql", st["postgresDsn"], "-AtF", "\t", "-c", q], capture_output=True, text=True)
        if proc.returncode != 0:
            raise RuntimeError(f"stats introspection failed: {proc.stderr}")
        for line in proc.stdout.splitlines():
            name, n = line.split("\t")
            rows[name] = int(n)
        # Collect n_distinct, null_frac, MCVs (frequent), and histogram_bounds in one catalog query.
        from gather_skew_stats import parse_pg_array, parse_stat_value
        q = ("SELECT s.tablename, s.attname, "
             "CASE WHEN s.n_distinct < 0 THEN (-s.n_distinct * GREATEST(c.reltuples, 0))::bigint "
             "ELSE s.n_distinct::bigint END, "
             "(COALESCE(s.null_frac, 0) * GREATEST(c.reltuples, 0))::bigint, "
             "COALESCE((SELECT (MAX(f) * GREATEST(c.reltuples, 0))::bigint FROM unnest(s.most_common_freqs) AS f), 0), "
             "COALESCE(s.most_common_vals::text, ''), "
             "COALESCE(s.most_common_freqs::text, ''), "
             "COALESCE(s.histogram_bounds::text, '') "
             "FROM pg_stats s JOIN pg_namespace n ON n.nspname = s.schemaname "
             "JOIN pg_class c ON c.relname = s.tablename AND c.relnamespace = n.oid "
             f"WHERE s.schemaname = '{schema}'")
        proc = subprocess.run(["psql", st["postgresDsn"], "-AtF", "\t", "-c", q], capture_output=True, text=True)
        if proc.returncode != 0:
            raise RuntimeError(f"stats introspection failed: {proc.stderr}")
        for line in proc.stdout.splitlines():
            parts = line.split("\t")
            tname, col, ndv_s, nulls_s, peak_s = parts[:5]
            mcv_s = parts[5] if len(parts) > 5 else ""
            freq_s = parts[6] if len(parts) > 6 else ""
            hist_s = parts[7] if len(parts) > 7 else ""
            ndv_i, nulls_i, peak_i = int(ndv_s), int(nulls_s), int(peak_s)
            distinct.setdefault(tname, {})[col] = ndv_i
            t_rows = rows.get(tname, 0)
            non_null = max(0, t_rows - nulls_i)
            cs_entry: dict[str, Any] = {"name": col, "distinct": ndv_i, "nulls": nulls_i}
            if ndv_i > 0:
                cs_entry["avgMultiplicity"] = round(max(1.0, non_null / ndv_i), 3)
            if peak_i > 0:
                cs_entry["maxMultiplicity"] = peak_i
            mcv_vals = [parse_stat_value(v) for v in parse_pg_array(mcv_s)]
            mcv_freqs = [float(f) for f in parse_pg_array(freq_s) if f]
            frequent = [
                [val, max(1, int(round(frac * t_rows)))]
                for val, frac in list(zip(mcv_vals, mcv_freqs))[:16]
                if val is not None
            ]
            if frequent:
                cs_entry["frequent"] = frequent
            hist_vals = [v for v in (parse_stat_value(x) for x in parse_pg_array(hist_s)) if v is not None]
            if len(hist_vals) >= 2 and all(type(x) is type(hist_vals[0]) for x in hist_vals):
                if all(hist_vals[i] <= hist_vals[i + 1] for i in range(len(hist_vals) - 1)):
                    cs_entry["histogram"] = hist_vals
            col_stats.setdefault(tname, {})[col] = cs_entry
    rows.update({k: int(v) for k, v in (st.get("tableRows") or {}).items()})
    for tname, cols in (st.get("distinct") or {}).items():
        distinct.setdefault(tname, {}).update({c: int(n) for c, n in cols.items()})
    for name, n in rows.items():
        if name in w.tables:
            w.tables[name].est_rows = n
    for name, cols in distinct.items():
        if name in w.tables:
            w.tables[name].distinct = cols
    if not w.statistics.get("tables") and (rows or col_stats):
        stat_tables = []
        for tname in sorted(set(rows) | set(col_stats)):
            if tname not in w.tables:
                continue
            entry: dict[str, Any] = {"name": tname}
            if tname in rows:
                entry["rows"] = rows[tname]
            cols_list = list((col_stats.get(tname) or {}).values())
            for col_name, ndv_i in (distinct.get(tname) or {}).items():
                if col_name not in (col_stats.get(tname) or {}):
                    c_entry: dict[str, Any] = {"name": col_name, "distinct": ndv_i}
                    if tname in rows and ndv_i > 0:
                        c_entry["avgMultiplicity"] = round(max(1.0, rows[tname] / ndv_i), 3)
                    cols_list.append(c_entry)
            if cols_list:
                entry["columns"] = cols_list
            stat_tables.append(entry)
        w.statistics = {
            "tables": stat_tables,
            "relationships": w.statistics.get("relationships", []),
            "batches": w.statistics.get("batches", []),
        }
    # Merge inline `stats.batches` or auto-detected batch hints into `w.statistics["batches"]`.
    extra_batches: list[dict[str, Any]] = list(st.get("batches") or [])
    if st.get("autoDetectBatches"):
        extra_batches = detect_batch_hints(w, int(st.get("defaultBatchSize") or 50)) + extra_batches
    if extra_batches:
        existing = list(w.statistics.get("batches") or [])
        w.statistics.setdefault("tables", [])
        w.statistics.setdefault("relationships", [])
        w.statistics["batches"] = existing + extra_batches


def _pick_event_time(t: TableInfo) -> tuple[tuple[str, Any], str]:
    """The row's event time: when the row (this version of it) came to be.

    Insert-only rows: their NOT NULL insert-time column. Rows that change: a column every
    runtime UPDATE path sets (or a BEFORE UPDATE trigger assigns), so each version carries the
    time of its change; a nullable one is completed by the insert time (COALESCE). Otherwise
    a proposed `event_time` column (DEFAULT now(), set on every update)."""
    ts = [c for c in t.columns if c["type"] == "timestamp"]
    immutable = (lambda c: t.mutable != ALL and c not in t.mutable)
    insert_cols = [c["name"] for c in ts if not c["nullable"] and immutable(c["name"])]
    insert_col = next((n for n in INSERT_TIME_NAMES if n in insert_cols), None)
    updates = t.update_sets
    if not updates:
        if insert_col:
            return ("column", insert_col), f"never updated: insert time {insert_col}"
        return ("proposed", PROPOSED_EVENT_TIME), "no NOT NULL insert-time column"

    def covered(col: str) -> bool:
        return col in t.trigger_sets or all(s != ALL and col in s for _, s in updates)

    order = {n: i for i, n in enumerate(UPDATE_TIME_NAMES)}
    cands = sorted((c for c in ts if covered(c["name"])), key=lambda c: order.get(c["name"], len(order)))
    for c in cands:
        how = "a BEFORE UPDATE trigger" if c["name"] in t.trigger_sets else f"all {len(updates)} update paths"
        if not c["nullable"]:
            return ("column", c["name"]), f"{c['name']} set by {how}"
        if insert_col:
            return ("coalesce", (c["name"], insert_col)), \
                f"COALESCE({c['name']}, {insert_col}): {c['name']} set by {how}, NULL until first update"
    missing = sorted({o for o, s in updates if s == ALL or not any(n in s for n in UPDATE_TIME_NAMES)})
    return ("proposed", PROPOSED_EVENT_TIME), \
        "no column set on every update" + (f" (not set by: {', '.join(missing[:4])}" + (" ..." if len(missing) > 4 else "") + ")" if missing else "")


def _duration_ms(v: Any) -> int:
    """`90d`, `12h`, `30 min`, `45s`, `500ms` or a bare number of milliseconds."""
    if isinstance(v, (int, float)):
        return int(v)
    m = re.fullmatch(r"\s*(\d+)\s*(ms|s|sec|min|m|h|d)?\s*", str(v))
    if not m:
        raise SystemExit(f"bad duration {v!r} (use e.g. 90d, 12h, 30min, 45s, 500ms)")
    mult = {None: 1, "ms": 1, "s": 1000, "sec": 1000, "min": 60_000, "m": 60_000,
            "h": 3_600_000, "d": 86_400_000}[m.group(2)]
    return int(m.group(1)) * mult


def classify(w: Workload, cfg: dict[str, Any]) -> None:
    proj = cfg["project"]
    overrides = proj.get("mutations") or {}
    for tname, cols in overrides.items():
        t = w.tables.get(tname)
        if t is not None:
            t.mark_mutable(ALL if cols in (ALL, None) else list(cols), "config")
    for tname, dur in (proj.get("retention") or {}).items():
        t = w.tables.get(tname)
        if t is None:
            w.warnings.append(f"project.retention: unknown table {tname}")
        else:
            t.retention_ms = _duration_ms(dur)
    ooo_ms = int(cfg["flink"].get("appendOutOfOrdernessMs", 30000))
    for t in w.tables.values():
        insert_only = t.mutable != ALL and not t.mutable and not t.hard_deletes
        if insert_only and t.inserts > 0:
            t.kind = "appendStream"
        elif t.primary_key:
            t.kind = "versionedTable"
        else:
            t.kind = "static"
        if t.kind == "static":
            continue
        t.event_time, t.event_time_reason = _pick_event_time(t)
        t.time_col = t.event_time[1] if t.event_time[0] == "column" else None
        if t.event_time[0] == "proposed" and t.col(PROPOSED_EVENT_TIME) is None:
            t.columns.append({"name": PROPOSED_EVENT_TIME, "type": "timestamp", "nullable": False,
                              "sqlType": "timestamptz", "proposed": True})
        if t.hard_deletes and t.kind == "versionedTable":
            t.notes.append("hard deletes: a delete takes effect at the row's last event time")
    w.append_ooo_ms = ooo_ms  # type: ignore[attr-defined]


def mapping_json(w: Workload) -> dict[str, Any]:
    tables = []
    for t in w.tables.values():
        stream: dict[str, Any] = {
            "kind": t.kind,
            "primaryKey": t.primary_key,
            "mutableColumns": None if t.mutable == ALL else sorted(t.mutable),
            "hardDeletes": t.hard_deletes,
            "estimatedRows": t.est_rows,
            "distinctValues": t.distinct,
            "indexes": ([t.primary_key] if t.primary_key else []) + list(t.indexes.values()),
            "retentionMs": t.retention_ms,
        }
        # Every row has an event time (see _pick_event_time). Writers stamp it with their
        # transaction's now(); transactions commit out of start order, hence the bound.
        ooo = w.append_ooo_ms  # type: ignore[attr-defined]
        if t.event_time is not None:
            how, val = t.event_time
            if how == "coalesce":
                stream["watermark"] = {"column": "__event_time", "outOfOrdernessMs": ooo,
                                       "computed": f"COALESCE(`{val[0]}`, `{val[1]}`)"}
            else:
                stream["watermark"] = {"column": val, "outOfOrdernessMs": ooo}
        tables.append({"name": t.name, "columns": t.columns, "stream": stream})
    return {"nodes": [], "edges": [], "computed": [], "tables": tables}


# --------------------------------------------------------------------------- compile

def compile_plan(w: Workload, cfg: dict[str, Any]) -> tuple[dict[str, Any], list[str], set[int]]:
    src, sink, flink, policy = cfg["source"], cfg["sink"], cfg["flink"], cfg["policy"]
    prefix = sink.get("tablePrefix", "mat_")
    jdbc_props = {k: str(v) for k, v in (sink.get("properties") or {}).items()}
    jdbc_url = str(sink.get("jdbcUrl", "jdbc:postgresql://localhost:5432/postgres"))
    if "stringtype=" not in jdbc_url:
        # Flink writes uuid / enum / jsonb sink columns as STRING; let PostgreSQL infer the type.
        jdbc_url += ("&" if "?" in jdbc_url else "?") + "stringtype=unspecified"
    if sink.get("username") is not None:
        jdbc_props.setdefault("username", str(sink["username"]))
    if sink.get("password") is not None:
        jdbc_props.setdefault("password", str(sink["password"]))
    cdc_props = {"debezium.slot.drop.on.stop": "false",
                 # numeric without a declared scale arrives as a variable-scale struct; exact
                 # numeric aggregates stay in PostgreSQL, Flink only filters / keys on these.
                 "debezium.decimal.handling.mode": "double",
                 "debezium.heartbeat.interval.ms": "10000",
                 **{k: str(v) for k, v in (src.get("options") or {}).items()}}
    settings = {
        "pipeline.name": flink.get("jobName", "materialize"),
        # Rowtimes derived from TIMESTAMP_LTZ metadata (op_ts) and timestamptz columns agree in UTC.
        "table.local-time-zone": "UTC",
        **({"parallelism.default": str(flink["parallelism"])} if flink.get("parallelism") else {}),
        **{k: str(v) for k, v in (flink.get("settings") or {}).items()},
    }
    config = {
        "sinkPrefix": prefix,
        "tumbleWindowMs": None,
        "allowUpsertAgg": True,
        "allowMutableDrive": True,
        "allowStreamToStreamJoin": True,
        # false: an event is decorated with the state as of its event time (temporal join);
        # true: only when that equals the current state (immutable, never-deleted dimension).
        "exactTemporalJoins": bool(policy.get("exactTemporalJoins", False)),
        "exactCurrentState": False,
        "requireBenefit": bool(policy.get("requireBenefit", True)),
        "minAggregateRows": int(policy.get("minAggregateRows", 10000)),
        "minAggReductionRatio": int(policy.get("minAggReductionRatio", 0)),
        "maxJsonbFanout": int(policy.get("maxJsonbFanout", 200)),
        "maxStreamJoinDepth": int(policy.get("maxStreamJoinDepth", 0)),
        "maxRegularJoinStateRows": int(policy.get("maxRegularJoinStateRows", 0)),
        "materializeResidualCounts": bool(policy.get("materializeResidualCounts", True)),
        "rollupDependentEntities": bool(policy.get("rollupDependentEntities", False)),
        "rules": cfg.get("rules") or {},
        "pushTopN": True,
        "mergeDisjunctiveFilters": True,
        "optimizeSql": True,
        "residualDialect": "plain",
        "source": "postgres-cdc",
        "pgHost": str(src.get("hostname", "localhost")),
        "pgPort": int(src.get("port", 5432)),
        "pgUser": str(src.get("username", "postgres")),
        "pgPassword": str(src.get("password", "")),
        "pgDatabase": str(src.get("database", "postgres")),
        "pgSchema": str(src.get("schema", "public")),
        "postgresCdc": {
            "slotPrefix": str(src.get("slotPrefix", "flink_mat_")),
            "publication": str(src.get("publication", "flink_materialize")),
            "changelogMode": "all",
            "properties": cdc_props,
        },
        "jdbc": {"url": jdbc_url, "properties": jdbc_props},
        "sourceIdleTimeout": str(flink.get("sourceIdleTimeout", "30 s")),
        "flinkSettings": settings,
        "target": "postgres",
    }
    for key in ("maxStreamJoinDepth", "maxRegularJoinStateRows"):
        if config[key] < 0:
            raise ValueError(f"policy.{key} must be non-negative")
    mapping = mapping_json(w)
    sqls = [q.sql for q in w.queries]
    excluded: set[int] = set()
    sink_re = re.compile(rf"\b{re.escape(prefix)}\d+\b")
    for _ in range(4):
        res = optimize_pg_workload_resilient(
            mapping, sqls, config=config, exclude=excluded,
            skip_trivial_pk_lookups=True,
            views=w.views,
            statistics=w.statistics if (w.statistics.get("tables") or w.statistics.get("batches")) else None,
            query_names=[q.name for q in w.queries],
        )
        bad = {
            i for i, r in enumerate(res["residualQueries"])
            if r.lstrip().startswith("-- unrenderable") and i not in excluded
        }
        rule_report = res.get("ruleReport") or {}
        rejected_sinks = set(rule_report.get("rejectedSinks") or [])
        if rejected_sinks:
            for i, r in enumerate(res["residualQueries"]):
                if i not in excluded and (set(sink_re.findall(r)) & rejected_sinks):
                    bad.add(i)
        if not bad:
            break
        excluded |= bad
    rule_report = res.get("ruleReport") or {}
    if rule_report.get("mode") == "error" and not rule_report.get("passed", True):
        msgs = "; ".join(
            f"[{v.get('rule')}] {v.get('message')}"
            for v in (rule_report.get("violations") or [])[:10]
        )
        raise RuntimeError(f"Streaming rule enforcement failed: {msgs}")
    return res, sqls, excluded


# --------------------------------------------------------------------------- outputs

def render_pg_setup(cfg: dict[str, Any], tables: list[str]) -> str:
    src = cfg["source"]
    schema = src.get("schema", "public")
    pub = src.get("publication", "flink_materialize")
    out = [
        "-- Generated by cypher-lean tools/flink_plan.py.",
        "-- postgres-cdc sources run with changelog-mode 'all': UPDATE/DELETE need full",
        "-- before-images (REPLICA IDENTITY FULL) so Flink retracts exactly without keeping",
        "-- a ChangelogNormalize copy of each table. Each source creates its own slot",
        f"-- ({src.get('slotPrefix', 'flink_mat_')}<table>) on first start; all share this publication.",
    ]
    out += [f"ALTER TABLE {schema}.{t} REPLICA IDENTITY FULL;" for t in tables]
    out.append(f"DROP PUBLICATION IF EXISTS {pub};")
    out.append(f"CREATE PUBLICATION {pub} FOR TABLE " + ", ".join(f"{schema}.{t}" for t in tables) + ";")
    return "\n".join(out) + "\n"


def write_outputs(w: Workload, cfg: dict[str, Any], res: dict[str, Any], sqls: list[str], excluded: set[int]) -> dict[str, Any]:
    out: Path = cfg["output"]["dir"]
    root: Path = cfg["project"]["root"]
    out.mkdir(parents=True, exist_ok=True)
    prefix = cfg["sink"].get("tablePrefix", "mat_")
    sink_re = re.compile(rf"\b{re.escape(prefix)}\d+\b")
    sinks = res.get("sinkSummaries", [])
    captured = sorted({t for s in sinks for t in s.get("sourceTables", [])})
    for s in sinks:
        unknown = [t for t in s.get("sourceTables", [])
                   if t in w.tables and w.tables[t].kind != "appendStream" and w.tables[t].est_rows is None]
        if unknown:
            s["sizeUnknown"] = unknown

    # Flink SQL job
    header = [
        "-- ============================================================================",
        "-- Generated by cypher-lean tools/flink_plan.py",
        f"-- Captured tables: {len(captured)} (one postgres-cdc source / replication slot each)",
        f"-- Materialized tables: {len(sinks)}",
        "-- ============================================================================",
    ]
    flink_parts = header + [
        "\n-- 0. Runtime configuration",
        *res.get("flinkConfigStatements", []),
        "\n-- 1. postgres-cdc sources (one replication slot per captured table)",
        *res.get("flinkSourceDDLs", []),
        "\n-- 2. Shared views",
        *res.get("flinkViewDDLs", []),
        "\n-- 3. Materialized sinks (PostgreSQL JDBC upsert)",
        *res.get("flinkSinkDDLs", []),
    ]
    if res.get("flinkStatementSet"):
        flink_parts += ["\n-- 4. Statement set", res["flinkStatementSet"]]
    (out / "flink_pipeline.sql").write_text("\n\n".join(flink_parts) + "\n")
    (out / "pg_sinks.sql").write_text("\n\n".join(res.get("targetSinkDDLs", [])) + "\n")
    # The same sink contents computed directly from the source tables: initial load without
    # replaying history through Flink, and the oracle for verifying Flink's output.
    (out / "pg_backfill.sql").write_text("\n\n".join(res.get("backfillSqls", [])) + "\n")
    if captured:
        (out / "pg_setup.sql").write_text(render_pg_setup(cfg, captured))
        (out / "cdc_pipeline.yaml").unlink(missing_ok=True)
    else:
        for stale in ("cdc_pipeline.yaml", "pg_setup.sql"):
            (out / stale).unlink(missing_ok=True)

    # Query workload mirror
    residuals: list[str] = res["residualQueries"]
    optimized_set: set[int] = set(res.get("optimizedQueryIndices") or [])
    qdir = out / "queries"
    by_file: dict[Path, list[tuple[QueryStmt, str]]] = {}
    decisions: list[dict[str, Any]] = []
    reasons = {r["queryIndex"]: r["reason"] for r in res.get("passthroughReasons", [])}
    for i, q in enumerate(w.queries):
        r = residuals[i] if i < len(residuals) else q.sql
        uses = sorted(set(sink_re.findall(r))) if i not in excluded and not r.lstrip().startswith("--") else []
        rel = q.file.relative_to(root) if q.file.is_relative_to(root) else Path(q.file.name)
        if uses:
            by_file.setdefault(q.file, []).append((q, r))
            status = "materialized"
            why = None
        elif (
            i in optimized_set
            and i not in excluded
            and not r.lstrip().startswith("--")
            and "sqlc.embed" not in q.sql
            and r.strip() != q.sql.strip()
        ):
            by_file.setdefault(q.file, []).append((q, r))
            status = "optimized"
            why = "optimized by SQL optimizer (stays in PostgreSQL)"
        else:
            status = "source"
            why = reasons.get(i) or ("unrenderable serving query" if i in excluded else
                                    "primary-key lookup" if r == q.sql else "no beneficial materialization")
        decisions.append({"file": str(rel), "name": q.name, "status": status,
                          **({"reads": uses} if uses else {}), **({"reason": why} if why else {})})
    if cfg["output"].get("rewritesOnly"):
        statements = ["-- PostgreSQL serving queries for the materialized workload.", ""]
        for path, queries in by_file.items():
            rel = path.relative_to(root) if path.is_relative_to(root) else Path(path.name)
            statements += [f"-- Source: {rel}", ""]
            for q, rewritten in queries:
                if q.name and q.sqlc_kind:
                    statements.append(f"-- name: {q.name} {q.sqlc_kind}")
                statements += [rewritten.strip().rstrip(";") + ";", ""]
        (out / "postgres_workload.sql").write_text("\n".join(statements))
    else:
        if qdir.exists():
            for f in qdir.rglob("*.sql"):
                f.unlink()
        for path in sorted({q.file for q in w.queries}):
            rel = path.relative_to(root) if path.is_relative_to(root) else Path(path.name)
            data = path.read_text()
            for q, r in sorted(by_file.get(path, []), key=lambda x: -x[0].start):
                data = data[: q.start] + r + data[q.end:]
            dest = qdir / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(data)
        (out / "WORKLOAD.md").write_text(render_workload_doc(res, w, by_file, root))

    # Report
    kinds: dict[str, int] = {}
    for t in w.tables.values():
        kinds[t.kind] = kinds.get(t.kind, 0) + 1
    report = {
        "summary": {
            "tables": len(w.tables),
            "tableKinds": kinds,
            "queries": len(w.queries),
            "materializedQueries": sum(1 for d in decisions if d["status"] == "materialized"),
            "optimizedQueries": sum(1 for d in decisions if d["status"] == "optimized"),
            "sinks": len(sinks),
            "capturedTables": captured,
            "temporalJoins": sum(s.get("temporalJoins", 0) for s in sinks),
            "intervalJoinSinks": sum(1 for s in sinks if s.get("intervalJoin")),
            "regularStreamJoins": sum(s.get("streamJoinCount", 0) for s in sinks),
            "runtimeDmlStatements": w.runtime_dml,
        },
        "sinks": sinks,
        "ruleReport": res.get("ruleReport"),
        "tables": {
            t.name: {
                "kind": t.kind,
                "primaryKey": t.primary_key,
                "eventTime": _event_time_sql(t),
                "eventTimeSource": t.event_time[0] if t.event_time else None,
                "eventTimeReason": t.event_time_reason or None,
                "mutableColumns": ALL if t.mutable == ALL else sorted(t.mutable),
                "hardDeletes": t.hard_deletes,
                "runtimeInserts": t.inserts,
                "estimatedRows": t.est_rows,
                "writers": sorted(t.writers),
                "notes": t.notes,
            }
            for t in sorted(w.tables.values(), key=lambda x: x.name)
        },
        "queries": decisions,
        "warnings": w.warnings,
    }
    (out / "workload_report.json").write_text(json.dumps(report, indent=2) + "\n")
    (out / "EVENT_TIME.md").write_text(render_event_time_doc(w, captured, cfg))
    (out / "README.md").write_text(render_readme(report, cfg))
    proposed = [t for t in sorted(w.tables.values(), key=lambda x: x.name)
                if t.event_time and t.event_time[0] == "proposed" and t.name in captured]
    if proposed:
        (out / "proposed_event_time.sql").write_text(render_proposed_migration(proposed))
    else:
        (out / "proposed_event_time.sql").unlink(missing_ok=True)
    return report


def render_workload_doc(res: dict[str, Any], w: Workload,
                        by_file: dict[Path, list[tuple[QueryStmt, str]]], root: Path) -> str:
    """Each materialized table with the Flink SQL that maintains it and the PostgreSQL queries
    it serves (original and rewritten)."""
    stmts = dict(re.findall(r"INSERT INTO `([^`]+)`\n(.*?);", res.get("flinkStatementSet") or "", re.DOTALL))
    views = {m.group(1): m.group(0) for v in res.get("flinkViewDDLs", [])
             for m in [re.match(r"CREATE TEMPORARY VIEW `([^`]+)` AS\n.*", v, re.DOTALL)] if m}
    summaries = {s["tableName"]: s for s in res.get("sinkSummaries", [])}
    served: dict[str, list[tuple[QueryStmt, str]]] = {}
    for pairs in by_file.values():
        for q, r in pairs:
            for sink in sorted(set(re.findall(r'"?(mat_\w+)"?', r))):
                served.setdefault(sink, []).append((q, r))

    def views_of(sql: str) -> list[str]:
        seen: list[str] = []
        todo = re.findall(r"`(__v_\d+)`", sql)
        while todo:
            v = todo.pop(0)
            if v in seen or v not in views:
                continue
            seen.append(v)
            todo += re.findall(r"`(__v_\d+)`", views[v][len(v) + 3:])
        return seen

    out = ["# Workload: Flink materializations and the PostgreSQL queries they serve", "",
           "Generated by cypher-lean `tools/flink_plan.py`. For each materialized table: the Flink",
           "statement maintaining it (and the shared views it reads), what its operators keep in",
           "state, and each served query before and after the rewrite. Queries not listed here run",
           "unchanged on the source tables (`workload_report.json` gives each one's reason).", ""]
    for sink in sorted(stmts, key=lambda x: (len(x), x)):
        sm = summaries.get(sink, {})
        out += [f"## `{sink}`", "",
                f"- Sources: {', '.join(f'`{t}`' for t in sm.get('sourceTables', []))}",
                f"- Root operator: {sm.get('rootOp', '?')}; changelog: {sm.get('changelog', '?')};"
                f" primary key: {', '.join(sm.get('primaryKey', [])) or '-'}",
                f"- Joins: {sm.get('temporalJoins', 0)} event-time temporal, {sm.get('streamJoinCount', 0)} regular"
                + (", interval join" if sm.get("intervalJoin") else ""),
                f"- State: {sm.get('stateNote', '')}", "",
                "Flink:", "", "```sql"]
        for v in reversed(views_of(stmts[sink])):
            out += [views[v], ""]
        out += [f"INSERT INTO `{sink}`", stmts[sink].strip() + ";", "```", ""]
        for q, r in sorted(served.get(sink, []), key=lambda x: (str(x[0].file), x[0].start)):
            rel = q.file.relative_to(root) if q.file.is_relative_to(root) else Path(q.file.name)
            out += [f"### {q.name or '(unnamed)'} ({rel})", "", "Original:", "", "```sql",
                    q.sql.strip(), "```", "", "Rewritten (PostgreSQL):", "", "```sql", r.strip(), "```", ""]
    return "\n".join(out) + "\n"


def render_readme(report: dict[str, Any], cfg: dict[str, Any]) -> str:
    s = report["summary"]
    by_status: dict[str, int] = {}
    for d in report["queries"]:
        by_status[d["status"]] = by_status.get(d["status"], 0) + 1
    ops: dict[str, int] = {}
    for k in report["sinks"]:
        ops[k.get("rootOp", "?")] = ops.get(k.get("rootOp", "?"), 0) + 1
    budget = int(cfg["policy"].get("maxRegularJoinStateRows", 0))
    return "\n".join([
        "# Flink materialization plan",
        "",
        "Generated by cypher-lean `tools/flink_plan.py` from `flink_plan.yaml` (regenerate with",
        "`.venv/bin/python tools/flink_plan.py --config <this dir>/flink_plan.yaml` in cypher-lean).",
        "",
        f"- Queries analyzed: {s['queries']}; served from materialized tables: {s['materializedQueries']}",
        f"  ({', '.join(f'{k}: {v}' for k, v in sorted(by_status.items()))})",
        f"- Materialized tables: {s['sinks']} ({', '.join(f'{k}: {v}' for k, v in sorted(ops.items()))})",
        f"- Captured source tables: {len(s['capturedTables'])} (one postgres-cdc replication slot each)",
        f"- Joins in Flink: {s['temporalJoins']} event-time temporal, {s['intervalJoinSinks']} interval-join sinks,"
        f" {s['regularStreamJoins']} regular",
        *([f"- Regular join budget: {budget:,} estimated rows per plan. Inputs without estimates stay in PostgreSQL."] if budget else []),
        *(["- Flink maintains eligible per-key counts for joins served by PostgreSQL."]
          if cfg["policy"].get("materializeResidualCounts") else []),
        "",
        "| file | contents |",
        "|---|---|",
        "| `flink_pipeline.sql` | Flink SQL job: settings, postgres-cdc sources with event-time watermarks, views, JDBC sinks, one statement set |",
        "| `pg_setup.sql` | REPLICA IDENTITY FULL for captured tables + the shared publication |",
        "| `pg_sinks.sql` | PostgreSQL DDL + indexes for the materialized tables |",
        "| `pg_backfill.sql` | Each materialized table's contents computed from the source tables (initial load / verification) |",
        *(
            ["| `postgres_workload.sql` | Rewritten PostgreSQL SELECTs |"]
            if cfg["output"].get("rewritesOnly") else [
                "| `WORKLOAD.md` | Flink SQL, state and serving queries for each materialized table |",
                "| `queries/` | The sqlc query files with each served SELECT rewritten to read materialized tables |",
            ]
        ),
        "| `EVENT_TIME.md` | Event time of every captured table and why |",
        "| `proposed_event_time.sql` | Proposed (not applied) migration adding `event_time` where a table has none |",
        "| `workload_report.json` | Per-table classification, per-sink state profile, per-query decision and reason |",
        "",
    ])


def _event_time_sql(t: TableInfo) -> str | None:
    if not t.event_time:
        return None
    how, val = t.event_time
    return f"COALESCE({val[0]}, {val[1]})" if how == "coalesce" else val


def render_proposed_migration(tables: list[TableInfo]) -> str:
    out = [
        "-- Generated by cypher-lean tools/flink_plan.py. NOT APPLIED: a proposed migration.",
        "-- Captured tables with no usable event time get an `event_time` column: the time of the",
        "-- row's latest change, set to the writing transaction's now() on insert and on every",
        "-- update (a BEFORE UPDATE trigger, so no update path can miss it). The Flink plan in",
        "-- flink_pipeline.sql already declares these columns as the tables' rowtime.",
        "",
        "CREATE OR REPLACE FUNCTION set_event_time() RETURNS trigger LANGUAGE plpgsql AS $$",
        "BEGIN",
        "  NEW.event_time := now();",
        "  RETURN NEW;",
        "END $$;",
        "",
    ]
    for t in tables:
        out.append(f"-- {t.name}: {t.event_time_reason}")
        out.append(f"ALTER TABLE {t.name} ADD COLUMN event_time timestamptz NOT NULL DEFAULT now();")
        if t.kind != "appendStream":
            out.append(f"CREATE TRIGGER {t.name}_event_time BEFORE UPDATE ON {t.name}")
            out.append("  FOR EACH ROW EXECUTE FUNCTION set_event_time();")
        out.append("")
    return "\n".join(out)


def render_event_time_doc(w: Workload, captured: list[str], cfg: dict[str, Any]) -> str:
    ooo = cfg["flink"].get("appendOutOfOrdernessMs", 30000)
    lines = [
        "# Event time",
        "",
        "Generated by cypher-lean `tools/flink_plan.py`. Every captured row has an event time: the",
        "time the row, as this version of it, came to be. Flink uses it as the table's rowtime:",
        "",
        "- **Event tables** (insert-only) use their insert time. Their rows are the events.",
        "- **State tables** (updated) are versioned tables keyed by primary key. Each version's time",
        "  is the time of the change that produced it, so an event joined `FOR SYSTEM_TIME AS OF`",
        "  its own event time sees the state as of that moment (event decorated with state).",
        "- Writers stamp event time with their transaction's `now()`. An event and a state change",
        "  written in one transaction share that time, so the event sees the change.",
        f"- Transactions commit out of start order: watermarks allow {ooo} ms of out-of-orderness.",
        "",
        "A state table's event-time column must be set by every update. That is verified against",
        "every runtime writer the analysis found (sqlc queries, inline SQL in application code,",
        "trigger and function bodies, foreign-key actions). A column that is NULL until the first",
        "update is completed with the insert time (`COALESCE(modified, created)`).",
        "",
        "Tables with no such column get a proposed `event_time` column (`proposed_event_time.sql`,",
        "not applied). The Flink plan already reads it, so apply the migration before deploying.",
        "",
        "Hard-deleted state tables: Flink applies a delete at the deleted row's last event time.",
        "Soft deletes (an update that stamps the event time) keep deletes on the event timeline.",
        "",
        "## Captured tables",
        "",
        "| table | kind | event time | source | why |",
        "|---|---|---|---|---|",
    ]
    for name in captured:
        t = w.tables[name]
        lines.append(f"| `{name}` | {t.kind} | `{_event_time_sql(t)}` | "
                     f"{t.event_time[0] if t.event_time else ''} | {t.event_time_reason} |")
    others = [t for t in sorted(w.tables.values(), key=lambda x: x.name)
              if t.name not in captured and t.event_time and t.event_time[0] == "proposed"]
    lines += ["", f"## Other tables without an event time ({len(others)})", "",
              "Not read by this plan; they would need the same column if a later plan captures them.", ""]
    lines += [f"- `{t.name}` ({t.kind}): {t.event_time_reason}" for t in others]
    return "\n".join(lines) + "\n"


# --------------------------------------------------------------------------- main

def build(cfg: dict[str, Any]) -> dict[str, Any]:
    proj = cfg["project"]
    root: Path = proj["root"]
    excludes = list(proj.get("exclude") or ["**/*_test.go", "**/tests/**", "**/testdata/**", "**/node_modules/**"])
    w = Workload()
    for f in _iter_files(_resolve_paths(root, proj.get("schema") or []), (".sql",), excludes, root):
        w.apply_schema_file(f)
    for f in _iter_files(_resolve_paths(root, proj.get("queries") or []), (".sql",), excludes, root):
        w.load_query_file(f)
    for f in _iter_files(_resolve_paths(root, proj.get("writers") or []), (".go", ".py"), excludes, root):
        w.scan_writer_file(f)
    w.apply_functions()
    w.propagate_fk_actions()
    load_stats(w, cfg)
    classify(w, cfg)
    res, sqls, excluded = compile_plan(w, cfg)
    return write_outputs(w, cfg, res, sqls, excluded)


def dump_stats(cfg: dict[str, Any], out_path: Path, default_batch_size: int = 50) -> dict[str, Any]:
    """Export a reusable `Statistics` JSON file (`tables` from `pg_stats` + auto-detected
    `batches` from `= ANY($ids)` queries) usable by `flink_plan.py`, `flink-workload`,
    `cypher-lean`, and `optimize_pg_sql`."""
    proj = cfg["project"]
    root: Path = proj["root"]
    excludes = list(proj.get("exclude") or ["**/*_test.go", "**/tests/**", "**/testdata/**", "**/node_modules/**"])
    w = Workload()
    for f in _iter_files(_resolve_paths(root, proj.get("schema") or []), (".sql",), excludes, root):
        w.apply_schema_file(f)
    for f in _iter_files(_resolve_paths(root, proj.get("queries") or []), (".sql",), excludes, root):
        w.load_query_file(f)
    load_stats(w, cfg)
    batches = list(w.statistics.get("batches") or [])
    detected = detect_batch_hints(w, default_batch_size=default_batch_size)
    existing_keys = {(b.get("query"), b["table"], b["keyColumn"]) for b in batches}
    for h in detected:
        k = (h.get("query"), h["table"], h["keyColumn"])
        if k not in existing_keys:
            batches.append(h)
    doc = {
        "statistics": {
            "tables": w.statistics.get("tables", []),
            "relationships": w.statistics.get("relationships", []),
            "batches": batches,
        }
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(doc, indent=2) + "\n")
    return doc


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--config", type=Path, required=True)
    ap.add_argument("--out-dir", type=Path, default=None, help="override output.dir")
    ap.add_argument("--dump-stats", type=Path, default=None,
                    help="write a reusable Statistics JSON (pg_stats + auto-detected batch hints) and exit")
    ap.add_argument("--batch-size", type=int, default=50,
                    help="default expectedBatchSize for auto-detected = ANY($ids) batch hints")
    args = ap.parse_args()
    cfg = load_config(args.config)
    if args.dump_stats is not None:
        doc = dump_stats(cfg, args.dump_stats, default_batch_size=args.batch_size)
        st = doc["statistics"]
        print(f"wrote {args.dump_stats}: {len(st['tables'])} tables, {len(st['batches'])} batch hints")
        return
    if args.out_dir is not None:
        cfg["output"]["dir"] = args.out_dir.resolve()
    rep = build(cfg)
    s = rep["summary"]
    print(f"tables: {s['tables']} {s['tableKinds']}")
    print(f"queries: {s['queries']} -> {s['materializedQueries']} served by {s['sinks']} materialized tables")
    print(f"captured tables (one slot each): {len(s['capturedTables'])}")
    print(f"temporal joins: {s['temporalJoins']}, interval-join sinks: {s['intervalJoinSinks']}, "
          f"regular stream joins: {s['regularStreamJoins']}")
    print(f"output: {cfg['output']['dir']}")


if __name__ == "__main__":
    main()
