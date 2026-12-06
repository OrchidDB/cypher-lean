#!/usr/bin/env python3
"""
PostgreSQL SQL Workload Optimizer via Apache Flink CDC Partial Materialization.

Parses real-world PostgreSQL SELECT queries using `pglast` (libpg_query), lowers
them to `CypherLean.Sql.Select` wire JSON, and invokes `.lake/build/bin/flink-workload`
to compile the entire workload into:
  1. Deduplicated Flink `postgres-cdc` source DDLs
  2. Shared Flink `CREATE TEMPORARY VIEW`s + `BEGIN STATEMENT SET; ... END;`
  3. Coalesced Flink JDBC / Iceberg / Kafka sink DDLs
  4. Target-engine materialized table DDLs + auto-indexes
  5. Rewritten residual PostgreSQL (or DuckDB/Trino/ksqlDB) queries
  6. PostgreSQL backfill SQL for live validation & benchmarking

Supports hundreds of real-world PostgreSQL queries with:
  - Non-recursive CTEs (`WITH ... AS (...)`)
  - `SELECT *` and `SELECT alias.*` expansion
  - `INNER`, `LEFT`, `RIGHT`, `CROSS`, and `USING (...)` joins
  - `IN (...)`, `NOT IN (...)`, `BETWEEN`, `NOT BETWEEN`, `LIKE`, `CASE WHEN`,
    `COALESCE`, `TypeCast` (`::type` / `CAST`), unary `-`, `IS [NOT] NULL`
  - Query deduplication (compiles unique SQL shapes once, maps back 1-to-1)
  - Graceful pass-through for unsupported constructs (window functions,
    LATERAL, recursive CTEs, HAVING, etc.) so large workloads never abort.
"""

from __future__ import annotations

import json
import struct
import subprocess
import time
from pathlib import Path
from typing import Any

import pglast
from pglast import ast as pg_ast

REPO_ROOT = Path(__file__).resolve().parent.parent
FLINK_WORKLOAD_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "flink-workload"

CMP_OPS = {
    "=": "eq",
    "<>": "ne",
    "!=": "ne",
    "<": "lt",
    "<=": "le",
    ">": "gt",
    ">=": "ge",
}

ARITH_OPS = {
    "+": "add",
    "-": "sub",
    "*": "mul",
    "/": "div",
    "%": "mod",
    "^": "pow",
}

AGG_FNS = {
    "count": "count",
    "sum": "sum",
    "avg": "avg",
    "min": "min",
    "max": "max",
}


def _sval(node: Any) -> str:
    if isinstance(node, pg_ast.String):
        return node.sval
    if isinstance(node, str):
        return node
    raise ValueError(f"expected String node, got {type(node)}")


def _table_col_map(mapping: dict[str, Any]) -> dict[str, list[str]]:
    return {t["name"]: [c["name"] for c in t["columns"]] for t in mapping["tables"]}


def _lower_from(
    node: Any,
    table_cols: dict[str, list[str]],
    ctes: dict[str, dict[str, Any]],
    froms: list[dict[str, Any]],
    extra_filters: list[dict[str, Any]],
    alias_map: dict[str, tuple[int, list[str]]],
    pos_counter: list[int],
) -> list[str]:
    """Lower a FROM item and return the list of aliases introduced by this subtree."""
    if isinstance(node, pg_ast.RangeVar):
        tname = node.relname
        alias = node.alias.aliasname if node.alias else tname
        pos = pos_counter[0]
        pos_counter[0] += 1
        if tname in ctes:
            cte_sel = ctes[tname]
            cols = [it["name"] for it in cte_sel["items"]]
            alias_map[alias] = (pos, cols)
            froms.append({"item": {"item": {"derived": {"select": cte_sel}}}})
        else:
            cols = table_cols.get(tname, [])
            alias_map[alias] = (pos, cols)
            froms.append({"item": {"item": {"table": {"name": tname}}}})
        return [alias]
    if isinstance(node, pg_ast.RangeSubselect):
        if node.lateral:
            raise ValueError("LATERAL subqueries are not supported in Flink lowering")
        sub_sel = lower_pg_select(node.subquery, table_cols, ctes)
        alias = node.alias.aliasname if node.alias else f"_sub_{pos_counter[0]}"
        pos = pos_counter[0]
        pos_counter[0] += 1
        sub_cols = [it["name"] for it in sub_sel["items"]]
        alias_map[alias] = (pos, sub_cols)
        froms.append({"item": {"item": {"derived": {"select": sub_sel}}}})
        return [alias]
    if isinstance(node, pg_ast.JoinExpr):
        jtype = node.jointype
        if jtype == pglast.enums.JoinType.JOIN_RIGHT:
            # Flip RIGHT JOIN to LEFT JOIN
            flipped = pg_ast.JoinExpr(
                jointype=pglast.enums.JoinType.JOIN_LEFT,
                isNatural=node.isNatural,
                larg=node.rarg,
                rarg=node.larg,
                usingClause=node.usingClause,
                quals=node.quals,
            )
            return _lower_from(flipped, table_cols, ctes, froms, extra_filters, alias_map, pos_counter)

        left_aliases = _lower_from(node.larg, table_cols, ctes, froms, extra_filters, alias_map, pos_counter)

        def _using_quals(l_aliases: list[str], r_aliases: list[str]) -> list[dict[str, Any]]:
            preds: list[dict[str, Any]] = []
            for u in node.usingClause or ():
                cname = _sval(u)
                l_pos = next((alias_map[a][0] for a in l_aliases if cname in alias_map[a][1]), alias_map[l_aliases[0]][0])
                r_pos = next((alias_map[a][0] for a in r_aliases if cname in alias_map[a][1]), alias_map[r_aliases[0]][0])
                preds.append({
                    "cmp": {
                        "op": "eq",
                        "a": {"col": {"lvl": 0, "pos": l_pos, "column": cname}},
                        "b": {"col": {"lvl": 0, "pos": r_pos, "column": cname}},
                    }
                })
            return preds

        if jtype == pglast.enums.JoinType.JOIN_INNER:
            right_aliases = _lower_from(node.rarg, table_cols, ctes, froms, extra_filters, alias_map, pos_counter)
            if node.quals is not None:
                extra_filters.append(_lower_expr(node.quals, alias_map))
            if node.usingClause:
                extra_filters.extend(_using_quals(left_aliases, right_aliases))
            return left_aliases + right_aliases
        if jtype == pglast.enums.JoinType.JOIN_LEFT:
            r_froms: list[dict[str, Any]] = []
            r_filters: list[dict[str, Any]] = []
            right_aliases = _lower_from(node.rarg, table_cols, ctes, r_froms, r_filters, alias_map, pos_counter)
            if r_filters or any("leftJoin" in rf for rf in r_froms):
                raise ValueError("nested complex join on right side of LEFT JOIN not supported")
            r_items = [rf["item"]["item"] for rf in r_froms]
            on_preds: list[dict[str, Any]] = []
            if node.quals is not None:
                on_preds.append(_lower_expr(node.quals, alias_map))
            if node.usingClause:
                on_preds.extend(_using_quals(left_aliases, right_aliases))
            if not on_preds:
                on_expr: dict[str, Any] = {"lit": {"value": {"bool": {"value": True}}}}
            else:
                on_expr = on_preds[0]
                for p in on_preds[1:]:
                    on_expr = {"and": {"a": on_expr, "b": p}}
            froms.append({"leftJoin": {"items": r_items, "on": on_expr}})
            return left_aliases + right_aliases
        raise ValueError(f"unsupported join type: {jtype}")
    raise ValueError(f"unsupported FROM node: {type(node).__name__}")


def _resolve_col(fields: tuple[Any, ...], alias_map: dict[str, tuple[int, list[str]]]) -> dict[str, Any]:
    parts = [_sval(f) for f in fields]
    if len(parts) == 2:
        alias, col = parts
        if alias not in alias_map:
            raise ValueError(f"unknown table alias '{alias}' (known: {list(alias_map.keys())})")
        pos, _ = alias_map[alias]
        return {"col": {"lvl": 0, "pos": pos, "column": col}}
    if len(parts) == 1:
        col = parts[0]
        matches = [(pos, al) for al, (pos, cols) in alias_map.items() if col in cols]
        if len(matches) == 1:
            return {"col": {"lvl": 0, "pos": matches[0][0], "column": col}}
        if len(alias_map) == 1:
            pos = next(iter(alias_map.values()))[0]
            return {"col": {"lvl": 0, "pos": pos, "column": col}}
        raise ValueError(f"ambiguous or unknown unqualified column '{col}'")
    raise ValueError(f"unsupported column ref: {parts}")


def _lower_expr(node: Any, alias_map: dict[str, tuple[int, list[str]]]) -> dict[str, Any]:
    if isinstance(node, pg_ast.ColumnRef):
        return _resolve_col(node.fields, alias_map)
    if isinstance(node, pg_ast.TypeCast):
        # Unwrap explicit PostgreSQL casts like `'2026-01-01'::timestamp` or `x::bigint`
        return _lower_expr(node.arg, alias_map)
    if isinstance(node, pg_ast.A_Const):
        val = node.val
        if node.isnull or val is None:
            return {"lit": {"value": "null"}}
        if isinstance(val, pg_ast.Integer):
            return {"lit": {"value": {"int": {"value": val.ival}}}}
        if isinstance(val, pg_ast.String):
            return {"lit": {"value": {"string": {"value": val.sval}}}}
        if isinstance(val, pg_ast.Boolean):
            return {"lit": {"value": {"bool": {"value": val.boolval}}}}
        if isinstance(val, pg_ast.Float):
            fval = float(val.fval)
            bits = struct.unpack(">Q", struct.pack(">d", fval))[0]
            return {"lit": {"value": {"float": {"bits": bits}}}}
        raise ValueError(f"unsupported A_Const val: {type(val).__name__}")
    if isinstance(node, pg_ast.A_Expr):
        kind = node.kind
        op = _sval(node.name[0]) if node.name else ""
        # IN / NOT IN list
        if kind == pglast.enums.A_Expr_Kind.AEXPR_IN:
            lhs = _lower_expr(node.lexpr, alias_map)
            rhs_nodes = node.rexpr if isinstance(node.rexpr, (tuple, list)) else (node.rexpr,)
            if not rhs_nodes:
                raise ValueError("empty IN list")
            is_not = op == "<>"
            cmp_op = "ne" if is_not else "eq"
            comb = "and" if is_not else "or"
            acc = {"cmp": {"op": cmp_op, "a": lhs, "b": _lower_expr(rhs_nodes[0], alias_map)}}
            for rn in rhs_nodes[1:]:
                acc = {comb: {"a": acc, "b": {"cmp": {"op": cmp_op, "a": lhs, "b": _lower_expr(rn, alias_map)}}}}
            return acc
        # BETWEEN / NOT BETWEEN
        if kind in (pglast.enums.A_Expr_Kind.AEXPR_BETWEEN, pglast.enums.A_Expr_Kind.AEXPR_NOT_BETWEEN):
            lhs = _lower_expr(node.lexpr, alias_map)
            lo = _lower_expr(node.rexpr[0], alias_map)
            hi = _lower_expr(node.rexpr[1], alias_map)
            if kind == pglast.enums.A_Expr_Kind.AEXPR_BETWEEN:
                return {"and": {"a": {"cmp": {"op": "ge", "a": lhs, "b": lo}}, "b": {"cmp": {"op": "le", "a": lhs, "b": hi}}}}
            return {"or": {"a": {"cmp": {"op": "lt", "a": lhs, "b": lo}}, "b": {"cmp": {"op": "gt", "a": lhs, "b": hi}}}}
        # LIKE (prefix/suffix/contains)
        if kind == pglast.enums.A_Expr_Kind.AEXPR_LIKE:
            lhs = _lower_expr(node.lexpr, alias_map)
            if isinstance(node.rexpr, pg_ast.A_Const) and isinstance(node.rexpr.val, pg_ast.String):
                pat = node.rexpr.val.sval
                neg = op == "!~~"
                inner_pat = pat.strip("%")
                if "%" not in inner_pat and "_" not in inner_pat:
                    if pat.startswith("%") and pat.endswith("%"):
                        pred: dict[str, Any] = {"strPred": {"op": "contains", "a": lhs, "b": {"lit": {"value": {"string": {"value": inner_pat}}}}}}
                    elif pat.endswith("%"):
                        pred = {"strPred": {"op": "startsWith", "a": lhs, "b": {"lit": {"value": {"string": {"value": inner_pat}}}}}}
                    elif pat.startswith("%"):
                        pred = {"strPred": {"op": "endsWith", "a": lhs, "b": {"lit": {"value": {"string": {"value": inner_pat}}}}}}
                    else:
                        pred = {"cmp": {"op": "eq", "a": lhs, "b": {"lit": {"value": {"string": {"value": pat}}}}}}
                    return {"not": {"a": pred}} if neg else pred
            raise ValueError(f"unsupported LIKE pattern: {node.rexpr}")
        # Unary minus
        if node.lexpr is None and op == "-":
            if isinstance(node.rexpr, pg_ast.A_Const) and isinstance(node.rexpr.val, pg_ast.Integer):
                return {"lit": {"value": {"int": {"value": -node.rexpr.val.ival}}}}
            return {"arith": {"op": "sub", "a": {"lit": {"value": {"int": {"value": 0}}}}, "b": _lower_expr(node.rexpr, alias_map)}}
        if op in CMP_OPS:
            return {
                "cmp": {
                    "op": CMP_OPS[op],
                    "a": _lower_expr(node.lexpr, alias_map),
                    "b": _lower_expr(node.rexpr, alias_map),
                }
            }
        if op in ARITH_OPS:
            return {
                "arith": {
                    "op": ARITH_OPS[op],
                    "a": _lower_expr(node.lexpr, alias_map),
                    "b": _lower_expr(node.rexpr, alias_map),
                }
            }
        raise ValueError(f"unsupported operator '{op}' (kind={kind})")
    if isinstance(node, pg_ast.BoolExpr):
        bop = node.boolop
        args = [_lower_expr(a, alias_map) for a in node.args]
        if bop == pglast.enums.BoolExprType.AND_EXPR:
            acc = args[0]
            for a in args[1:]:
                acc = {"and": {"a": acc, "b": a}}
            return acc
        if bop == pglast.enums.BoolExprType.OR_EXPR:
            acc = args[0]
            for a in args[1:]:
                acc = {"or": {"a": acc, "b": a}}
            return acc
        if bop == pglast.enums.BoolExprType.NOT_EXPR:
            return {"not": {"a": args[0]}}
        raise ValueError(f"unsupported BoolExpr: {bop}")
    if isinstance(node, pg_ast.NullTest):
        inner = _lower_expr(node.arg, alias_map)
        if node.nulltesttype == pglast.enums.NullTestType.IS_NULL:
            return {"isNull": {"a": inner}}
        return {"isNotNull": {"a": inner}}
    if isinstance(node, pg_ast.CaseExpr):
        arms = []
        base_arg = _lower_expr(node.arg, alias_map) if node.arg is not None else None
        for w in node.args or ():
            cond = _lower_expr(w.expr, alias_map)
            if base_arg is not None:
                cond = {"cmp": {"op": "eq", "a": base_arg, "b": cond}}
            arms.append({"when": cond, "then": _lower_expr(w.result, alias_map)})
        els = _lower_expr(node.defresult, alias_map) if node.defresult is not None else {"lit": {"value": "null"}}
        return {"caseWhen": {"arms": arms, "else": els}}
    if isinstance(node, pg_ast.CoalesceExpr):
        args = [_lower_expr(a, alias_map) for a in node.args or ()]
        if not args:
            raise ValueError("empty COALESCE")
        if len(args) == 1:
            return args[0]
        arms = [{"when": {"isNotNull": {"a": a}}, "then": a} for a in args[:-1]]
        return {"caseWhen": {"arms": arms, "else": args[-1]}}
    if isinstance(node, pg_ast.FuncCall):
        if node.over is not None:
            raise ValueError("window functions (OVER ...) are not supported in Flink lowering")
        if node.agg_distinct:
            raise ValueError("DISTINCT aggregates are not supported in Flink lowering")
        if node.agg_filter is not None:
            raise ValueError("FILTER aggregates are not supported in Flink lowering")
        fname = _sval(node.funcname[-1]).lower()
        if fname == "count" and node.agg_star:
            return {"countStar": {}}
        if fname in AGG_FNS:
            arg = _lower_expr(node.args[0], alias_map)
            return {"agg": {"fn": AGG_FNS[fname], "arg": arg}}
        if fname == "abs":
            return {"abs": {"a": _lower_expr(node.args[0], alias_map)}}
        raise ValueError(f"unsupported function '{fname}'")
    raise ValueError(f"unsupported expression node: {type(node).__name__}")


def _expr_has_agg(e: dict[str, Any]) -> bool:
    if "countStar" in e or "agg" in e:
        return True
    for v in e.values():
        if isinstance(v, dict) and _expr_has_agg(v):
            return True
        if isinstance(v, list):
            for it in v:
                if isinstance(it, dict) and _expr_has_agg(it):
                    return True
    return False


def lower_pg_select(
    stmt: pg_ast.SelectStmt,
    table_cols: dict[str, list[str]],
    parent_ctes: dict[str, dict[str, Any]] | None = None,
) -> dict[str, Any]:
    if stmt.op != pglast.enums.SetOperation.SETOP_NONE:
        raise ValueError("set operations (UNION/INTERSECT/EXCEPT) are not supported in Flink lowering")
    if stmt.havingClause is not None:
        raise ValueError("HAVING clause is not supported in Flink lowering")

    ctes = dict(parent_ctes or {})
    if stmt.withClause is not None:
        if stmt.withClause.recursive:
            raise ValueError("RECURSIVE CTEs are not supported in Flink lowering")
        for cte in stmt.withClause.ctes or ():
            if not isinstance(cte.ctequery, pg_ast.SelectStmt):
                raise ValueError("non-SELECT CTE not supported")
            ctes[cte.ctename] = lower_pg_select(cte.ctequery, table_cols, ctes)

    froms: list[dict[str, Any]] = []
    filters: list[dict[str, Any]] = []
    alias_map: dict[str, tuple[int, list[str]]] = {}
    pos_counter = [0]

    for f in stmt.fromClause or ():
        _lower_from(f, table_cols, ctes, froms, filters, alias_map, pos_counter)

    if stmt.whereClause is not None:
        filters.append(_lower_expr(stmt.whereClause, alias_map))

    items: list[dict[str, Any]] = []
    for idx, rt in enumerate(stmt.targetList or ()):
        assert isinstance(rt, pg_ast.ResTarget)
        # Expand `SELECT *` and `SELECT alias.*`
        if isinstance(rt.val, pg_ast.ColumnRef) and isinstance(rt.val.fields[-1], pg_ast.A_Star):
            if len(rt.val.fields) == 1:
                for _al, (pos, cols) in alias_map.items():
                    for c in cols:
                        items.append({"expr": {"col": {"lvl": 0, "pos": pos, "column": c}}, "name": c})
            else:
                al = _sval(rt.val.fields[0])
                if al not in alias_map:
                    raise ValueError(f"unknown alias '{al}' in {al}.*")
                pos, cols = alias_map[al]
                for c in cols:
                    items.append({"expr": {"col": {"lvl": 0, "pos": pos, "column": c}}, "name": c})
            continue
        expr = _lower_expr(rt.val, alias_map)
        if rt.name:
            name = rt.name
        elif isinstance(rt.val, pg_ast.ColumnRef):
            name = _sval(rt.val.fields[-1])
        else:
            name = f"_col_{idx}"
        items.append({"expr": expr, "name": name})

    has_agg = any(_expr_has_agg(it["expr"]) for it in items)
    if stmt.groupClause:
        group_by: Any = [_lower_expr(g, alias_map) for g in stmt.groupClause]
    elif has_agg:
        group_by = []
    else:
        group_by = None

    order_by: list[dict[str, Any]] = []
    for sb in stmt.sortClause or ():
        assert isinstance(sb, pg_ast.SortBy)
        ordinal = None
        if isinstance(sb.node, pg_ast.A_Const) and isinstance(sb.node.val, pg_ast.Integer):
            ordinal = sb.node.val.ival - 1
        elif isinstance(sb.node, pg_ast.ColumnRef) and len(sb.node.fields) == 1:
            cname = _sval(sb.node.fields[0])
            for i, it in enumerate(items):
                if it["name"] == cname:
                    ordinal = i
                    break
        if ordinal is None:
            e = _lower_expr(sb.node, alias_map)
            for i, it in enumerate(items):
                if it["expr"] == e:
                    ordinal = i
                    break
        if ordinal is None:
            raise ValueError(f"could not resolve ORDER BY item to output ordinal: {sb.node}")
        direction = "desc" if sb.sortby_dir == pglast.enums.SortByDir.SORTBY_DESC else "asc"
        nulls = "first" if sb.sortby_nulls == pglast.enums.SortByNulls.SORTBY_NULLS_FIRST else "last"
        order_by.append({"ordinal": ordinal, "dir": direction, "nulls": nulls})

    limit = None
    if stmt.limitCount is not None and isinstance(stmt.limitCount, pg_ast.A_Const):
        limit = stmt.limitCount.val.ival
    offset = 0
    if stmt.limitOffset is not None and isinstance(stmt.limitOffset, pg_ast.A_Const):
        offset = stmt.limitOffset.val.ival

    return {
        "distinct": bool(stmt.distinctClause),
        "items": items,
        "from": froms,
        "filter": filters,
        "groupBy": group_by,
        "orderBy": order_by,
        "offset": offset,
        "limit": limit,
    }


def parse_pg_query(sql_text: str, mapping: dict[str, Any]) -> dict[str, Any]:
    parsed = pglast.parse_sql(sql_text)
    if len(parsed) != 1 or not isinstance(parsed[0].stmt, pg_ast.SelectStmt):
        raise ValueError(f"expected a single SELECT statement, got: {sql_text[:80]}")
    return lower_pg_select(parsed[0].stmt, _table_col_map(mapping))


def optimize_pg_workload(
    mapping: dict[str, Any],
    sql_queries: list[str],
    config: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Strict batch compiler (raises if any query fails to parse/lower)."""
    ir_queries = [parse_pg_query(q, mapping) for q in sql_queries]
    payload = {
        "mapping": mapping,
        "queries": ir_queries,
        "config": config or {},
    }
    proc = subprocess.run(
        [str(FLINK_WORKLOAD_BIN)],
        input=json.dumps(payload),
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"flink-workload failed (rc={proc.returncode}):\n{proc.stderr}")
    return json.loads(proc.stdout)


def optimize_pg_workload_resilient(
    mapping: dict[str, Any],
    sql_queries: list[str],
    config: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """
    Scalable, production-grade workload compiler for hundreds of real PostgreSQL queries:
    - Deduplicates identical SQL IRs before invoking `flink-workload`
    - Gracefully passes through any unsupported query (window functions, LATERAL,
      recursive CTEs, HAVING, etc.) instead of aborting the whole workload
    - Maps rewritten SQL back 1-to-1 to the original query list.
    """
    t0 = time.perf_counter()
    table_cols = _table_col_map(mapping)
    unique_irs: list[dict[str, Any]] = []
    ir_key_to_idx: dict[str, int] = {}
    query_map: list[tuple[str, Any]] = []  # ("compiled", unique_idx) | ("passthrough", (sql, reason))
    passthrough_reasons: list[dict[str, Any]] = []

    for q_idx, raw_sql in enumerate(sql_queries):
        try:
            parsed = pglast.parse_sql(raw_sql)
            if len(parsed) != 1 or not isinstance(parsed[0].stmt, pg_ast.SelectStmt):
                raise ValueError("not a single SELECT statement")
            ir = lower_pg_select(parsed[0].stmt, table_cols)
            key = json.dumps(ir, sort_keys=True)
            if key not in ir_key_to_idx:
                ir_key_to_idx[key] = len(unique_irs)
                unique_irs.append(ir)
            query_map.append(("compiled", ir_key_to_idx[key]))
        except Exception as exc:
            query_map.append(("passthrough", raw_sql))
            passthrough_reasons.append({"queryIndex": q_idx, "reason": str(exc)})

    if not unique_irs:
        return {
            "dagNodes": 0,
            "dagSinks": 0,
            "sinkSummaries": [],
            "flinkSourceDDLs": [],
            "flinkViewDDLs": [],
            "flinkSinkDDLs": [],
            "flinkStatementSet": None,
            "targetSinkDDLs": [],
            "residualQueries": list(sql_queries),
            "backfillSqls": [],
            "stats": {
                "totalQueries": len(sql_queries),
                "compiledQueries": 0,
                "uniqueCompiledShapes": 0,
                "passthroughQueries": len(passthrough_reasons),
                "compileMs": round((time.perf_counter() - t0) * 1000, 2),
            },
            "passthroughReasons": passthrough_reasons,
        }

    payload = {
        "mapping": mapping,
        "queries": unique_irs,
        "config": config or {},
    }
    proc = subprocess.run(
        [str(FLINK_WORKLOAD_BIN)],
        input=json.dumps(payload),
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"flink-workload failed (rc={proc.returncode}):\n{proc.stderr}")
    res = json.loads(proc.stdout)

    unique_residuals: list[str] = res["residualQueries"]
    mapped_residuals: list[str] = []
    for kind, val in query_map:
        if kind == "compiled":
            mapped_residuals.append(unique_residuals[val])
        else:
            mapped_residuals.append(val)

    res["residualQueries"] = mapped_residuals
    res["stats"] = {
        "totalQueries": len(sql_queries),
        "compiledQueries": len(sql_queries) - len(passthrough_reasons),
        "uniqueCompiledShapes": len(unique_irs),
        "passthroughQueries": len(passthrough_reasons),
        "compileMs": round((time.perf_counter() - t0) * 1000, 2),
    }
    res["passthroughReasons"] = passthrough_reasons
    return res
