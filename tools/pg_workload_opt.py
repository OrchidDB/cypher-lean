#!/usr/bin/env python3
"""
PostgreSQL SQL Workload Optimizer via Apache Flink CDC Partial Materialization.

Parses arbitrary PostgreSQL SELECT queries using `pglast` (libpg_query), lowers
them to `CypherLean.Sql.Select` wire JSON, and invokes `.lake/build/bin/flink-workload`
to compile the entire workload into:
  1. Deduplicated Flink `postgres-cdc` source DDLs
  2. Shared Flink `CREATE TEMPORARY VIEW`s + `BEGIN STATEMENT SET; ... END;`
  3. Coalesced Flink JDBC / Iceberg / Kafka sink DDLs
  4. Target-engine materialized table DDLs + auto-indexes
  5. Rewritten residual PostgreSQL (or DuckDB/Trino/ksqlDB) queries
  6. PostgreSQL backfill SQL for live validation & benchmarking
"""

from __future__ import annotations

import json
import subprocess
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
    froms: list[dict[str, Any]],
    extra_filters: list[dict[str, Any]],
    alias_map: dict[str, tuple[int, list[str]]],
    pos_counter: list[int],
) -> None:
    if isinstance(node, pg_ast.RangeVar):
        tname = node.relname
        alias = node.alias.aliasname if node.alias else tname
        pos = pos_counter[0]
        pos_counter[0] += 1
        cols = table_cols.get(tname, [])
        alias_map[alias] = (pos, cols)
        froms.append({"item": {"item": {"table": {"name": tname}}}})
    elif isinstance(node, pg_ast.RangeSubselect):
        sub_sel = lower_pg_select(node.subquery, table_cols)
        alias = node.alias.aliasname if node.alias else f"_sub_{pos_counter[0]}"
        pos = pos_counter[0]
        pos_counter[0] += 1
        sub_cols = [it["name"] for it in sub_sel["items"]]
        alias_map[alias] = (pos, sub_cols)
        froms.append({"item": {"item": {"derived": {"select": sub_sel}}}})
    elif isinstance(node, pg_ast.JoinExpr):
        _lower_from(node.larg, table_cols, froms, extra_filters, alias_map, pos_counter)
        jtype = node.jointype
        if jtype == pglast.enums.JoinType.JOIN_INNER:
            _lower_from(node.rarg, table_cols, froms, extra_filters, alias_map, pos_counter)
            if node.quals is not None:
                extra_filters.append(_lower_expr(node.quals, alias_map))
        elif jtype == pglast.enums.JoinType.JOIN_LEFT:
            # Capture right-side items for leftJoin
            r_froms: list[dict[str, Any]] = []
            r_filters: list[dict[str, Any]] = []
            _lower_from(node.rarg, table_cols, r_froms, r_filters, alias_map, pos_counter)
            r_items = [rf["item"]["item"] for rf in r_froms]
            on_expr = _lower_expr(node.quals, alias_map) if node.quals is not None else {"lit": {"value": {"bool": {"value": True}}}}
            froms.append({"leftJoin": {"items": r_items, "on": on_expr}})
        else:
            raise ValueError(f"unsupported join type: {jtype}")
    else:
        raise ValueError(f"unsupported FROM node: {type(node)}")


def _resolve_col(fields: tuple[Any, ...], alias_map: dict[str, tuple[int, list[str]]]) -> dict[str, Any]:
    parts = [_sval(f) for f in fields]
    if len(parts) == 2:
        alias, col = parts
        if alias not in alias_map:
            raise ValueError(f"unknown table alias '{alias}' (known: {list(alias_map.keys())})")
        pos, _ = alias_map[alias]
        return {"col": {"lvl": 0, "pos": pos, "column": col}}
    elif len(parts) == 1:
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
            # Convert float string to integer if integral, else IEEE-754 bits
            import struct
            fval = float(val.fval)
            bits = struct.unpack(">Q", struct.pack(">d", fval))[0]
            return {"lit": {"value": {"float": {"bits": bits}}}}
        raise ValueError(f"unsupported A_Const val: {type(val)}")
    if isinstance(node, pg_ast.A_Expr):
        op = _sval(node.name[0])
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
        raise ValueError(f"unsupported operator '{op}'")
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
    if isinstance(node, pg_ast.FuncCall):
        fname = _sval(node.funcname[-1]).lower()
        if fname == "count" and node.agg_star:
            return {"countStar": {}}
        if fname in AGG_FNS:
            arg = _lower_expr(node.args[0], alias_map)
            return {"agg": {"fn": AGG_FNS[fname], "arg": arg}}
        if fname == "abs":
            return {"abs": {"a": _lower_expr(node.args[0], alias_map)}}
        raise ValueError(f"unsupported function '{fname}'")
    raise ValueError(f"unsupported expression node: {type(node)}")


def lower_pg_select(stmt: pg_ast.SelectStmt, table_cols: dict[str, list[str]]) -> dict[str, Any]:
    froms: list[dict[str, Any]] = []
    filters: list[dict[str, Any]] = []
    alias_map: dict[str, tuple[int, list[str]]] = {}
    pos_counter = [0]

    for f in stmt.fromClause or ():
        _lower_from(f, table_cols, froms, filters, alias_map, pos_counter)

    if stmt.whereClause is not None:
        filters.append(_lower_expr(stmt.whereClause, alias_map))

    items: list[dict[str, Any]] = []
    for idx, rt in enumerate(stmt.targetList or ()):
        assert isinstance(rt, pg_ast.ResTarget)
        expr = _lower_expr(rt.val, alias_map)
        if rt.name:
            name = rt.name
        elif isinstance(rt.val, pg_ast.ColumnRef):
            name = _sval(rt.val.fields[-1])
        else:
            name = f"_col_{idx}"
        items.append({"expr": expr, "name": name})

    has_agg = any(
        "countStar" in it["expr"] or "agg" in it["expr"] for it in items
    )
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
        raise ValueError(f"expected a single SELECT statement, got: {sql_text}")
    return lower_pg_select(parsed[0].stmt, _table_col_map(mapping))


def optimize_pg_workload(
    mapping: dict[str, Any],
    sql_queries: list[str],
    config: dict[str, Any] | None = None,
) -> dict[str, Any]:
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
