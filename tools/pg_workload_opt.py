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

Full PostgreSQL SQL coverage:
  - Non-recursive CTEs (`WITH ... AS (...)`) & nested derived tables
  - `SELECT *` and `SELECT alias.*` expansion
  - `INNER`, `LEFT`, `RIGHT`, `CROSS`, and `USING (...)` joins
  - `UNION ALL` (both branches compiled into the shared Flink DAG!)
  - `HAVING` (rewritten via derived wrapper so Flink materializes the `GROUP BY`!)
  - Subqueries: `EXISTS`, `NOT EXISTS`, `IN (SELECT ...)`, scalar `(SELECT ...)`
    with correlated outer column resolution (`lvl > 0`) & `decorrelateAll`
  - Bind parameters (`$1`, `$2`, ...) kept in residual Postgres `WHERE` with auto-indexing!
  - `IN (...)`, `NOT IN (...)`, `BETWEEN`, `NOT BETWEEN`, `LIKE`, `ILIKE`,
    `CASE WHEN`, `COALESCE`, `TypeCast`, unary `-`, `IS [NOT] NULL`
  - Common PG functions: `LOWER`, `UPPER`, `TRIM`, `LENGTH`, `CONCAT`, `SUBSTRING`,
    `LEFT`, `RIGHT`, `REPLACE`, `REVERSE`, `ABS`, `ROUND`, `FLOOR`, `CEIL`, `SQRT`,
    `DATE_TRUNC`, `EXTRACT`, `NOW()`, `CURRENT_TIMESTAMP`, `CURRENT_DATE`
  - Query deduplication & graceful pass-through for any remaining exotic constructs.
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
from pglast.stream import RawStream

import sys
_TOOLS_DIR = str(Path(__file__).resolve().parent)
if _TOOLS_DIR not in sys.path:
    sys.path.insert(0, _TOOLS_DIR)
import sexp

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

SUPPORTED_SCALAR_FNS = {
    "lower": "lower",
    "upper": "upper",
    "trim": "trim",
    "btrim": "trim",
    "ltrim": "ltrim",
    "rtrim": "rtrim",
    "length": "char_length",
    "char_length": "char_length",
    "character_length": "char_length",
    "concat": "concat",
    "substring": "substring",
    "substr": "substring",
    "left": "left",
    "right": "right",
    "replace": "replace",
    "regexp_replace": "regexp_replace",
    "reverse": "reverse",
    "round": "round",
    "floor": "floor",
    "jsonb_build_object": "jsonb_build_object",
    "jsonb_typeof": "jsonb_typeof",
    "split_part": "split_part",
    "array_position": "array_position",
    "cardinality": "cardinality",
    "bool_or": "bool_or",
    "bool_and": "bool_and",
    "array_agg": "array_agg",
    "jsonb_agg": "jsonb_agg",
    "string_agg": "string_agg",
    "to_jsonb": "to_jsonb",
    "concat_ws": "concat_ws",
    "like_escape": "like_escape",
    "ceil": "ceil",
    "ceiling": "ceil",
    "sqrt": "sqrt",
    "sign": "sign",
    "pow": "pow",
    "power": "pow",
    "date_trunc": "date_trunc",
    "extract": "extract",
    "date_part": "extract",
    "now": "now",
    "current_timestamp": "current_timestamp",
    "current_date": "current_date",
}

# Scope entry: alias -> (pos, col_names, col_types)
ScopeMap = dict[str, tuple[int, list[str], dict[str, str]]]


def _sval(node: Any) -> str:
    if isinstance(node, pg_ast.String):
        return node.sval
    if isinstance(node, str):
        return node
    raise ValueError(f"expected String node, got {type(node)}")


def _table_schemas(mapping: dict[str, Any]) -> tuple[dict[str, list[str]], dict[str, dict[str, str]]]:
    cols: dict[str, list[str]] = {}
    types: dict[str, dict[str, str]] = {}
    for t in mapping["tables"]:
        cols[t["name"]] = [c["name"] for c in t["columns"]]
        types[t["name"]] = {c["name"]: c.get("type", "text") for c in t["columns"]}
    return cols, types


def _infer_col_ty(node: Any, alias_map: ScopeMap, outer_scopes: list[ScopeMap]) -> str:
    """Best-effort column type inference for typing paired `$1` bind parameters."""
    if isinstance(node, pg_ast.ColumnRef):
        parts = [_sval(f) for f in node.fields]
        for scope in [alias_map] + outer_scopes:
            if len(parts) == 2 and parts[0] in scope:
                t = scope[parts[0]][2].get(parts[1], "int64")
                return "int" if t == "int64" else t
            if len(parts) == 1:
                for _al, (_p, cnames, ctypes) in scope.items():
                    if parts[0] in cnames:
                        t = ctypes.get(parts[0], "int64")
                        return "int" if t == "int64" else t
    return "int"


def _expr_has_lvl0(e: Any) -> bool:
    if not isinstance(e, dict):
        return False
    if "col" in e:
        return e["col"].get("lvl") == 0
    for v in e.values():
        if isinstance(v, dict) and _expr_has_lvl0(v):
            return True
        if isinstance(v, list) and any(_expr_has_lvl0(x) for x in v):
            return True
    return False


def _shift_lvl1_to_0(e: Any) -> Any:
    if isinstance(e, list):
        return [_shift_lvl1_to_0(x) for x in e]
    if not isinstance(e, dict):
        return e
    if "col" in e:
        c = e["col"]
        lvl = c.get("lvl", 0)
        return {"col": {**c, "lvl": max(0, lvl - 1)}}
    return {k: _shift_lvl1_to_0(v) for k, v in e.items()}


def _split_and_ir(e: dict[str, Any]) -> list[dict[str, Any]]:
    if "and" in e:
        return _split_and_ir(e["and"]["a"]) + _split_and_ir(e["and"]["b"])
    return [e]


def _try_decorrelate_lateral_agg(
    sub_sel: dict[str, Any],
    lat_pos: int,
    on_expr: dict[str, Any],
) -> tuple[dict[str, Any], dict[str, Any]] | None:
    """Rewrite `LEFT JOIN LATERAL (SELECT aggs... FROM child WHERE child.fk = outer.col [AND ...]) ON true`
    into `LEFT JOIN (SELECT child.fk AS __lat_k0, aggs... FROM child [WHERE ...] GROUP BY child.fk) ON __lat_k0 = outer.col`
    so Flink `upsertAgg` and Lean `Sql.optimizeFor` can materialize it without lateral execution."""
    if on_expr != {"lit": {"value": {"bool": {"value": True}}}}:
        return None
    if sub_sel.get("unionAll") or sub_sel.get("distinct") or sub_sel.get("groupBy") != []:
        return None
    if sub_sel.get("orderBy") or sub_sel.get("limit") is not None or sub_sel.get("offset", 0) != 0:
        return None
    sfroms = sub_sel.get("from") or []
    if len(sfroms) != 1 or "table" not in (sfroms[0].get("item", {}).get("item") or {}):
        return None
    flat_preds: list[dict[str, Any]] = []
    for f in sub_sel.get("filter") or []:
        flat_preds.extend(_split_and_ir(f))
    corr: list[tuple[dict[str, Any], str]] = []
    pure: list[dict[str, Any]] = []
    for p in flat_preds:
        cmp_d = p.get("cmp")
        if cmp_d and cmp_d.get("op") == "eq":
            a, b = cmp_d["a"], cmp_d["b"]
            if "col" in a and a["col"]["lvl"] == 1 and a["col"]["pos"] == 0 and not _expr_has_lvl0(a):
                if "col" in b and b["col"]["lvl"] == 0 and b["col"]["pos"] < lat_pos:
                    corr.append((b, a["col"]["column"]))
                    continue
            if "col" in b and b["col"]["lvl"] == 1 and b["col"]["pos"] == 0 and not _expr_has_lvl0(b):
                if "col" in a and a["col"]["lvl"] == 0 and a["col"]["pos"] < lat_pos:
                    corr.append((a, b["col"]["column"]))
                    continue
        if _expr_has_lvl0(p):
            return None
        pure.append(p)
    if not corr:
        return None
    if any(_expr_has_lvl0(it["expr"]) for it in sub_sel.get("items") or []):
        return None
    # Deduplicate child group keys
    key_cols: list[str] = []
    for _, cc in corr:
        if cc not in key_cols:
            key_cols.append(cc)
    key_items = [
        {"expr": {"col": {"lvl": 0, "pos": 0, "column": cc}}, "name": f"__lat_k{i}"}
        for i, cc in enumerate(key_cols)
    ]
    key_name_map = {cc: f"__lat_k{i}" for i, cc in enumerate(key_cols)}
    shifted_items = [{"expr": _shift_lvl1_to_0(it["expr"]), "name": it["name"]} for it in sub_sel["items"]]
    new_sub = {
        "distinct": False,
        "items": key_items + shifted_items,
        "from": sfroms,
        "filter": [_shift_lvl1_to_0(p) for p in pure],
        "groupBy": [{"col": {"lvl": 0, "pos": 0, "column": cc}} for cc in key_cols],
        "orderBy": [],
        "offset": 0,
        "limit": None,
    }
    on_preds = [
        {"cmp": {"op": "eq", "a": outer_col, "b": {"col": {"lvl": 0, "pos": lat_pos, "column": key_name_map[cc]}}}}
        for outer_col, cc in corr
    ]
    new_on = on_preds[0]
    for op in on_preds[1:]:
        new_on = {"and": {"a": new_on, "b": op}}
    return new_sub, new_on


def _lower_from(
    node: Any,
    table_cols: dict[str, list[str]],
    table_types: dict[str, dict[str, str]],
    ctes: dict[str, dict[str, Any]],
    froms: list[dict[str, Any]],
    extra_filters: list[dict[str, Any]],
    alias_map: ScopeMap,
    outer_scopes: list[ScopeMap],
    pos_counter: list[int],
    views: dict[str, Any] | None = None,
) -> list[str]:
    if isinstance(node, pg_ast.RangeVar):
        tname = node.relname
        alias = node.alias.aliasname if node.alias else tname
        pos = pos_counter[0]
        pos_counter[0] += 1
        if tname in ctes:
            cte_sel = ctes[tname]
            if "__reach_cte__" in cte_sel:
                cte_sel = _reach_cte_as_derived(cte_sel["__reach_cte__"])
            cols = _select_out_names(cte_sel)
            alias_map[alias] = (pos, cols, {})
            froms.append({"item": {"item": {"derived": {"select": cte_sel}}}})
        elif views and tname in views and tname not in table_cols:
            # Expand SQL VIEW definition as a derived table (avoiding cycles by removing `tname`).
            sub_views = {k: v for k, v in views.items() if k != tname}
            view_sel = lower_pg_select(views[tname], table_cols, table_types, ctes, [], views=sub_views)
            cols = _select_out_names(view_sel)
            alias_map[alias] = (pos, cols, {})
            froms.append({"item": {"item": {"derived": {"select": view_sel}}}})
        else:
            cols = table_cols.get(tname, [])
            ctypes = table_types.get(tname, {})
            alias_map[alias] = (pos, cols, ctypes)
            froms.append({"item": {"item": {"table": {"name": tname}}}})
        return [alias]
    if isinstance(node, pg_ast.RangeSubselect):
        sub_outer = [alias_map] + outer_scopes if node.lateral else outer_scopes
        sub_sel = lower_pg_select(node.subquery, table_cols, table_types, ctes, sub_outer, views=views)
        alias = node.alias.aliasname if node.alias else f"_sub_{pos_counter[0]}"
        pos = pos_counter[0]
        pos_counter[0] += 1
        sub_cols = _select_out_names(sub_sel)
        alias_map[alias] = (pos, sub_cols, {})
        tag = "lateral" if node.lateral else "derived"
        froms.append({"item": {"item": {tag: {"select": sub_sel}}}})
        return [alias]
    if isinstance(node, pg_ast.JoinExpr):
        jtype = node.jointype
        if jtype == pglast.enums.JoinType.JOIN_RIGHT:
            flipped = pg_ast.JoinExpr(
                jointype=pglast.enums.JoinType.JOIN_LEFT,
                isNatural=node.isNatural,
                larg=node.rarg,
                rarg=node.larg,
                usingClause=node.usingClause,
                quals=node.quals,
            )
            return _lower_from(
                flipped, table_cols, table_types, ctes, froms, extra_filters, alias_map, outer_scopes, pos_counter, views=views
            )

        left_aliases = _lower_from(
            node.larg, table_cols, table_types, ctes, froms, extra_filters, alias_map, outer_scopes, pos_counter, views=views
        )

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
            right_aliases = _lower_from(
                node.rarg, table_cols, table_types, ctes, froms, extra_filters, alias_map, outer_scopes, pos_counter, views=views
            )
            if node.quals is not None:
                extra_filters.append(_lower_expr(node.quals, alias_map, outer_scopes, table_cols, table_types, ctes))
            if node.usingClause:
                extra_filters.extend(_using_quals(left_aliases, right_aliases))
            return left_aliases + right_aliases
        if jtype == pglast.enums.JoinType.JOIN_LEFT:
            r_froms: list[dict[str, Any]] = []
            r_filters: list[dict[str, Any]] = []
            lat_start_pos = pos_counter[0]
            right_aliases = _lower_from(
                node.rarg, table_cols, table_types, ctes, r_froms, r_filters, alias_map, outer_scopes, pos_counter, views=views
            )
            if r_filters or any("leftJoin" in rf for rf in r_froms):
                raise ValueError("nested complex join on right side of LEFT JOIN not supported")
            r_items = [rf["item"]["item"] for rf in r_froms]
            on_preds: list[dict[str, Any]] = []
            if node.quals is not None:
                on_preds.append(_lower_expr(node.quals, alias_map, outer_scopes, table_cols, table_types, ctes))
            if node.usingClause:
                on_preds.extend(_using_quals(left_aliases, right_aliases))
            if not on_preds:
                on_expr: dict[str, Any] = {"lit": {"value": {"bool": {"value": True}}}}
            else:
                on_expr = on_preds[0]
                for p in on_preds[1:]:
                    on_expr = {"and": {"a": on_expr, "b": p}}
            if len(r_items) == 1 and "lateral" in r_items[0]:
                decorr = _try_decorrelate_lateral_agg(r_items[0]["lateral"]["select"], lat_start_pos, on_expr)
                if decorr is not None:
                    new_sub, new_on = decorr
                    r_items = [{"derived": {"select": new_sub}}]
                    on_expr = new_on
            froms.append({"leftJoin": {"items": r_items, "on": on_expr}})
            return left_aliases + right_aliases
        raise ValueError(f"unsupported join type: {jtype}")
    raise ValueError(f"unsupported FROM node: {type(node).__name__}")


def _resolve_col(fields: tuple[Any, ...], alias_map: ScopeMap, outer_scopes: list[ScopeMap]) -> dict[str, Any]:
    """Resolve column using De Bruijn levels: outermost scope = lvl 0, current scope = len(outer_scopes)."""
    parts = [_sval(f) for f in fields]
    all_scopes = outer_scopes + [alias_map]
    # Search innermost-first, but emit its De Bruijn level `lvl` (0 = outermost).
    if len(parts) == 2:
        alias, col = parts
        for lvl in range(len(all_scopes) - 1, -1, -1):
            scope = all_scopes[lvl]
            if alias in scope:
                pos = scope[alias][0]
                return {"col": {"lvl": lvl, "pos": pos, "column": col}}
        raise ValueError(f"unknown table alias '{alias}' (known: {list(alias_map.keys())})")
    if len(parts) == 1:
        col = parts[0]
        for lvl in range(len(all_scopes) - 1, -1, -1):
            scope = all_scopes[lvl]
            matches = [(pos, al) for al, (pos, cols, _) in scope.items() if col in cols]
            if len(matches) == 1:
                return {"col": {"lvl": lvl, "pos": matches[0][0], "column": col}}
            if len(matches) > 1:
                raise ValueError(f"ambiguous unqualified column '{col}'")
        if len(alias_map) == 1:
            pos = next(iter(alias_map.values()))[0]
            return {"col": {"lvl": len(outer_scopes), "pos": pos, "column": col}}
        raise ValueError(f"unknown unqualified column '{col}'")
    raise ValueError(f"unsupported column ref: {parts}")


def _shift_expr_lvl(e: dict[str, Any], delta: int = 1) -> dict[str, Any]:
    """Increment `lvl` of every `col` node in a wire-JSON expression."""
    if "col" in e:
        c = e["col"]
        return {"col": {"lvl": c["lvl"] + delta, "pos": c["pos"], "column": c["column"]}}
    out: dict[str, Any] = {}
    for k, v in e.items():
        if isinstance(v, dict):
            out[k] = _shift_expr_lvl(v, delta)
        elif isinstance(v, list):
            out[k] = [_shift_expr_lvl(x, delta) if isinstance(x, dict) else x for x in v]
        else:
            out[k] = v
    return out


def _param_ir(num: int, ty_hint: str, raw: str) -> dict[str, Any]:
    """Bind parameter: `(number, type hint, original source text)`. The source text lets the
    serving query be re-emitted with the workload's own parameter syntax (`$1`, `@name`,
    `sqlc.arg(name)`, `sqlc.narg(ids)::uuid[]`, ...), and keeps distinct parameters distinct."""
    return {
        "fn": {
            "name": "__pg_param",
            "args": [
                {"lit": {"value": {"int": {"value": num}}}},
                {"lit": {"value": {"string": {"value": ty_hint}}}},
                {"lit": {"value": {"string": {"value": raw}}}},
            ],
        }
    }


def _named_param_num(name: str) -> int:
    return 1 + (sum(ord(ch) * (i + 1) for i, ch in enumerate(name)) % 99)


def _lower_param(node: pg_ast.ParamRef, ty_hint: str = "int") -> dict[str, Any]:
    return _param_ir(node.number, ty_hint, f"${node.number}")


def _sqlc_param_name(node: Any) -> str | None:
    """Name of a sqlc named parameter (`@name`, `sqlc.arg(name)`, `sqlc.narg('name')`), else None."""
    if isinstance(node, pg_ast.A_Expr) and node.lexpr is None and node.name and _sval(node.name[0]) == "@":
        if isinstance(node.rexpr, pg_ast.ColumnRef) and node.rexpr.fields:
            return _sval(node.rexpr.fields[-1])
        return "p"
    if (
        isinstance(node, pg_ast.FuncCall)
        and len(node.funcname) == 2
        and _sval(node.funcname[0]).lower() == "sqlc"
        and _sval(node.funcname[1]).lower() in ("arg", "narg")
        and node.args
    ):
        a = node.args[0]
        if isinstance(a, pg_ast.A_Const):
            return _sval(a.val)
        if isinstance(a, pg_ast.ColumnRef) and a.fields:
            return _sval(a.fields[-1])
    return None


def _is_param_node(node: Any) -> bool:
    return isinstance(node, pg_ast.ParamRef) or _sqlc_param_name(node) is not None


# Casts that do not change comparison / ordering semantics of the operand.
_BENIGN_CASTS = {
    "text", "varchar", "bpchar", "uuid", "int2", "int4", "int8", "int", "integer", "bigint",
    "smallint", "numeric", "float8", "float4", "bool", "boolean", "citext",
}


def _lower_expr(
    node: Any,
    alias_map: ScopeMap,
    outer_scopes: list[ScopeMap],
    table_cols: dict[str, list[str]],
    table_types: dict[str, dict[str, str]],
    ctes: dict[str, dict[str, Any]],
    param_ty_hint: str = "int",
) -> dict[str, Any]:
    if isinstance(node, pg_ast.ColumnRef):
        return _resolve_col(node.fields, alias_map, outer_scopes)
    if isinstance(node, pg_ast.ParamRef):
        return _lower_param(node, param_ty_hint)
    if isinstance(node, pg_ast.TypeCast):
        # A cast bind parameter keeps its cast in the serving SQL (sqlc infers types from it).
        if _is_param_node(node.arg):
            num = node.arg.number if isinstance(node.arg, pg_ast.ParamRef) else _named_param_num(_sqlc_param_name(node.arg) or "p")
            return _param_ir(num, param_ty_hint, RawStream()(node).strip())
        # Every other cast is kept: it decides result types (`count(*)::integer`) and semantics
        # (`ts::date`). Flink never evaluates `__pg_cast`, so a cast keeps its expression in
        # the PostgreSQL serving query.
        type_sql = RawStream()(node.typeName).strip()
        inner = _lower_expr(node.arg, alias_map, outer_scopes, table_cols, table_types, ctes, param_ty_hint)
        # No-op `::text` on a CASE whose every branch is already a string literal.
        if type_sql.lower() == "text" and isinstance(inner, dict) and "caseWhen" in inner:
            cw = inner["caseWhen"]
            def _is_str_lit(x: Any) -> bool:
                return isinstance(x, dict) and "lit" in x and isinstance(x["lit"].get("value"), dict) and "string" in x["lit"]["value"]
            if _is_str_lit(cw.get("else")) and all(_is_str_lit(a.get("then")) for a in cw.get("arms", [])):
                return inner
        return {"fn": {"name": "__pg_cast", "args": [inner, {"lit": {"value": {"string": {"value": type_sql}}}}]}}
    if isinstance(node, pg_ast.SQLValueFunction):
        op = node.op
        if op in (pglast.enums.SQLValueFunctionOp.SVFOP_CURRENT_TIMESTAMP, pglast.enums.SQLValueFunctionOp.SVFOP_LOCALTIMESTAMP):
            return {"fn": {"name": "current_timestamp", "args": []}}
        if op == pglast.enums.SQLValueFunctionOp.SVFOP_CURRENT_DATE:
            return {"fn": {"name": "current_date", "args": []}}
        raise ValueError(f"unsupported SQLValueFunction: {op}")
    if isinstance(node, pg_ast.A_ArrayExpr):
        elems = [
            _lower_expr(el, alias_map, outer_scopes, table_cols, table_types, ctes)
            for el in (node.elements or ())
        ]
        return {"array": {"items": elems}}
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
    if isinstance(node, pg_ast.SubLink):
        sub_type = node.subLinkType
        new_outer = outer_scopes + [alias_map]
        if sub_type == pglast.enums.SubLinkType.EXISTS_SUBLINK:
            reach_ex = _try_lower_reach_exists(node.subselect, alias_map, outer_scopes, table_cols, table_types, ctes)
            if reach_ex is not None:
                return reach_ex
            sub_ir = lower_pg_select(node.subselect, table_cols, table_types, ctes, new_outer)
            return {"exists": {"select": sub_ir}}
        if sub_type == pglast.enums.SubLinkType.EXPR_SUBLINK:
            sub_ir = lower_pg_select(node.subselect, table_cols, table_types, ctes, new_outer)
            return {"sub": {"select": sub_ir}}
        if sub_type == pglast.enums.SubLinkType.ANY_SUBLINK:
            # Lower `x IN (SELECT y FROM ...)` to `EXISTS (SELECT 1 FROM ... WHERE y = outer.x)`
            # With De Bruijn levels, `lhs_outer` already carries its exact outer `lvl`!
            sub_ir = lower_pg_select(node.subselect, table_cols, table_types, ctes, new_outer)
            if "unionAll" in sub_ir or len(sub_ir.get("items", [])) != 1:
                raise ValueError("IN (SELECT ...) requires a single-column SELECT")
            lhs_outer = _lower_expr(node.testexpr, alias_map, outer_scopes, table_cols, table_types, ctes)
            rhs_inner = sub_ir["items"][0]["expr"]
            sub_ir["filter"] = list(sub_ir.get("filter", [])) + [
                {"cmp": {"op": "eq", "a": lhs_outer, "b": rhs_inner}}
            ]
            sub_ir["items"] = [{"expr": {"lit": {"value": {"int": {"value": 1}}}}, "name": "_one"}]
            return {"exists": {"select": sub_ir}}
        raise ValueError(f"unsupported SubLink type: {sub_type}")
    if isinstance(node, pg_ast.A_Expr):
        kind = node.kind
        op = _sval(node.name[0]) if node.name else ""
        if kind == pglast.enums.A_Expr_Kind.AEXPR_IN:
            ty_hint = _infer_col_ty(node.lexpr, alias_map, outer_scopes)
            lhs = _lower_expr(node.lexpr, alias_map, outer_scopes, table_cols, table_types, ctes)
            rhs_nodes = node.rexpr if isinstance(node.rexpr, (tuple, list)) else (node.rexpr,)
            if not rhs_nodes:
                raise ValueError("empty IN list")
            is_not = op == "<>"
            cmp_op = "ne" if is_not else "eq"
            comb = "and" if is_not else "or"
            acc = {
                "cmp": {
                    "op": cmp_op,
                    "a": lhs,
                    "b": _lower_expr(rhs_nodes[0], alias_map, outer_scopes, table_cols, table_types, ctes, ty_hint),
                }
            }
            for rn in rhs_nodes[1:]:
                acc = {
                    comb: {
                        "a": acc,
                        "b": {
                            "cmp": {
                                "op": cmp_op,
                                "a": lhs,
                                "b": _lower_expr(rn, alias_map, outer_scopes, table_cols, table_types, ctes, ty_hint),
                            }
                        },
                    }
                }
            return acc
        if kind in (pglast.enums.A_Expr_Kind.AEXPR_BETWEEN, pglast.enums.A_Expr_Kind.AEXPR_NOT_BETWEEN):
            ty_hint = _infer_col_ty(node.lexpr, alias_map, outer_scopes)
            lhs = _lower_expr(node.lexpr, alias_map, outer_scopes, table_cols, table_types, ctes)
            lo = _lower_expr(node.rexpr[0], alias_map, outer_scopes, table_cols, table_types, ctes, ty_hint)
            hi = _lower_expr(node.rexpr[1], alias_map, outer_scopes, table_cols, table_types, ctes, ty_hint)
            if kind == pglast.enums.A_Expr_Kind.AEXPR_BETWEEN:
                return {"and": {"a": {"cmp": {"op": "ge", "a": lhs, "b": lo}}, "b": {"cmp": {"op": "le", "a": lhs, "b": hi}}}}
            return {"or": {"a": {"cmp": {"op": "lt", "a": lhs, "b": lo}}, "b": {"cmp": {"op": "gt", "a": lhs, "b": hi}}}}
        if kind in (pglast.enums.A_Expr_Kind.AEXPR_LIKE, pglast.enums.A_Expr_Kind.AEXPR_ILIKE):
            is_ilike = kind == pglast.enums.A_Expr_Kind.AEXPR_ILIKE
            lhs = _lower_expr(node.lexpr, alias_map, outer_scopes, table_cols, table_types, ctes)
            if is_ilike:
                lhs = {"fn": {"name": "lower", "args": [lhs]}}
            if isinstance(node.rexpr, pg_ast.A_Const) and isinstance(node.rexpr.val, pg_ast.String):
                pat = node.rexpr.val.sval.lower() if is_ilike else node.rexpr.val.sval
                neg = op in ("!~~", "!~~*")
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
            # Dynamic LIKE/ILIKE pattern (e.g. `ILIKE '%' || $1 || '%'`): keep in residual PG!
            neg = op in ("!~~", "!~~*")
            rhs = _lower_expr(node.rexpr, alias_map, outer_scopes, table_cols, table_types, ctes, "text")
            fn_name = "__pg_ilike" if is_ilike else "__pg_like"
            pred = {"fn": {"name": fn_name, "args": [lhs, rhs]}}
            return {"not": {"a": pred}} if neg else pred
        # Unary `@param` (sqlc named parameter syntax): lower as typed bind parameter!
        if node.lexpr is None and op == "@":
            pname = _sqlc_param_name(node) or "p"
            return _param_ir(_named_param_num(pname), param_ty_hint, f"@{pname}")
        # String concatenation `||`, JSONB `->>` / `->`, regex `~` / `~*`
        if op == "||":
            return {
                "fn": {
                    "name": "__pg_concat",
                    "args": [
                        _lower_expr(node.lexpr, alias_map, outer_scopes, table_cols, table_types, ctes, "text"),
                        _lower_expr(node.rexpr, alias_map, outer_scopes, table_cols, table_types, ctes, "text"),
                    ],
                }
            }
        if op in ("->>", "->", "~", "~*"):
            fn_map = {"->>": "__pg_jsonb_text", "->": "__pg_jsonb_get", "~": "__pg_regex", "~*": "__pg_iregex"}
            return {
                "fn": {
                    "name": fn_map[op],
                    "args": [
                        _lower_expr(node.lexpr, alias_map, outer_scopes, table_cols, table_types, ctes),
                        _lower_expr(node.rexpr, alias_map, outer_scopes, table_cols, table_types, ctes, "text"),
                    ],
                }
            }
        # NULLIF(a, b) = CASE WHEN a = b THEN NULL ELSE a END
        if kind == pglast.enums.A_Expr_Kind.AEXPR_NULLIF:
            hint = _infer_col_ty(node.lexpr, alias_map, outer_scopes)
            a = _lower_expr(node.lexpr, alias_map, outer_scopes, table_cols, table_types, ctes)
            b = _lower_expr(node.rexpr, alias_map, outer_scopes, table_cols, table_types, ctes, hint)
            return {"caseWhen": {"arms": [{"when": {"cmp": {"op": "eq", "a": a, "b": b}},
                                           "then": {"lit": {"value": "null"}}}], "else": a}}
        # `x op ANY (array)` / `x op ALL (array)`: evaluated by PostgreSQL only (never as plain `op`).
        if kind in (pglast.enums.A_Expr_Kind.AEXPR_OP_ANY, pglast.enums.A_Expr_Kind.AEXPR_OP_ALL):
            quant = "ANY" if kind == pglast.enums.A_Expr_Kind.AEXPR_OP_ANY else "ALL"
            a = _lower_expr(node.lexpr, alias_map, outer_scopes, table_cols, table_types, ctes)
            b = _lower_expr(node.rexpr, alias_map, outer_scopes, table_cols, table_types, ctes)
            return {"fn": {"name": "__pg_quant", "args": [
                a, b, {"lit": {"value": {"string": {"value": f"{op} {quant}"}}}}]}}
        # `a IS [NOT] DISTINCT FROM b` parses as `=` / `<>` with a DISTINCT kind: lower it to
        # the two-valued, null-safe form (never to plain `=` / `<>`).
        if kind in (pglast.enums.A_Expr_Kind.AEXPR_DISTINCT, pglast.enums.A_Expr_Kind.AEXPR_NOT_DISTINCT):
            l_hint = _infer_col_ty(node.rexpr, alias_map, outer_scopes)
            r_hint = _infer_col_ty(node.lexpr, alias_map, outer_scopes)
            a = _lower_expr(node.lexpr, alias_map, outer_scopes, table_cols, table_types, ctes, l_hint)
            b = _lower_expr(node.rexpr, alias_map, outer_scopes, table_cols, table_types, ctes, r_hint)
            # The equality comes first: PostgreSQL types a bind parameter at its first use, and
            # `$n IS NULL` alone gives it no type ("could not determine data type").
            eq_set = {"and": {"a": {"cmp": {"op": "eq", "a": a, "b": b}}, "b": {"isNotNull": {"a": a}}}}
            same = {"or": {
                "a": {"and": {"a": eq_set, "b": {"isNotNull": {"a": b}}}},
                "b": {"and": {"a": {"isNull": {"a": a}}, "b": {"isNull": {"a": b}}}},
            }}
            return same if kind == pglast.enums.A_Expr_Kind.AEXPR_NOT_DISTINCT else {"not": {"a": same}}
        # Every remaining kind (NULLIF, SIMILAR TO, BETWEEN SYMMETRIC, ...) shares an operator
        # name with a plain comparison; lowering it as one would change its meaning.
        if kind != pglast.enums.A_Expr_Kind.AEXPR_OP:
            raise ValueError(f"unsupported expression kind {pglast.enums.A_Expr_Kind(kind).name}")
        # Lexicographic RowExpr tuple comparisons: `(a1, a2) < (b1, b2)` (keyset pagination)!
        if op in CMP_OPS and isinstance(node.lexpr, pg_ast.RowExpr) and isinstance(node.rexpr, pg_ast.RowExpr):
            largs = list(node.lexpr.args or ())
            rargs = list(node.rexpr.args or ())
            if len(largs) == len(rargs) and largs:
                l_low = [_lower_expr(a, alias_map, outer_scopes, table_cols, table_types, ctes, _infer_col_ty(b, alias_map, outer_scopes)) for a, b in zip(largs, rargs)]
                r_low = [_lower_expr(b, alias_map, outer_scopes, table_cols, table_types, ctes, _infer_col_ty(a, alias_map, outer_scopes)) for a, b in zip(largs, rargs)]
                cop = CMP_OPS[op]
                if cop == "eq":
                    acc = {"cmp": {"op": "eq", "a": l_low[0], "b": r_low[0]}}
                    for la, rb in zip(l_low[1:], r_low[1:]):
                        acc = {"and": {"a": acc, "b": {"cmp": {"op": "eq", "a": la, "b": rb}}}}
                    return acc
                if cop == "ne":
                    acc = {"cmp": {"op": "ne", "a": l_low[0], "b": r_low[0]}}
                    for la, rb in zip(l_low[1:], r_low[1:]):
                        acc = {"or": {"a": acc, "b": {"cmp": {"op": "ne", "a": la, "b": rb}}}}
                    return acc
                strict_op = {"lt": "lt", "le": "lt", "gt": "gt", "ge": "gt"}[cop]
                disj: list[dict[str, Any]] = []
                for idx in range(len(l_low)):
                    cmp_i = {"cmp": {"op": cop if idx == len(l_low) - 1 else strict_op, "a": l_low[idx], "b": r_low[idx]}}
                    term = cmp_i
                    for prev in range(idx - 1, -1, -1):
                        term = {"and": {"a": {"cmp": {"op": "eq", "a": l_low[prev], "b": r_low[prev]}}, "b": term}}
                    disj.append(term)
                acc = disj[0]
                for d in disj[1:]:
                    acc = {"or": {"a": acc, "b": d}}
                return acc
        if node.lexpr is None and op == "-":
            if isinstance(node.rexpr, pg_ast.A_Const) and isinstance(node.rexpr.val, pg_ast.Integer):
                return {"lit": {"value": {"int": {"value": -node.rexpr.val.ival}}}}
            return {
                "arith": {
                    "op": "sub",
                    "a": {"lit": {"value": {"int": {"value": 0}}}},
                    "b": _lower_expr(node.rexpr, alias_map, outer_scopes, table_cols, table_types, ctes),
                }
            }
        if op in CMP_OPS:
            l_hint = _infer_col_ty(node.rexpr, alias_map, outer_scopes)
            r_hint = _infer_col_ty(node.lexpr, alias_map, outer_scopes)
            return {
                "cmp": {
                    "op": CMP_OPS[op],
                    "a": _lower_expr(node.lexpr, alias_map, outer_scopes, table_cols, table_types, ctes, l_hint),
                    "b": _lower_expr(node.rexpr, alias_map, outer_scopes, table_cols, table_types, ctes, r_hint),
                }
            }
        if op in ARITH_OPS:
            return {
                "arith": {
                    "op": ARITH_OPS[op],
                    "a": _lower_expr(node.lexpr, alias_map, outer_scopes, table_cols, table_types, ctes),
                    "b": _lower_expr(node.rexpr, alias_map, outer_scopes, table_cols, table_types, ctes),
                }
            }
        raise ValueError(f"unsupported operator '{op}' (kind={kind})")
    if isinstance(node, pg_ast.BoolExpr):
        bop = node.boolop
        args = [_lower_expr(a, alias_map, outer_scopes, table_cols, table_types, ctes) for a in node.args]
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
        inner = _lower_expr(node.arg, alias_map, outer_scopes, table_cols, table_types, ctes)
        if node.nulltesttype == pglast.enums.NullTestType.IS_NULL:
            return {"isNull": {"a": inner}}
        return {"isNotNull": {"a": inner}}
    if isinstance(node, pg_ast.CaseExpr):
        arms = []
        base_arg = _lower_expr(node.arg, alias_map, outer_scopes, table_cols, table_types, ctes) if node.arg is not None else None
        for w in node.args or ():
            cond = _lower_expr(w.expr, alias_map, outer_scopes, table_cols, table_types, ctes)
            if base_arg is not None:
                cond = {"cmp": {"op": "eq", "a": base_arg, "b": cond}}
            arms.append({"when": cond, "then": _lower_expr(w.result, alias_map, outer_scopes, table_cols, table_types, ctes)})
        els = _lower_expr(node.defresult, alias_map, outer_scopes, table_cols, table_types, ctes) if node.defresult is not None else {"lit": {"value": "null"}}
        return {"caseWhen": {"arms": arms, "else": els}}
    if isinstance(node, pg_ast.A_Indirection):
        base = _lower_expr(node.arg, alias_map, outer_scopes, table_cols, table_types, ctes)
        for ind in node.indirection or ():
            if isinstance(ind, pg_ast.A_Indices) and not ind.is_slice and ind.uidx is not None:
                idx = _lower_expr(ind.uidx, alias_map, outer_scopes, table_cols, table_types, ctes)
                base = {"fn": {"name": "__pg_subscript", "args": [base, idx]}}
            else:
                raise ValueError(f"unsupported A_Indirection element: {type(ind).__name__}")
        return base
    if isinstance(node, pg_ast.CoalesceExpr):
        args = [_lower_expr(a, alias_map, outer_scopes, table_cols, table_types, ctes) for a in node.args or ()]
        if not args:
            raise ValueError("empty COALESCE")
        if len(args) == 1:
            return args[0]
        arms = [{"when": {"isNotNull": {"a": a}}, "then": a} for a in args[:-1]]
        return {"caseWhen": {"arms": arms, "else": args[-1]}}
    if isinstance(node, pg_ast.FuncCall):
        if node.over is not None:
            raise ValueError("window functions (OVER ...) are not supported in Flink lowering")
        fname = _sval(node.funcname[-1]).lower()
        if node.agg_distinct:
            if fname == "count" and node.args:
                inner_arg = _lower_expr(node.args[0], alias_map, outer_scopes, table_cols, table_types, ctes)
                if node.agg_filter is not None:
                    cond = _lower_expr(node.agg_filter, alias_map, outer_scopes, table_cols, table_types, ctes)
                    inner_arg = {
                        "caseWhen": {
                            "arms": [{"when": cond, "then": inner_arg}],
                            "else": {"lit": {"value": "null"}},
                        }
                    }
                return {"agg": {"fn": "countDistinct", "arg": inner_arg}}
            if fname in SUPPORTED_SCALAR_FNS and node.args:
                largs = [_lower_expr(a, alias_map, outer_scopes, table_cols, table_types, ctes) for a in node.args]
                if node.agg_filter is not None:
                    cond = _lower_expr(node.agg_filter, alias_map, outer_scopes, table_cols, table_types, ctes)
                    return {"fn": {"name": f"__pg_agg_filter_distinct_{SUPPORTED_SCALAR_FNS[fname]}", "args": largs + [cond]}}
                return {"fn": {"name": f"__pg_agg_distinct_{SUPPORTED_SCALAR_FNS[fname]}", "args": largs}}
            raise ValueError("DISTINCT aggregates other than COUNT(DISTINCT) are not supported in Flink lowering")
        # Lower `AGG(...) FILTER (WHERE cond)` → `AGG(CASE WHEN cond THEN ... ELSE ... END)`!
        if node.agg_filter is not None:
            cond = _lower_expr(node.agg_filter, alias_map, outer_scopes, table_cols, table_types, ctes)
            if fname == "count" and node.agg_star:
                return {
                    "agg": {
                        "fn": "count",
                        "arg": {
                            "caseWhen": {
                                "arms": [{"when": cond, "then": {"lit": {"value": {"int": {"value": 1}}}}}],
                                "else": {"lit": {"value": "null"}},
                            }
                        },
                    }
                }
            if fname in AGG_FNS and node.args:
                inner_arg = _lower_expr(node.args[0], alias_map, outer_scopes, table_cols, table_types, ctes)
                return {
                    "agg": {
                        "fn": AGG_FNS[fname],
                        "arg": {
                            "caseWhen": {
                                "arms": [{"when": cond, "then": inner_arg}],
                                "else": {"lit": {"value": "null"}},
                            }
                        },
                    }
                }
            if fname in SUPPORTED_SCALAR_FNS and node.args:
                largs = [_lower_expr(a, alias_map, outer_scopes, table_cols, table_types, ctes) for a in node.args]
                largs[0] = {
                    "caseWhen": {
                        "arms": [{"when": cond, "then": largs[0]}],
                        "else": {"lit": {"value": "null"}},
                    }
                }
                return {"fn": {"name": SUPPORTED_SCALAR_FNS[fname], "args": largs}}
            raise ValueError(f"unsupported FILTER aggregate '{fname}'")
        # Handle sqlc.arg('name') and sqlc.narg('name') as typed bind parameters!
        if len(node.funcname) == 2 and _sval(node.funcname[0]).lower() == "sqlc" and fname in ("arg", "narg"):
            arg_name = _sqlc_param_name(node) or "p"
            return _param_ir(_named_param_num(arg_name), param_ty_hint, RawStream()(node).strip())
        if fname == "count" and node.agg_star:
            return {"countStar": {}}
        if fname in AGG_FNS:
            arg = _lower_expr(node.args[0], alias_map, outer_scopes, table_cols, table_types, ctes)
            return {"agg": {"fn": AGG_FNS[fname], "arg": arg}}
        if fname == "abs":
            return {"abs": {"a": _lower_expr(node.args[0], alias_map, outer_scopes, table_cols, table_types, ctes)}}
        if fname in SUPPORTED_SCALAR_FNS:
            mapped_name = SUPPORTED_SCALAR_FNS[fname]
            largs = [_lower_expr(a, alias_map, outer_scopes, table_cols, table_types, ctes) for a in (node.args or ())]
            return {"fn": {"name": mapped_name, "args": largs}}
        raise ValueError(f"unsupported function '{fname}'")
    raise ValueError(f"unsupported expression node: {type(node).__name__}")


_PG_SCALAR_AGG_FNS = frozenset({"array_agg", "jsonb_agg", "string_agg", "bool_or", "bool_and"})


def _expr_has_agg(e: dict[str, Any]) -> bool:
    if "countStar" in e or "agg" in e:
        return True
    if "sub" in e or "exists" in e:
        return False
    if "fn" in e:
        fn_name = e["fn"].get("name", "")
        if fn_name in _PG_SCALAR_AGG_FNS or fn_name.startswith("__pg_agg_"):
            return True
    for v in e.values():
        if isinstance(v, dict) and _expr_has_agg(v):
            return True
        if isinstance(v, list):
            for it in v:
                if isinstance(it, dict) and _expr_has_agg(it):
                    return True
    return False


def _select_out_names(sel: dict[str, Any]) -> list[str]:
    if "unionAll" in sel:
        return sel["unionAll"]["names"]
    return [it["name"] for it in sel.get("items", []) if not it["name"].startswith("__ord_")]


def _rewrite_having_expr(
    e: dict[str, Any],
    inner_items: list[dict[str, Any]],
) -> dict[str, Any]:
    """Rewrite a HAVING expression to reference inner_items' output columns at (lvl=0, pos=0)."""
    for it in inner_items:
        if it["expr"] == e:
            return {"col": {"lvl": 0, "pos": 0, "column": it["name"]}}
    if "countStar" in e or "agg" in e:
        col_name = f"__hav_agg_{len(inner_items)}"
        inner_items.append({"expr": e, "name": col_name})
        return {"col": {"lvl": 0, "pos": 0, "column": col_name}}
    out: dict[str, Any] = {}
    for k, v in e.items():
        if isinstance(v, dict):
            out[k] = _rewrite_having_expr(v, inner_items)
        elif isinstance(v, list):
            out[k] = [_rewrite_having_expr(x, inner_items) if isinstance(x, dict) else x for x in v]
        else:
            out[k] = v
    return out


def _try_lower_recursive_reach_cte(
    cte_name: str,
    cte_stmt: pg_ast.SelectStmt,
    table_cols: dict[str, list[str]],
    table_types: dict[str, dict[str, str]],
    ctes: dict[str, dict[str, Any]],
    outer_scopes: list[ScopeMap],
) -> dict[str, Any] | None:
    """Recognize a self-recursive reachability / subtree CTE (1 or many columns):
      SELECT a.c1 [AS o1], ... FROM tbl a WHERE a.key = <seed>
      UNION [ALL]
      SELECT c.c1, ... FROM tbl c JOIN <cte_name> r ON c.near = r.out_key
    Returns a `__reach_cte__` descriptor so `EXISTS` and `FROM <cte_name>` lower to
    `Sql.Item.reach` (late-materializing wide columns after walking only the key!)."""
    if cte_stmt.op != pglast.enums.SetOperation.SETOP_UNION:
        return None
    base = cte_stmt.larg
    step = cte_stmt.rarg
    if not isinstance(base, pg_ast.SelectStmt) or not isinstance(step, pg_ast.SelectStmt):
        return None
    if len(base.fromClause or ()) != 1 or not isinstance(base.fromClause[0], pg_ast.RangeVar):
        return None
    tbl = base.fromClause[0].relname
    if tbl not in table_cols:
        return None
    # Collect base projected columns `(src_col, out_col)`
    proj_cols: list[tuple[str, str]] = []
    for bt in base.targetList or ():
        if not isinstance(bt, pg_ast.ResTarget) or not isinstance(bt.val, pg_ast.ColumnRef):
            return None
        if isinstance(bt.val.fields[-1], pg_ast.A_Star):
            for c in table_cols[tbl]:
                proj_cols.append((c, c))
        else:
            sc = _sval(bt.val.fields[-1])
            proj_cols.append((sc, bt.name or sc))
    if not proj_cols:
        return None
    # Base WHERE must be `key_col = <seed>`
    if not isinstance(base.whereClause, pg_ast.A_Expr) or _sval(base.whereClause.name[0]) != "=":
        return None
    if isinstance(base.whereClause.lexpr, pg_ast.ColumnRef):
        key_col = _sval(base.whereClause.lexpr.fields[-1])
        seed_node = base.whereClause.rexpr
    elif isinstance(base.whereClause.rexpr, pg_ast.ColumnRef):
        key_col = _sval(base.whereClause.rexpr.fields[-1])
        seed_node = base.whereClause.lexpr
    else:
        return None
    out_key_col = next((oc for sc, oc in proj_cols if sc == key_col), None)
    if out_key_col is None:
        return None
    # Step must project the same columns from `tbl` and have no extra WHERE
    if step.whereClause is not None:
        return None
    step_cols: list[str] = []
    for st in step.targetList or ():
        if not isinstance(st, pg_ast.ResTarget) or not isinstance(st.val, pg_ast.ColumnRef):
            return None
        if isinstance(st.val.fields[-1], pg_ast.A_Star):
            step_cols.extend(table_cols[tbl])
        else:
            step_cols.append(_sval(st.val.fields[-1]))
    if step_cols != [sc for sc, _ in proj_cols]:
        return None
    if len(step.fromClause or ()) != 1 or not isinstance(step.fromClause[0], pg_ast.JoinExpr):
        return None
    je = step.fromClause[0]
    if je.jointype != pglast.enums.JoinType.JOIN_INNER:
        return None
    if not isinstance(je.larg, pg_ast.RangeVar) or not isinstance(je.rarg, pg_ast.RangeVar):
        return None
    if je.larg.relname == tbl and je.rarg.relname == cte_name:
        child_al = je.larg.alias.aliasname if je.larg.alias else tbl
        rec_al = je.rarg.alias.aliasname if je.rarg.alias else cte_name
    elif je.rarg.relname == tbl and je.larg.relname == cte_name:
        child_al = je.rarg.alias.aliasname if je.rarg.alias else tbl
        rec_al = je.larg.alias.aliasname if je.larg.alias else cte_name
    else:
        return None
    if not isinstance(je.quals, pg_ast.A_Expr) or _sval(je.quals.name[0]) != "=":
        return None
    if not isinstance(je.quals.lexpr, pg_ast.ColumnRef) or not isinstance(je.quals.rexpr, pg_ast.ColumnRef):
        return None
    lf = [_sval(f) for f in je.quals.lexpr.fields]
    rf = [_sval(f) for f in je.quals.rexpr.fields]
    if (len(lf) == 2 and lf[0] == child_al and rf[-1] == out_key_col and (len(rf) == 1 or rf[0] == rec_al)):
        near_col = lf[1]
    elif (len(rf) == 2 and rf[0] == child_al and lf[-1] == out_key_col and (len(lf) == 1 or lf[0] == rec_al)):
        near_col = rf[1]
    else:
        return None
    seed_ir = _lower_expr(seed_node, {}, outer_scopes, table_cols, table_types, ctes)
    return {
        "__reach_cte__": {
            "table": tbl,
            "near": near_col,
            "far": key_col,
            "key_col": key_col,
            "out_col": out_key_col,
            "proj_cols": proj_cols,
            "seed_expr": seed_ir,
            "dedup": not cte_stmt.all,
        }
    }


def _try_lower_reach_exists(
    sub_stmt: pg_ast.SelectStmt,
    alias_map: ScopeMap,
    outer_scopes: list[ScopeMap],
    table_cols: dict[str, list[str]],
    table_types: dict[str, dict[str, str]],
    ctes: dict[str, dict[str, Any]],
) -> dict[str, Any] | None:
    """Lower `EXISTS (SELECT 1 FROM <reach_cte> WHERE <reach_cte>.out = <target>)` into
    `(EXISTS depth-0) OR (EXISTS reach(...))` so Lean's `ReachDirection` pass can reverse it."""
    if not isinstance(sub_stmt, pg_ast.SelectStmt):
        return None
    if len(sub_stmt.fromClause or ()) != 1 or not isinstance(sub_stmt.fromClause[0], pg_ast.RangeVar):
        return None
    cte_name = sub_stmt.fromClause[0].relname
    entry = ctes.get(cte_name)
    if not entry or "__reach_cte__" not in entry:
        return None
    rc = entry["__reach_cte__"]
    if not isinstance(sub_stmt.whereClause, pg_ast.A_Expr) or _sval(sub_stmt.whereClause.name[0]) != "=":
        return None
    out_col = rc["out_col"]
    if isinstance(sub_stmt.whereClause.lexpr, pg_ast.ColumnRef) and _sval(sub_stmt.whereClause.lexpr.fields[-1]) == out_col:
        target_node = sub_stmt.whereClause.rexpr
    elif isinstance(sub_stmt.whereClause.rexpr, pg_ast.ColumnRef) and _sval(sub_stmt.whereClause.rexpr.fields[-1]) == out_col:
        target_node = sub_stmt.whereClause.lexpr
    else:
        return None
    target_ir = _lower_expr(target_node, alias_map, outer_scopes, table_cols, table_types, ctes)
    sub_lvl = len(outer_scopes) + 1
    tbl, near_col, far_col, key_col, seed_ir = rc["table"], rc["near"], rc["far"], rc["key_col"], rc["seed_expr"]
    depth0 = {
        "exists": {
            "select": {
                "distinct": False,
                "items": [{"expr": {"lit": {"value": {"int": {"value": 1}}}}, "name": "_one"}],
                "from": [{"item": {"item": {"table": {"name": tbl}}}}],
                "filter": [
                    {"cmp": {"op": "eq", "a": {"col": {"lvl": sub_lvl, "pos": 0, "column": key_col}}, "b": seed_ir}},
                    {"cmp": {"op": "eq", "a": {"col": {"lvl": sub_lvl, "pos": 0, "column": key_col}}, "b": target_ir}},
                ],
                "groupBy": None,
                "orderBy": [],
                "offset": 0,
                "limit": None,
            }
        }
    }
    depth_ge1 = {
        "exists": {
            "select": {
                "distinct": False,
                "items": [{"expr": {"lit": {"value": {"int": {"value": 1}}}}, "name": "_one"}],
                "from": [{
                    "item": {
                        "item": {
                            "reach": {
                                "edgeTable": tbl,
                                "near": [near_col],
                                "far": [far_col],
                                "targetTable": tbl,
                                "targetKey": [far_col],
                                "startKey": [seed_ir],
                            }
                        }
                    }
                }],
                "filter": [
                    {"cmp": {"op": "eq", "a": {"col": {"lvl": sub_lvl, "pos": 0, "column": f"t.{far_col}"}}, "b": target_ir}},
                ],
                "groupBy": None,
                "orderBy": [],
                "offset": 0,
                "limit": None,
            }
        }
    }
    return {"or": {"a": depth0, "b": depth_ge1}}


def _reach_cte_as_derived(rc: dict[str, Any]) -> dict[str, Any]:
    """Expand a `__reach_cte__` descriptor as a derived table for general `FROM <cte>` uses."""
    tbl, near_col, far_col, key_col, out_col, seed_ir = (
        rc["table"], rc["near"], rc["far"], rc["key_col"], rc["out_col"], rc["seed_expr"]
    )
    depth0 = {
        "distinct": False,
        "items": [{"expr": {"col": {"lvl": 0, "pos": 0, "column": key_col}}, "name": out_col}],
        "from": [{"item": {"item": {"table": {"name": tbl}}}}],
        "filter": [{"cmp": {"op": "eq", "a": {"col": {"lvl": 0, "pos": 0, "column": key_col}}, "b": seed_ir}}],
        "groupBy": None,
        "orderBy": [],
        "offset": 0,
        "limit": None,
    }
    depth_ge1 = {
        "distinct": False,
        "items": [{"expr": {"col": {"lvl": 0, "pos": 0, "column": f"t.{far_col}"}}, "name": out_col}],
        "from": [{
            "item": {
                "item": {
                    "reach": {
                        "edgeTable": tbl,
                        "near": [near_col],
                        "far": [far_col],
                        "targetTable": tbl,
                        "targetKey": [far_col],
                        "startKey": [seed_ir],
                    }
                }
            }
        }],
        "filter": [],
        "groupBy": None,
        "orderBy": [],
        "offset": 0,
        "limit": None,
    }
    union_sel = {"unionAll": {"names": [out_col], "a": depth0, "b": depth_ge1}}
    id_sel = (
        {
            "distinct": True,
            "items": [{"expr": {"col": {"lvl": 0, "pos": 0, "column": out_col}}, "name": out_col}],
            "from": [{"item": {"item": {"derived": {"select": union_sel}}}}],
            "filter": [],
            "groupBy": None,
            "orderBy": [],
            "offset": 0,
            "limit": None,
        }
        if rc.get("dedup")
        else union_sel
    )
    proj_cols = rc.get("proj_cols") or [(key_col, out_col)]
    if len(proj_cols) == 1 and proj_cols[0] == (key_col, out_col):
        return id_sel
    # Late-materialize wide subtree columns: walk ONLY the key, then join `tbl` once on `key_col`.
    return {
        "distinct": False,
        "items": [
            {"expr": {"col": {"lvl": 0, "pos": 1, "column": sc}}, "name": oc}
            for sc, oc in proj_cols
        ],
        "from": [
            {"item": {"item": {"derived": {"select": id_sel}}}},
            {"item": {"item": {"table": {"name": tbl}}}},
        ],
        "filter": [
            {
                "cmp": {
                    "op": "eq",
                    "a": {"col": {"lvl": 0, "pos": 1, "column": key_col}},
                    "b": {"col": {"lvl": 0, "pos": 0, "column": out_col}},
                }
            }
        ],
        "groupBy": None,
        "orderBy": [],
        "offset": 0,
        "limit": None,
    }


def lower_pg_select(
    stmt: pg_ast.SelectStmt,
    table_cols: dict[str, list[str]],
    table_types: dict[str, dict[str, str]] | None = None,
    parent_ctes: dict[str, dict[str, Any]] | None = None,
    outer_scopes: list[ScopeMap] | None = None,
    views: dict[str, Any] | None = None,
    allow_distinct_on: bool = False,
) -> dict[str, Any]:
    t_types = table_types or {}
    o_scopes = outer_scopes or []

    # Row locks (FOR UPDATE / NO KEY UPDATE / SHARE / KEY SHARE) belong to the source rows and need
    # their current values: a locking read can never be served from a materialized copy.
    if stmt.lockingClause:
        raise ValueError("locking clause (FOR UPDATE / FOR SHARE) must read the source tables")

    # Capture DISTINCT ON (...) keys when plain PG rendering is enabled so bounded single-table
    # DISTINCT ON can lower to Flink topN(limit=1), while unmaterialized DISTINCT ON renders verbatim.
    distinct_on_nodes = (
        [k for k in stmt.distinctClause if k is not None]
        if stmt.distinctClause and any(k is not None for k in stmt.distinctClause)
        else []
    )
    if distinct_on_nodes and not allow_distinct_on:
        raise ValueError("DISTINCT ON must read the source tables")

    # Handle UNION ALL (both branches compiled into the shared Flink DAG!)
    if stmt.op != pglast.enums.SetOperation.SETOP_NONE:
        if stmt.op == pglast.enums.SetOperation.SETOP_UNION and stmt.all:
            if stmt.sortClause or stmt.limitCount or stmt.limitOffset:
                raise ValueError("UNION ALL with outer ORDER BY / LIMIT not supported")
            ctes_u = dict(parent_ctes or {})
            if stmt.withClause is not None:
                if stmt.withClause.recursive:
                    raise ValueError("RECURSIVE CTEs are not supported in Flink lowering")
                for cte in stmt.withClause.ctes or ():
                    ctes_u[cte.ctename] = lower_pg_select(cte.ctequery, table_cols, t_types, ctes_u, o_scopes, views=views)
            a_ir = lower_pg_select(stmt.larg, table_cols, t_types, ctes_u, o_scopes, views=views)
            b_ir = lower_pg_select(stmt.rarg, table_cols, t_types, ctes_u, o_scopes, views=views)
            return {"unionAll": {"names": _select_out_names(a_ir), "a": a_ir, "b": b_ir}}
        raise ValueError("set operations other than UNION ALL are not supported in Flink lowering")

    ctes = dict(parent_ctes or {})
    if stmt.withClause is not None:
        if stmt.withClause.recursive:
            for cte in stmt.withClause.ctes or ():
                if not isinstance(cte.ctequery, pg_ast.SelectStmt):
                    raise ValueError("non-SELECT CTE not supported")
                reach_desc = _try_lower_recursive_reach_cte(cte.ctename, cte.ctequery, table_cols, t_types, ctes, o_scopes)
                if reach_desc is not None:
                    ctes[cte.ctename] = reach_desc
                else:
                    raise ValueError("RECURSIVE CTEs are not supported in Flink lowering")
        else:
            for cte in stmt.withClause.ctes or ():
                if not isinstance(cte.ctequery, pg_ast.SelectStmt):
                    raise ValueError("non-SELECT CTE not supported")
                ctes[cte.ctename] = lower_pg_select(cte.ctequery, table_cols, t_types, ctes, o_scopes, views=views)

    froms: list[dict[str, Any]] = []
    filters: list[dict[str, Any]] = []
    alias_map: ScopeMap = {}
    pos_counter = [0]

    for f in stmt.fromClause or ():
        _lower_from(f, table_cols, t_types, ctes, froms, filters, alias_map, o_scopes, pos_counter, views=views)

    if stmt.whereClause is not None:
        filters.append(_lower_expr(stmt.whereClause, alias_map, o_scopes, table_cols, t_types, ctes))

    items: list[dict[str, Any]] = []
    for idx, rt in enumerate(stmt.targetList or ()):
        assert isinstance(rt, pg_ast.ResTarget)
        # Expand `sqlc.embed(alias)` → `alias.*`
        if (
            isinstance(rt.val, pg_ast.FuncCall)
            and len(rt.val.funcname) == 2
            and _sval(rt.val.funcname[0]).lower() == "sqlc"
            and _sval(rt.val.funcname[1]).lower() == "embed"
            and rt.val.args
            and isinstance(rt.val.args[0], pg_ast.ColumnRef)
        ):
            al = _sval(rt.val.args[0].fields[-1])
            if al not in alias_map:
                raise ValueError(f"unknown alias '{al}' in sqlc.embed({al})")
            pos, cols, _ = alias_map[al]
            for c in cols:
                items.append({"expr": {"col": {"lvl": 0, "pos": pos, "column": c}}, "name": c})
            continue
        if isinstance(rt.val, pg_ast.ColumnRef) and isinstance(rt.val.fields[-1], pg_ast.A_Star):
            if len(rt.val.fields) == 1:
                for _al, (pos, cols, _) in alias_map.items():
                    for c in cols:
                        items.append({"expr": {"col": {"lvl": 0, "pos": pos, "column": c}}, "name": c})
            else:
                al = _sval(rt.val.fields[0])
                if al not in alias_map:
                    raise ValueError(f"unknown alias '{al}' in {al}.*")
                pos, cols, _ = alias_map[al]
                for c in cols:
                    items.append({"expr": {"col": {"lvl": 0, "pos": pos, "column": c}}, "name": c})
            continue
        expr = _lower_expr(rt.val, alias_map, o_scopes, table_cols, t_types, ctes)
        if rt.name:
            name = rt.name
        elif isinstance(rt.val, pg_ast.ColumnRef):
            name = _sval(rt.val.fields[-1])
        else:
            name = f"_col_{idx}"
        items.append({"expr": expr, "name": name})

    has_agg = any(_expr_has_agg(it["expr"]) for it in items)
    if stmt.groupClause:
        group_by: Any = [_lower_expr(g, alias_map, o_scopes, table_cols, t_types, ctes) for g in stmt.groupClause]
    elif has_agg or stmt.havingClause is not None:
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
            e = _lower_expr(sb.node, alias_map, o_scopes, table_cols, t_types, ctes)
            for i, it in enumerate(items):
                if it["expr"] == e:
                    ordinal = i
                    break
            if ordinal is None and group_by is None:
                ordinal = len(items)
                items.append({"expr": e, "name": f"__ord_{ordinal}"})
        if ordinal is None:
            raise ValueError(f"could not resolve ORDER BY item to output ordinal: {sb.node}")
        direction = "desc" if sb.sortby_dir == pglast.enums.SortByDir.SORTBY_DESC else "asc"
        if sb.sortby_nulls == pglast.enums.SortByNulls.SORTBY_NULLS_FIRST:
            nulls = "first"
        elif sb.sortby_nulls == pglast.enums.SortByNulls.SORTBY_NULLS_LAST:
            nulls = "last"
        else:
            nulls = "providerDefined"  # PostgreSQL default: ASC NULLS LAST, DESC NULLS FIRST
        order_by.append({"ordinal": ordinal, "dir": direction, "nulls": nulls})

    # LIMIT / OFFSET must be integer constants: a parameter (`FETCH FIRST $n ROWS ONLY`) cannot
    # be represented, and dropping it would change the result. `LIMIT ALL` / `LIMIT NULL` = none.
    def _const_int(node: Any, what: str) -> int | None:
        if node is None:
            return None
        if isinstance(node, pg_ast.A_Const):
            if node.isnull:
                return None
            if isinstance(node.val, pg_ast.Integer):
                return node.val.ival
        raise ValueError(f"non-constant {what} is not supported")
    limit = _const_int(stmt.limitCount, "LIMIT")
    offset = _const_int(stmt.limitOffset, "OFFSET") or 0

    if distinct_on_nodes:
        d_exprs = [_lower_expr(k, alias_map, o_scopes, table_cols, t_types, ctes) for k in distinct_on_nodes]
        filters.append({"fn": {"name": "__pg_distinct_on", "args": d_exprs}})

    # Lower HAVING by wrapping the inner GROUP BY in a derived table so Flink materializes the GROUP BY!
    if stmt.havingClause is not None:
        raw_having = _lower_expr(stmt.havingClause, alias_map, o_scopes, table_cols, t_types, ctes)
        inner_items = list(items)
        rewritten_having = _rewrite_having_expr(raw_having, inner_items)
        inner_sel = {
            "distinct": False,
            "items": inner_items,
            "from": froms,
            "filter": filters,
            "groupBy": group_by,
            "orderBy": [],
            "offset": 0,
            "limit": None,
        }
        cur_lvl = len(o_scopes)
        if cur_lvl > 0:
            # Inside a correlated subquery / LATERAL: bump inner_sel's own level from cur_lvl -> cur_lvl + 1
            # and wrap with LATERAL so outer references (< cur_lvl) stay valid in PostgreSQL.
            def _bump_lvl(obj: Any) -> Any:
                if isinstance(obj, dict):
                    if "col" in obj and isinstance(obj["col"], dict):
                        c = dict(obj["col"])
                        if c.get("lvl") == cur_lvl:
                            c["lvl"] = cur_lvl + 1
                        return {"col": c}
                    if "derived" in obj:
                        return obj
                    return {k: _bump_lvl(v) for k, v in obj.items()}
                if isinstance(obj, list):
                    return [_bump_lvl(x) for x in obj]
                return obj
            inner_sel = _bump_lvl(inner_sel)
            def _set_zero_lvl(obj: Any) -> Any:
                if isinstance(obj, dict):
                    if "col" in obj and isinstance(obj["col"], dict):
                        c = dict(obj["col"])
                        if c.get("lvl") == 0:
                            c["lvl"] = cur_lvl
                        return {"col": c}
                    return {k: _set_zero_lvl(v) for k, v in obj.items()}
                if isinstance(obj, list):
                    return [_set_zero_lvl(x) for x in obj]
                return obj
            rewritten_having = _set_zero_lvl(rewritten_having)
            outer_items = [
                {"expr": {"col": {"lvl": cur_lvl, "pos": 0, "column": it["name"]}}, "name": it["name"]}
                for it in items
            ]
            wrap_from = [{"item": {"item": {"lateral": {"select": inner_sel}}}}]
        else:
            outer_items = [
                {"expr": {"col": {"lvl": 0, "pos": 0, "column": it["name"]}}, "name": it["name"]}
                for it in items
            ]
            wrap_from = [{"item": {"item": {"derived": {"select": inner_sel}}}}]
        return {
            "distinct": bool(stmt.distinctClause) and not distinct_on_nodes,
            "items": outer_items,
            "from": wrap_from,
            "filter": [rewritten_having],
            "groupBy": None,
            "orderBy": order_by,
            "offset": offset,
            "limit": limit,
        }

    # Rewrite correlated scalar `(SELECT COUNT(*) FROM child WHERE child.fk = outer.col)` items
    # into `LEFT JOIN (SELECT fk, COUNT(*) AS __cnt FROM child GROUP BY fk) ON fk = outer.col`
    # + `COALESCE(__cnt, 0)` to eliminate N+1 correlated subqueries!
    if stmt.groupClause is None and stmt.havingClause is None:
        new_items: list[dict[str, Any]] = []
        for idx, it in enumerate(items):
            e = it["expr"]
            rewritten_item = None
            if "sub" in e:
                sub = e["sub"]["select"]
                if (
                    "unionAll" not in sub
                    and len(sub.get("items", [])) == 1
                    and "countStar" in sub["items"][0]["expr"]
                    and len(sub.get("from", [])) == 1
                    and "item" in sub["from"][0]
                    and "table" in sub["from"][0]["item"]["item"]
                    and sub.get("groupBy") is not None
                    and len(sub.get("groupBy", [])) == 0
                    and len(sub.get("filter", [])) == 1
                ):
                    flt = sub["filter"][0]
                    if "cmp" in flt and flt["cmp"]["op"] == "eq":
                        a, b = flt["cmp"]["a"], flt["cmp"]["b"]
                        child_lvl = len(o_scopes) + 1
                        cur_lvl = len(o_scopes)
                        inner_col, outer_col = None, None
                        if "col" in a and "col" in b:
                            if a["col"]["lvl"] == child_lvl and a["col"]["pos"] == 0 and b["col"]["lvl"] == cur_lvl:
                                inner_col, outer_col = a["col"]["column"], b
                            elif b["col"]["lvl"] == child_lvl and b["col"]["pos"] == 0 and a["col"]["lvl"] == cur_lvl:
                                inner_col, outer_col = b["col"]["column"], a
                        if inner_col is not None and outer_col is not None:
                            child_tbl = sub["from"][0]["item"]["item"]["table"]["name"]
                            new_pos = pos_counter[0]
                            pos_counter[0] += 1
                            derived_agg = {
                                "distinct": False,
                                "items": [
                                    {"expr": {"col": {"lvl": 0, "pos": 0, "column": inner_col}}, "name": "__fk"},
                                    {"expr": {"countStar": {}}, "name": "__cnt"},
                                ],
                                "from": [{"item": {"item": {"table": {"name": child_tbl}}}}],
                                "filter": [],
                                "groupBy": [{"col": {"lvl": 0, "pos": 0, "column": inner_col}}],
                                "orderBy": [],
                                "offset": 0,
                                "limit": None,
                            }
                            on_expr = {
                                "cmp": {
                                    "op": "eq",
                                    "a": {"col": {"lvl": cur_lvl, "pos": new_pos, "column": "__fk"}},
                                    "b": outer_col,
                                }
                            }
                            froms.append({"leftJoin": {"items": [{"derived": {"select": derived_agg}}], "on": on_expr}})
                            cnt_ref = {"col": {"lvl": cur_lvl, "pos": new_pos, "column": "__cnt"}}
                            rewritten_item = {
                                "expr": {
                                    "caseWhen": {
                                        "arms": [{"when": {"isNotNull": {"a": cnt_ref}}, "then": cnt_ref}],
                                        "else": {"lit": {"value": {"int": {"value": 0}}}},
                                    }
                                },
                                "name": it["name"],
                            }
            new_items.append(rewritten_item if rewritten_item is not None else it)
        items = new_items

    return {
        "distinct": bool(stmt.distinctClause) and not distinct_on_nodes,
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
    cols, types = _table_schemas(mapping)
    return lower_pg_select(parsed[0].stmt, cols, types)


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
        input=sexp.dumps(payload),
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"flink-workload failed (rc={proc.returncode}):\n{proc.stderr}")
    return sexp.loads(proc.stdout)


def _ir_impact_score(ir: dict[str, Any], freq: int) -> float:
    """Estimate query impact for cost-based sink budget selection (`--max-sinks`)."""
    if "unionAll" in ir:
        return _ir_impact_score(ir["unionAll"]["a"], freq) + _ir_impact_score(ir["unionAll"]["b"], freq)
    num_froms = len(ir.get("from", []))
    has_gb = 1 if ir.get("groupBy") is not None else 0
    return float(freq) * (1.0 + 2.5 * max(0, num_froms - 1) + 4.0 * has_gb)


def _expr_has_subquery(e: dict[str, Any]) -> bool:
    if "exists" in e or "sub" in e:
        return True
    for v in e.values():
        if isinstance(v, dict) and _expr_has_subquery(v):
            return True
        if isinstance(v, list):
            for it in v:
                if isinstance(it, dict) and _expr_has_subquery(it):
                    return True
    return False


def _filter_has_pk_eq(e: dict[str, Any], pk_cols: set[str]) -> bool:
    if "and" in e:
        return _filter_has_pk_eq(e["and"]["a"], pk_cols) or _filter_has_pk_eq(e["and"]["b"], pk_cols)
    if "cmp" in e and e["cmp"]["op"] == "eq":
        a, b = e["cmp"]["a"], e["cmp"]["b"]
        if "col" in a and a["col"]["lvl"] == 0 and a["col"]["pos"] == 0 and a["col"]["column"] in pk_cols:
            return True
        if "col" in b and b["col"]["lvl"] == 0 and b["col"]["pos"] == 0 and b["col"]["column"] in pk_cols:
            return True
    return False


def _is_trivial_pk_lookup(ir: dict[str, Any], table_pks: dict[str, list[str]]) -> bool:
    """Return True if query is a single-table non-aggregated PK lookup (`WHERE pk = $1`)
    that PostgreSQL already serves in ~0.02 ms via its native PRIMARY KEY index."""
    if "unionAll" in ir or ir.get("groupBy") is not None:
        return False
    froms = ir.get("from", [])
    if len(froms) != 1 or "item" not in froms[0]:
        return False
    inner_item = froms[0]["item"].get("item", {})
    if "table" not in inner_item:
        return False
    tname = inner_item["table"]["name"]
    pk = table_pks.get(tname, [])
    if not pk:
        return False
    if any(_expr_has_subquery(it["expr"]) for it in ir.get("items", [])):
        return False
    filters = ir.get("filter", [])
    if any(_expr_has_subquery(f) for f in filters):
        return False
    pk_set = set(pk)
    return any(_filter_has_pk_eq(f, pk_set) for f in filters)


def _is_const_limit(node: Any) -> bool:
    return node is None or (isinstance(node, pg_ast.A_Const) and (node.isnull or isinstance(node.val, pg_ast.Integer)))


def _param_limit_suffix(stmt: pg_ast.SelectStmt) -> str | None:
    """`LIMIT x OFFSET y` text for a top-level SELECT whose LIMIT / OFFSET is not a constant."""
    if stmt.op != pglast.enums.SetOperation.SETOP_NONE:
        return None
    if _is_const_limit(stmt.limitCount) and _is_const_limit(stmt.limitOffset):
        return None
    if stmt.limitOption == pglast.enums.LimitOption.LIMIT_OPTION_WITH_TIES:
        return None
    def text(node: Any) -> str:
        # sqlc's `@name` is not PostgreSQL syntax: the deparser prints it as the prefix
        # operator `@ name` (absolute value of a column). Keep the workload's own spelling.
        if isinstance(node, pg_ast.TypeCast):
            return f"{text(node.arg)}::{RawStream()(node.typeName)}"
        if isinstance(node, pg_ast.A_Expr) and node.lexpr is None and node.name and _sval(node.name[0]) == "@":
            return f"@{_sqlc_param_name(node)}"
        return RawStream()(node)

    parts = []
    if stmt.limitCount is not None:
        parts.append(f"LIMIT {text(stmt.limitCount)}")
    if stmt.limitOffset is not None:
        parts.append(f"OFFSET {text(stmt.limitOffset)}")
    return " ".join(parts)


def _without_limit(stmt: pg_ast.SelectStmt) -> pg_ast.SelectStmt:
    d = stmt(skip_none=True)
    d.pop("limitCount", None)
    d.pop("limitOffset", None)
    d.pop("limitOption", None)
    return pg_ast.SelectStmt(d)


def optimize_pg_workload_resilient(
    mapping: dict[str, Any],
    sql_queries: list[str],
    config: dict[str, Any] | None = None,
    max_shapes: int | None = None,
    min_frequency: int = 1,
    skip_trivial_pk_lookups: bool = True,
    exclude: set[int] | None = None,
    views: dict[str, Any] | None = None,
    statistics: dict[str, Any] | None = None,
    query_names: list[str] | None = None,
) -> dict[str, Any]:
    """
    Scalable, production-grade workload compiler for hundreds of real PostgreSQL queries:
    - Deduplicates identical SQL IRs before invoking `flink-workload`
    - Skips trivial single-table PK point lookups (`WHERE pk = $1`) so PostgreSQL
      serves them directly via its native PK index with zero Flink state overhead
    - Optional cost-based budget (`max_shapes`, `min_frequency`) to materialize only
      the highest-impact query shapes on huge workloads
    - Gracefully passes through any unsupported query instead of aborting.
    """
    t0 = time.perf_counter()
    table_cols, table_types = _table_schemas(mapping)
    table_pks = {
        t["name"]: (t.get("stream") or {}).get("primaryKey", [])
        for t in mapping.get("tables", [])
    }
    unique_irs: list[dict[str, Any]] = []
    unique_names: list[str] = []
    unique_freqs: list[int] = []
    ir_key_to_idx: dict[str, int] = {}
    query_map: list[tuple[str, Any]] = []
    limit_suffix: dict[int, str] = {}
    passthrough_reasons: list[dict[str, Any]] = []
    skipped_pk_lookups = 0

    for q_idx, raw_sql in enumerate(sql_queries):
        if exclude and q_idx in exclude:
            query_map.append(("passthrough", raw_sql))
            continue
        try:
            parsed = pglast.parse_sql(raw_sql)
            if len(parsed) != 1 or not isinstance(parsed[0].stmt, pg_ast.SelectStmt):
                raise ValueError("not a single SELECT statement")
            stmt = parsed[0].stmt
            # A parameterized top-level LIMIT / OFFSET (keyset / page-size feeds) is applied by
            # PostgreSQL on top of the rewritten query, whose top level keeps the ORDER BY.
            suffix = _param_limit_suffix(stmt)
            if suffix:
                stmt = _without_limit(stmt)
            ir = lower_pg_select(
                stmt, table_cols, table_types, views=views,
                allow_distinct_on=((config or {}).get("residualDialect") == "plain"),
            )
            if suffix:
                limit_suffix[q_idx] = suffix
            if skip_trivial_pk_lookups and _is_trivial_pk_lookup(ir, table_pks):
                query_map.append(("passthrough", raw_sql))
                skipped_pk_lookups += 1
                continue
            key = json.dumps(ir, sort_keys=True)
            if key not in ir_key_to_idx:
                ir_key_to_idx[key] = len(unique_irs)
                unique_irs.append(ir)
                unique_names.append(query_names[q_idx] if query_names and q_idx < len(query_names) else "")
                unique_freqs.append(0)
            uid = ir_key_to_idx[key]
            unique_freqs[uid] += 1
            query_map.append(("compiled", uid))
        except Exception as exc:
            query_map.append(("passthrough", raw_sql))
            passthrough_reasons.append({"queryIndex": q_idx, "reason": str(exc)})

    # Cost-based shape selection when max_shapes or min_frequency is set
    selected_uids: set[int] = set(range(len(unique_irs)))
    if min_frequency > 1:
        selected_uids = {u for u in selected_uids if unique_freqs[u] >= min_frequency}
    if max_shapes is not None and len(selected_uids) > max_shapes:
        ranked = sorted(selected_uids, key=lambda u: _ir_impact_score(unique_irs[u], unique_freqs[u]), reverse=True)
        selected_uids = set(ranked[:max_shapes])

    active_uids = sorted(selected_uids)
    uid_to_active = {u: i for i, u in enumerate(active_uids)}
    active_irs = [unique_irs[u] for u in active_uids]
    active_names = [unique_names[u] for u in active_uids]

    if not active_irs:
        return {
            "dagNodes": 0,
            "dagSinks": 0,
            "sinkSummaries": [],
            "flinkConfigStatements": [],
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
                "passthroughQueries": len(sql_queries),
                "compileMs": round((time.perf_counter() - t0) * 1000, 2),
            },
            "passthroughReasons": passthrough_reasons,
        }

    payload: dict[str, Any] = {
        "mapping": mapping,
        "queries": active_irs,
        "config": config or {},
    }
    if any(active_names):
        payload["queryNames"] = active_names
    if statistics:
        payload["statistics"] = statistics
    proc = subprocess.run(
        [str(FLINK_WORKLOAD_BIN)],
        input=sexp.dumps(payload),
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"flink-workload failed (rc={proc.returncode}):\n{proc.stderr}")
    res = sexp.loads(proc.stdout)

    unique_residuals: list[str] = res["residualQueries"]
    unique_opt_active: set[int] = set(res.get("optimizedQueryIndices") or [])
    mapped_residuals: list[str] = []
    mapped_optimized: list[int] = []
    compiled_count = 0
    for q_idx, (kind, val) in enumerate(query_map):
        if kind == "compiled" and val in uid_to_active:
            aidx = uid_to_active[val]
            r = unique_residuals[aidx]
            if q_idx in limit_suffix and not r.lstrip().startswith("--"):
                r = r.rstrip().rstrip(";") + "\n" + limit_suffix[q_idx]
            mapped_residuals.append(r)
            if aidx in unique_opt_active:
                mapped_optimized.append(q_idx)
            compiled_count += 1
        elif kind == "compiled":
            mapped_residuals.append(sql_queries[q_idx])
        else:
            mapped_residuals.append(val)

    res["residualQueries"] = mapped_residuals
    res["optimizedQueryIndices"] = mapped_optimized
    res["stats"] = {
        "totalQueries": len(sql_queries),
        "compiledQueries": compiled_count,
        "uniqueCompiledShapes": len(active_irs),
        "skippedPkLookups": skipped_pk_lookups,
        "passthroughQueries": len(sql_queries) - compiled_count,
        "compileMs": round((time.perf_counter() - t0) * 1000, 2),
    }
    res["passthroughReasons"] = passthrough_reasons
    return res


def optimize_pg_sql(
    mapping: dict[str, Any],
    sql_queries: list[str],
    statistics: dict[str, Any] | None = None,
    views: dict[str, Any] | None = None,
    query_names: list[str] | None = None,
) -> dict[str, Any]:
    """Standalone SeQLean-style certified SQL-to-SQL optimizer (no Flink sinks).
    Runs `Sql.optimizeWith m (stats.planChoice m)` and renders plain PostgreSQL SQL."""
    return optimize_pg_workload_resilient(
        mapping,
        sql_queries,
        config={"sqlOnly": True, "residualDialect": "plain", "optimizeSql": True},
        skip_trivial_pk_lookups=False,
        views=views,
        statistics=statistics,
        query_names=query_names,
    )
