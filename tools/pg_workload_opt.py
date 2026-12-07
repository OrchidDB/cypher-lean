#!/usr/bin/env python3
"""Thin wrapper delegating PostgreSQL SQL parsing, lowering, and optimization
directly to Lean (`cypher-lean --pg-opt` and `flink-workload`).

All SQL parsing (`CypherLean/Sql/PgParser.lean`) and lowering
(`CypherLean/Sql/PgLower.lean`) run in pure Lean 4 — there is no Python SQL
parser or lowerer.
"""

from __future__ import annotations

import subprocess
from pathlib import Path
from typing import Any

import sexp

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CYPHER_LEAN_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "cypher-lean"
DEFAULT_FLINK_WORKLOAD_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "flink-workload"


def optimize_pg_sql(
    sql_queries: list[str],
    mapping: dict[str, Any],
    binary: str | Path = DEFAULT_CYPHER_LEAN_BIN,
) -> list[dict[str, Any]]:
    """Parse, lower, and optimize raw PostgreSQL SQL queries in pure Lean."""
    payload = {"mapping": mapping, "queries": sql_queries}
    proc = subprocess.run(
        [str(binary), "--pg-opt"],
        input=sexp.dumps(payload),
        text=True,
        capture_output=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"cypher-lean --pg-opt failed: {proc.stderr.strip()}")
    return sexp.loads(proc.stdout)["results"]


def optimize_pg_workload(
    sql_queries: list[str],
    mapping: dict[str, Any],
    config: dict[str, Any] | None = None,
    statistics: dict[str, Any] | None = None,
    query_names: list[str] | None = None,
    binary: str | Path = DEFAULT_FLINK_WORKLOAD_BIN,
) -> dict[str, Any]:
    """Compile raw PostgreSQL SQL queries into a Flink CDC DAG via Lean."""
    payload: dict[str, Any] = {
        "mapping": mapping,
        "sqlQueries": sql_queries,
        "config": config or {},
    }
    if statistics is not None:
        payload["statistics"] = statistics
    if query_names is not None:
        payload["queryNames"] = query_names
    proc = subprocess.run(
        [str(binary)],
        input=sexp.dumps(payload),
        text=True,
        capture_output=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"flink-workload failed: {proc.stderr.strip()}")
    return sexp.loads(proc.stdout)


def optimize_pg_workload_resilient(
    sql_queries: list[str],
    mapping: dict[str, Any],
    config: dict[str, Any] | None = None,
    statistics: dict[str, Any] | None = None,
    query_names: list[str] | None = None,
    binary: str | Path = DEFAULT_FLINK_WORKLOAD_BIN,
) -> dict[str, Any]:
    """Compile supported PostgreSQL SQL queries in Lean, skipping unsupported ones."""
    # Filter via Lean's pure PG parser/lowerer (`cypher-lean --pg-opt`) first so
    # unsupported PG-extended queries don't abort the whole Flink workload.
    checked = optimize_pg_sql(sql_queries, mapping)
    supported_sqls: list[str] = []
    supported_names: list[str] = []
    skipped: list[dict[str, Any]] = []
    for idx, res in enumerate(checked):
        name = query_names[idx] if query_names and idx < len(query_names) else f"q{idx}"
        if res.get("ok"):
            supported_sqls.append(sql_queries[idx])
            supported_names.append(name)
        else:
            skipped.append({"index": idx, "name": name, "error": res.get("error", "")})
    if not supported_sqls:
        return {"dagNodes": 0, "dagSinks": 0, "skipped": skipped}
    out = optimize_pg_workload(
        supported_sqls,
        mapping,
        config=config,
        statistics=statistics,
        query_names=supported_names,
        binary=binary,
    )
    out["skipped"] = skipped
    return out
