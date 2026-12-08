#!/usr/bin/env python3
"""Practical examples & live PostgreSQL benchmarks for cypher-lean skew statistics + rewrites.

1. Creates a self-contained `skew_bench` schema in PostgreSQL with realistic skewed data
   (500k orders, 500k events, 10k tenants, 5k coupons) and runs `ANALYZE`.
2. Gathers live skew statistics from PostgreSQL `pg_stats` via `tools/gather_skew_stats.py`.
3. Rewrites queries using `cypher-lean --pg-opt` with `(skewRewrite true)`.
4. Benchmarks BEFORE vs. AFTER via `EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON)` (median of 5 runs),
   verifies exact result equivalence, and reports distributed hash-partition skew balance.
"""

from __future__ import annotations

import json
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import sexp  # noqa: E402

DSN = "postgresql://localhost/postgres"
SCHEMA = "skew_bench"
BIN = ROOT / ".lake" / "build" / "bin" / "cypher-lean"


def psql(sql: str, dsn: str = DSN) -> str:
    proc = subprocess.run(
        ["psql", dsn, "-v", "ON_ERROR_STOP=1", "-At", "-c", sql],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"psql failed:\n{proc.stderr}\nSQL:\n{sql}")
    return proc.stdout


def setup_schema() -> None:
    print("Setting up PostgreSQL schema `skew_bench` (500k orders, 500k events)...")
    psql(f"""
        DROP SCHEMA IF EXISTS {SCHEMA} CASCADE;
        CREATE SCHEMA {SCHEMA};

        CREATE TABLE {SCHEMA}.tenants (
            id BIGINT PRIMARY KEY,
            name TEXT NOT NULL,
            tier TEXT NOT NULL
        );
        INSERT INTO {SCHEMA}.tenants (id, name, tier)
        SELECT g, 'tenant_' || g,
               CASE WHEN g = 1 THEN 'whale'
                    WHEN g = 2 THEN 'enterprise'
                    WHEN g <= 25 THEN 'vip'
                    ELSE 'smb' END
        FROM generate_series(1, 10000) AS g;

        CREATE TABLE {SCHEMA}.coupons (
            id BIGINT PRIMARY KEY,
            code TEXT NOT NULL,
            discount_pct INT NOT NULL
        );
        INSERT INTO {SCHEMA}.coupons (id, code, discount_pct)
        SELECT g, 'PROMO_' || g, 5 + (g % 25)
        FROM generate_series(1, 5000) AS g;

        -- 500,000 orders:
        --   tenant_id: 50% = 1 (whale), 10% = 2 (enterprise), 40% spread across 3..10000
        --   coupon_id: 90% NULL, 10% spread across 1..5000
        CREATE TABLE {SCHEMA}.orders (
            id BIGINT PRIMARY KEY,
            tenant_id BIGINT,
            coupon_id BIGINT,
            amount INT NOT NULL
        );
        INSERT INTO {SCHEMA}.orders (id, tenant_id, coupon_id, amount)
        SELECT
            g,
            CASE
                WHEN g <= 250000 THEN 1
                WHEN g <= 300000 THEN 2
                WHEN g <= 499000 THEN 3 + ((g::bigint * 7919) % 9998)
                ELSE NULL
            END,
            CASE
                WHEN g % 10 = 0 THEN 1 + ((g / 10) % 5000)
                ELSE NULL
            END,
            10 + (g % 500)
        FROM generate_series(1, 500000) AS g;

        -- Partial index on non-null coupon_id (very common in production PG!)
        CREATE INDEX idx_orders_coupon_nonnull
            ON {SCHEMA}.orders (coupon_id) WHERE coupon_id IS NOT NULL;
        -- Partial index for cold tenants (excludes whale tenants 1 & 2, tiny & fast!)
        CREATE INDEX idx_orders_cold_tenants
            ON {SCHEMA}.orders (tenant_id) WHERE NOT (tenant_id = 1 OR tenant_id = 2);
        CREATE INDEX idx_orders_tenant
            ON {SCHEMA}.orders (tenant_id);

        -- 500,000 events:
        --   event_type: 70% 'page_view', 15% 'click', 14% across 2000 rare types, 1% NULL
        CREATE TABLE {SCHEMA}.events (
            id BIGINT PRIMARY KEY,
            event_type TEXT,
            user_id BIGINT NOT NULL
        );
        INSERT INTO {SCHEMA}.events (id, event_type, user_id)
        SELECT
            g,
            CASE
                WHEN g <= 350000 THEN 'page_view'
                WHEN g <= 425000 THEN 'click'
                WHEN g <= 495000 THEN 'custom_' || ((g * 31) % 2000)
                ELSE NULL
            END,
            1 + (g % 50000)
        FROM generate_series(1, 500000) AS g;

        CREATE INDEX idx_events_cold_type
            ON {SCHEMA}.events (event_type)
            WHERE event_type IS NULL OR NOT (event_type = 'page_view' OR event_type = 'click');

        ANALYZE {SCHEMA}.tenants;
        ANALYZE {SCHEMA}.coupons;
        ANALYZE {SCHEMA}.orders;
        ANALYZE {SCHEMA}.events;
    """)


def mapping_doc() -> dict[str, Any]:
    return {
        "tables": [
            {
                "name": "tenants",
                "columns": [
                    {"name": "id", "type": "int64", "nullable": False},
                    {"name": "name", "type": "text", "nullable": False},
                    {"name": "tier", "type": "text", "nullable": False},
                ],
                "primaryKey": ["id"],
            },
            {
                "name": "coupons",
                "columns": [
                    {"name": "id", "type": "int64", "nullable": False},
                    {"name": "code", "type": "text", "nullable": False},
                    {"name": "discount_pct", "type": "int64", "nullable": False},
                ],
                "primaryKey": ["id"],
            },
            {
                "name": "orders",
                "columns": [
                    {"name": "id", "type": "int64", "nullable": False},
                    {"name": "tenant_id", "type": "int64", "nullable": True},
                    {"name": "coupon_id", "type": "int64", "nullable": True},
                    {"name": "amount", "type": "int64", "nullable": False},
                ],
                "primaryKey": ["id"],
            },
            {
                "name": "events",
                "columns": [
                    {"name": "id", "type": "int64", "nullable": False},
                    {"name": "event_type", "type": "text", "nullable": True},
                    {"name": "user_id", "type": "int64", "nullable": False},
                ],
                "primaryKey": ["id"],
            },
        ],
        "nodes": [],
        "edges": [],
    }


def explain_median(sql: str, runs: int = 5) -> dict[str, Any]:
    """Run EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) in `skew_bench` search_path."""
    times: list[float] = []
    last_plan: dict[str, Any] = {}
    # Warmup run
    psql(f"SET search_path TO {SCHEMA}; EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) {sql};")
    for _ in range(runs):
        out = psql(f"SET search_path TO {SCHEMA}; EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) {sql};")
        # psql -At prints SET\n[...] — strip leading non-JSON lines
        json_start = out.find("[")
        parsed = json.loads(out[json_start:])[0]
        times.append(float(parsed["Execution Time"]))
        last_plan = parsed["Plan"]

    def collect_nodes(node: dict[str, Any]) -> list[str]:
        desc = node["Node Type"]
        if "Index Name" in node:
            desc += f"({node['Index Name']})"
        elif "Relation Name" in node:
            desc += f"({node['Relation Name']})"
        out_n = [desc]
        for ch in node.get("Plans", []):
            out_n.extend(collect_nodes(ch))
        return out_n

    def sum_buffers(node: dict[str, Any]) -> int:
        # Top-level node in PG EXPLAIN already accumulates subtree buffers
        return int(node.get("Shared Hit Blocks", 0)) + int(node.get("Shared Read Blocks", 0))

    return {
        "median_ms": round(statistics.median(times), 2),
        "min_ms": round(min(times), 2),
        "rows": int(last_plan.get("Actual Rows", 0)),
        "buffers": sum_buffers(last_plan),
        "nodes": collect_nodes(last_plan),
    }


def verify_equiv_pg(orig_sql: str, rewritten_sql: str) -> None:
    """Verify exact multiset equality in PostgreSQL using EXCEPT ALL in both directions."""
    q = f"""
        SET search_path TO {SCHEMA};
        SELECT COUNT(*) FROM (
            ({orig_sql}) EXCEPT ALL ({rewritten_sql})
        ) d1
        UNION ALL
        SELECT COUNT(*) FROM (
            ({rewritten_sql}) EXCEPT ALL ({orig_sql})
        ) d2;
    """
    out = psql(q).strip().splitlines()
    # Skip `SET` line if present
    nums = [int(x) for x in out if x.isdigit()]
    assert nums == [0, 0], f"Result mismatch! diff counts = {nums}"


def partition_skew_ratio(table: str, col: str, where_clause: str, num_parts: int = 16) -> tuple[int, float]:
    """Compute (max_partition_rows, max/avg_ratio) under 16-way hash partitioning."""
    q = f"""
        SET search_path TO {SCHEMA};
        WITH p AS (
            SELECT abs(hashtext(COALESCE("{col}"::text, '__NULL__'))) % {num_parts} AS part,
                   COUNT(*)::bigint AS cnt
            FROM {table}
            WHERE {where_clause}
            GROUP BY 1
        )
        SELECT COALESCE(MAX(cnt), 0), ROUND(COALESCE(MAX(cnt)::numeric / NULLIF(AVG(cnt), 0), 1), 2)
        FROM p;
    """
    lines = [l for l in psql(q).strip().splitlines() if "\t" in l or "|" in l]
    sep = "\t" if "\t" in lines[-1] else "|"
    mx, ratio = lines[-1].split(sep)
    return int(mx), float(ratio)


def main() -> int:
    setup_schema()

    with tempfile.TemporaryDirectory() as tmp:
        stats_path = Path(tmp) / "pg_skew_stats.sexp"

        # 1. Gather live skew statistics from PostgreSQL pg_stats
        print("\n=== Step 1: Gathering Live Skew Statistics from PostgreSQL pg_stats ===")
        gather = subprocess.run(
            [
                sys.executable,
                str(ROOT / "tools" / "gather_skew_stats.py"),
                "--postgres-dsn",
                DSN,
                "--schema",
                SCHEMA,
                "--exact-skew",
                "--format",
                "sexpr",
                "--out",
                str(stats_path),
                "--report",
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        print(gather.stderr)
        stats_obj = sexp.loads(stats_path.read_text(encoding="utf-8"))

        # 2. Rewrite practical queries with cypher-lean --pg-opt (skewRewrite = true)
        benchmarks = [
            (
                "1. NULL-Skewed Coupon Join (90% NULLs + partial index)",
                "SELECT o.id, c.code FROM orders o JOIN coupons c ON o.coupon_id = c.id",
                ("orders", "coupon_id", "TRUE", "coupon_id IS NOT NULL"),
            ),
            (
                "2. Hot-Key Multi-Tenant Join (50% whale + 10% enterprise + VIP filter)",
                "SELECT o.id, t.name FROM orders o JOIN tenants t ON o.tenant_id = t.id WHERE t.tier = 'vip'",
                ("orders", "tenant_id", "TRUE", "NOT (tenant_id = 1 OR tenant_id = 2)"),
            ),
            (
                "3. Skewed Event-Type Aggregation (70% page_view, 15% click, 1% NULL)",
                "SELECT e.event_type, COUNT(*) AS cnt FROM events e GROUP BY e.event_type",
                ("events", "event_type", "TRUE", "event_type IS NULL OR NOT (event_type = 'page_view' OR event_type = 'click')"),
            ),
        ]

        req = {
            "mapping": mapping_doc(),
            "statistics": stats_obj,
            "skewRewrite": True,
            "queries": [sql for _, sql, _ in benchmarks],
        }
        proc = subprocess.run(
            [str(BIN), "--pg-opt"],
            input=sexp.dumps(req),
            capture_output=True,
            text=True,
            check=True,
        )
        results = sexp.loads(proc.stdout)["results"]

        print("=== Step 2 & 3: Rewritten Queries & Live PostgreSQL 14.17 Benchmarks ===\n")
        summary_rows = []
        for (title, orig_sql, part_info), res in zip(benchmarks, results):
            assert res["ok"], f"Rewrite failed for {title}: {res}"
            rewritten = res["sql"]

            # Verify exact multiset equivalence in PostgreSQL!
            verify_equiv_pg(orig_sql, rewritten)

            before = explain_median(orig_sql, runs=5)
            after = explain_median(rewritten, runs=5)
            speedup = before["median_ms"] / after["median_ms"] if after["median_ms"] > 0 else 1.0

            tbl, col, w_before, w_after = part_info
            p_max_b, p_rat_b = partition_skew_ratio(tbl, col, w_before)
            p_max_a, p_rat_a = partition_skew_ratio(tbl, col, w_after)

            print(f"### {title}")
            print(f"BEFORE SQL:\n  {orig_sql}")
            print(f"AFTER SQL (cypher-lean --skew-rewrite):\n  " + rewritten.replace("\n", "\n  "))
            print(f"EQUIVALENCE: [VERIFIED] 0 differing rows via EXCEPT ALL ({before['rows']} rows)")
            print(
                f"PG TIMING:   before={before['median_ms']:.2f} ms ({before['buffers']} buffers)  "
                f"->  after={after['median_ms']:.2f} ms ({after['buffers']} buffers)  "
                f"[{speedup:.2f}x]"
            )
            print(f"BEFORE PLAN: {' -> '.join(before['nodes'][:5])}")
            print(f"AFTER PLAN:  {' -> '.join(after['nodes'][:6])}")
            print(
                f"16-WAY HASH PARTITION SKEW (cold tail): "
                f"max={p_max_b:,} rows ({p_rat_b}x avg) -> max={p_max_a:,} rows ({p_rat_a}x avg)\n"
            )
            summary_rows.append((title, before, after, speedup, p_rat_b, p_rat_a))

        print("=== Summary Table ===")
        print(f"{'Scenario':<56} | {'Before':>9} | {'After':>9} | {'Speedup':>7} | {'Buffers B->A':>15} | {'16-Part Skew'}")
        print("-" * 120)
        for title, b, a, sp, rb, ra in summary_rows:
            print(
                f"{title[:56]:<56} | {b['median_ms']:>6.2f} ms | {a['median_ms']:>6.2f} ms | "
                f"{sp:>6.2f}x | {b['buffers']:>6} -> {a['buffers']:<6} | {rb}x -> {ra}x"
            )

    # Clean up benchmark schema
    psql(f"DROP SCHEMA IF EXISTS {SCHEMA} CASCADE;")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
