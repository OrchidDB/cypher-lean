#!/usr/bin/env python3
"""
Live PostgreSQL Benchmark for Flink Postgres-CDC Partial Materialization.

1. Creates an isolated schema `pg_cdc_bench` in local PostgreSQL with:
     - `customers` (10,000 rows, versioned table with PK `id`)
     - `orders`    (150,000 rows, append-only event stream with PK `order_id`, `event_time`)
2. Parses 5 PostgreSQL SQL queries via `pglast` (libpg_query) and compiles them
   through `.lake/build/bin/flink-workload` into:
     - Flink `postgres-cdc` source DDLs + unified `BEGIN STATEMENT SET` DAG
     - PostgreSQL materialized sink DDLs + auto-indexes
     - Rewritten residual PostgreSQL queries
3. Populates the materialized tables in live PostgreSQL (quiescent Flink output),
   verifies 100% exact result equality on every query, and measures real
   PostgreSQL execution speedup (median of 5 runs).
"""

from __future__ import annotations

import statistics
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pg_workload_opt import optimize_pg_workload

SCHEMA = "flink_cdc_bench"

MAPPING = {
    "nodes": [],
    "edges": [],
    "computed": [],
    "tables": [
        {
            "name": "orders",
            "columns": [
                {"name": "order_id", "type": "int64", "nullable": False},
                {"name": "customer_id", "type": "int64", "nullable": False},
                {"name": "amount", "type": "int64", "nullable": False},
                {"name": "event_time", "type": "timestamp", "nullable": False},
            ],
            "stream": {
                "kind": "appendStream",
                "primaryKey": ["order_id"],
                "watermark": {"column": "event_time", "outOfOrdernessMs": 5000},
            },
        },
        {
            "name": "customers",
            "columns": [
                {"name": "id", "type": "int64", "nullable": False},
                {"name": "name", "type": "text", "nullable": False},
                {"name": "tier", "type": "text", "nullable": False},
                {"name": "updated_at", "type": "timestamp", "nullable": False},
            ],
            "stream": {
                "kind": "versionedTable",
                "primaryKey": ["id"],
                "watermark": {"column": "updated_at", "outOfOrdernessMs": 0},
            },
        },
    ],
}

WORKLOAD_QUERIES = [
    (
        "Q1: High-value orders (>850) + customer",
        """
        SELECT c.name AS customer_name, o.amount AS amount, o.order_id AS oid
        FROM orders o
        INNER JOIN customers c ON o.customer_id = c.id
        WHERE o.amount > 850
        ORDER BY amount DESC, oid ASC
        LIMIT 50
        """,
    ),
    (
        "Q2: VIP orders (>=950) + customer (subsumed by Q1)",
        """
        SELECT o.order_id AS oid, c.name AS customer_name, o.amount AS amount
        FROM orders o
        INNER JOIN customers c ON o.customer_id = c.id
        WHERE o.amount >= 950
        ORDER BY oid ASC
        LIMIT 50
        """,
    ),
    (
        "Q3: Top-20 customers by order count",
        """
        SELECT o.customer_id AS cid, COUNT(*) AS cnt
        FROM orders o
        INNER JOIN customers c ON o.customer_id = c.id
        GROUP BY o.customer_id
        ORDER BY cnt DESC, cid ASC
        LIMIT 20
        """,
    ),
    (
        "Q4: Top-20 customers by total spend",
        """
        SELECT o.customer_id AS cid, SUM(o.amount) AS total
        FROM orders o
        INNER JOIN customers c ON o.customer_id = c.id
        GROUP BY o.customer_id
        ORDER BY total DESC, cid ASC
        LIMIT 20
        """,
    ),
    (
        "Q5: Per-customer + tier count & spend (key-subsumed)",
        """
        SELECT o.customer_id AS cid, c.tier AS tier, COUNT(*) AS cnt, SUM(o.amount) AS total
        FROM orders o
        INNER JOIN customers c ON o.customer_id = c.id
        GROUP BY o.customer_id, c.tier
        ORDER BY total DESC, cid ASC
        LIMIT 20
        """,
    ),
    (
        "Q6: Filtered LEFT JOIN (outerToInner + Flink)",
        """
        SELECT o.order_id AS oid, c.name AS customer_name, o.amount AS amount
        FROM orders o
        LEFT JOIN customers c ON o.customer_id = c.id
        WHERE c.tier = 'platinum' AND o.amount > 850
        ORDER BY amount DESC, oid ASC
        LIMIT 50
        """,
    ),
]


def psql_exec(sql: str, fetch: bool = False) -> str:
    full_sql = f"SET search_path TO {SCHEMA};\n{sql}"
    cmd = ["psql", "-d", "postgres", "-v", "ON_ERROR_STOP=1", "-q"]
    if fetch:
        cmd += ["-t", "-A", "-F", "\t"]
    proc = subprocess.run(cmd, input=full_sql, text=True, capture_output=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"psql failed:\n{proc.stderr}\nSQL:\n{sql}")
    return proc.stdout.strip()


def time_query(sql: str, runs: int = 5) -> tuple[str, float]:
    # Warm up once
    out = psql_exec(sql, fetch=True)
    times = []
    for _ in range(runs):
        t0 = time.perf_counter()
        out = psql_exec(sql, fetch=True)
        times.append((time.perf_counter() - t0) * 1000.0)
    return out, statistics.median(times)


def setup_benchmark_db() -> None:
    print("Setting up PostgreSQL benchmark schema (10,000 customers, 150,000 orders)...")
    psql_exec(
        f"""
        DROP SCHEMA IF EXISTS {SCHEMA} CASCADE;
        CREATE SCHEMA {SCHEMA};
        SET search_path TO {SCHEMA};

        CREATE TABLE customers (
            id BIGINT PRIMARY KEY,
            name TEXT NOT NULL,
            tier TEXT NOT NULL,
            updated_at TIMESTAMP NOT NULL
        );

        CREATE TABLE orders (
            order_id BIGINT PRIMARY KEY,
            customer_id BIGINT NOT NULL,
            amount BIGINT NOT NULL,
            event_time TIMESTAMP NOT NULL
        );

        INSERT INTO customers (id, name, tier, updated_at)
        SELECT
            g,
            'Customer_' || g,
            CASE WHEN g % 10 = 0 THEN 'platinum'
                 WHEN g % 3 = 0 THEN 'gold'
                 ELSE 'standard' END,
            TIMESTAMP '2026-01-01 00:00:00'
        FROM generate_series(1, 10000) AS g;

        INSERT INTO orders (order_id, customer_id, amount, event_time)
        SELECT
            g::BIGINT,
            1 + ((g::BIGINT * 7919) % 10000),
            1 + ((g::BIGINT * 104729) % 1000),
            TIMESTAMP '2026-01-01 00:00:00' + ((g % 600) * INTERVAL '1 second')
        FROM generate_series(1, 150000) AS g;

        ANALYZE customers;
        ANALYZE orders;
        """
    )


def main() -> None:
    setup_benchmark_db()

    sql_list = [q for _, q in WORKLOAD_QUERIES]
    compiled = optimize_pg_workload(
        MAPPING,
        sql_list,
        config={
            "sinkPrefix": "mat_pg_",
            "tumbleWindowMs": 60000,
            "mergeDisjunctiveFilters": True,
            "source": "postgres-cdc",
            "pgHost": "localhost",
            "pgPort": 5432,
            "pgDatabase": "postgres",
            "pgSchema": SCHEMA,
            "target": "postgres",
        },
    )

    print(
        f"\nCompiled {len(WORKLOAD_QUERIES)} PostgreSQL queries → "
        f"{compiled['dagNodes']} Flink DAG nodes, {compiled['dagSinks']} coalesced sinks!"
    )

    print("\n--- Flink Postgres-CDC Source DDLs ---")
    for ddl in compiled["flinkSourceDDLs"]:
        print(ddl)

    print("\n--- Unified Flink DAG Statement Set ---")
    print(compiled["flinkStatementSet"])

    # Create materialized tables + auto-indexes and backfill in live Postgres
    print("\nMaterializing sinks + auto-indexes in live PostgreSQL...")
    for ddl in compiled["targetSinkDDLs"]:
        psql_exec(ddl)
    for backfill in compiled["backfillSqls"]:
        psql_exec(backfill)
    psql_exec("ANALYZE;")

    # Verify exact equality and benchmark!
    print("\n=== Live PostgreSQL Benchmark Results (median of 5 runs) ===")
    print(f"{'Query':<52} | {'Baseline (ms)':>13} | {'Mat (ms)':>10} | {'Speedup':>8} | {'Exact?':>6}")
    print("-" * 102)

    total_base = 0.0
    total_mat = 0.0
    for (label, orig_sql), res_sql in zip(WORKLOAD_QUERIES, compiled["residualQueries"]):
        base_out, base_ms = time_query(orig_sql)
        mat_out, mat_ms = time_query(res_sql)
        exact = base_out == mat_out
        if not exact:
            print(f"MISMATCH on {label}!")
            print("BASE (first 3):", base_out.splitlines()[:3])
            print("MAT  (first 3):", mat_out.splitlines()[:3])
            sys.exit(1)
        speedup = base_ms / mat_ms if mat_ms > 0 else 0.0
        total_base += base_ms
        total_mat += mat_ms
        print(f"{label:<52} | {base_ms:13.2f} | {mat_ms:10.2f} | {speedup:7.2f}x | {'YES':>6}")

    print("-" * 102)
    print(f"{'TOTAL WORKLOAD':<52} | {total_base:13.2f} | {total_mat:10.2f} | {total_base / total_mat:7.2f}x | {'ALL OK':>6}")

    # Clean up schema
    psql_exec(f"DROP SCHEMA IF EXISTS {SCHEMA} CASCADE;")


if __name__ == "__main__":
    main()
