#!/usr/bin/env python3
"""
Customer 360 (C360) 13-Table / 12-Join Live PostgreSQL Benchmark
for Flink Postgres-CDC Partial Materialization.

Snowflake C360 Schema (1 fact stream + 12 versioned dimension tables):
  orders (1,000,000 rows, appendStream)
   ├─ customers (50,000)
   │   ├─ segments (20)
   │   └─ regions (50) ──▶ countries (200)
   ├─ products (20,000)
   │   ├─ categories (100)
   │   ├─ brands (500)
   │   └─ suppliers (1,000)
   ├─ stores (500)
   │   └─ channels (10)
   ├─ promotions (200)
   └─ payment_methods (15)

Workload: 8 realistic C360 PostgreSQL queries (with up to 12 joins each!)
parsed via `pglast` (libpg_query) → `Sql.optimizeFor` → `compileMultiQuery`
(Flink `postgres-cdc` → chained `FOR SYSTEM_TIME AS OF` temporal joins →
coalesced PostgreSQL JDBC sinks + auto-indexes).
"""

from __future__ import annotations

import argparse
import json
import statistics
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pg_workload_opt import optimize_pg_workload

SCHEMA = "c360_bench"


def _dim_table(name: str, cols: list[tuple[str, str]]) -> dict:
    return {
        "name": name,
        "columns": [{"name": c, "type": t, "nullable": False} for c, t in cols],
        "stream": {
            "kind": "versionedTable",
            "primaryKey": ["id"],
            "watermark": {"column": "updated_at", "outOfOrdernessMs": 0},
        },
    }


C360_MAPPING = {
    "nodes": [],
    "edges": [],
    "computed": [],
    "tables": [
        {
            "name": "orders",
            "columns": [
                {"name": "order_id", "type": "int64", "nullable": False},
                {"name": "customer_id", "type": "int64", "nullable": False},
                {"name": "product_id", "type": "int64", "nullable": False},
                {"name": "store_id", "type": "int64", "nullable": False},
                {"name": "promo_id", "type": "int64", "nullable": False},
                {"name": "payment_id", "type": "int64", "nullable": False},
                {"name": "amount", "type": "int64", "nullable": False},
                {"name": "qty", "type": "int64", "nullable": False},
                {"name": "event_time", "type": "timestamp", "nullable": False},
            ],
            "stream": {
                "kind": "appendStream",
                "primaryKey": ["order_id"],
                "watermark": {"column": "event_time", "outOfOrdernessMs": 5000},
            },
        },
        _dim_table("customers", [("id", "int64"), ("name", "text"), ("segment_id", "int64"), ("region_id", "int64"), ("updated_at", "timestamp")]),
        _dim_table("segments", [("id", "int64"), ("seg_name", "text"), ("updated_at", "timestamp")]),
        _dim_table("regions", [("id", "int64"), ("reg_name", "text"), ("country_id", "int64"), ("updated_at", "timestamp")]),
        _dim_table("countries", [("id", "int64"), ("country_code", "text"), ("updated_at", "timestamp")]),
        _dim_table("products", [("id", "int64"), ("sku", "text"), ("category_id", "int64"), ("brand_id", "int64"), ("supplier_id", "int64"), ("updated_at", "timestamp")]),
        _dim_table("categories", [("id", "int64"), ("cat_name", "text"), ("updated_at", "timestamp")]),
        _dim_table("brands", [("id", "int64"), ("brand_name", "text"), ("updated_at", "timestamp")]),
        _dim_table("suppliers", [("id", "int64"), ("sup_name", "text"), ("updated_at", "timestamp")]),
        _dim_table("stores", [("id", "int64"), ("store_name", "text"), ("channel_id", "int64"), ("updated_at", "timestamp")]),
        _dim_table("channels", [("id", "int64"), ("chan_name", "text"), ("updated_at", "timestamp")]),
        _dim_table("promotions", [("id", "int64"), ("promo_code", "text"), ("updated_at", "timestamp")]),
        _dim_table("payment_methods", [("id", "int64"), ("pay_type", "text"), ("updated_at", "timestamp")]),
    ],
}

# Full 12-join C360 FROM clause (13 tables!)
FULL_12_JOIN_FROM = """
FROM orders o
INNER JOIN customers c        ON o.customer_id = c.id
INNER JOIN segments seg       ON c.segment_id  = seg.id
INNER JOIN regions reg        ON c.region_id   = reg.id
INNER JOIN countries ctry     ON reg.country_id = ctry.id
INNER JOIN products p         ON o.product_id  = p.id
INNER JOIN categories cat     ON p.category_id = cat.id
INNER JOIN brands br          ON p.brand_id    = br.id
INNER JOIN suppliers sup      ON p.supplier_id = sup.id
INNER JOIN stores st          ON o.store_id    = st.id
INNER JOIN channels ch        ON st.channel_id = ch.id
INNER JOIN promotions pr      ON o.promo_id    = pr.id
INNER JOIN payment_methods pm ON o.payment_id  = pm.id
"""

C360_QUERIES = [
    (
        "Q1 (12 joins): High-value full C360 feed (>900)",
        f"""
        SELECT o.order_id AS oid, c.name AS customer, seg.seg_name AS segment,
               ctry.country_code AS country, p.sku AS sku, cat.cat_name AS category,
               br.brand_name AS brand, sup.sup_name AS supplier, ch.chan_name AS channel,
               pr.promo_code AS promo, pm.pay_type AS payment, o.amount AS amount
        {FULL_12_JOIN_FROM}
        WHERE o.amount > 900
        ORDER BY amount DESC, oid ASC
        LIMIT 50
        """,
    ),
    (
        "Q2 (12 joins): VIP C360 feed (>=970, subsumed by Q1)",
        f"""
        SELECT o.order_id AS oid, c.name AS customer, seg.seg_name AS segment,
               reg.reg_name AS region, ctry.country_code AS country,
               cat.cat_name AS category, st.store_name AS store, o.amount AS amount
        {FULL_12_JOIN_FROM}
        WHERE o.amount >= 970
        ORDER BY oid ASC
        LIMIT 50
        """,
    ),
    (
        "Q3 (12 joins): Revenue by segment (60s tumble rollup)",
        f"""
        SELECT seg.seg_name AS segment, COUNT(*) AS orders_cnt, SUM(o.amount) AS revenue
        {FULL_12_JOIN_FROM}
        GROUP BY seg.seg_name
        ORDER BY revenue DESC, segment ASC
        LIMIT 20
        """,
    ),
    (
        "Q4 (12 joins): Revenue by segment + channel (key-subsumed)",
        f"""
        SELECT seg.seg_name AS segment, ch.chan_name AS channel,
               COUNT(*) AS orders_cnt, SUM(o.amount) AS revenue, SUM(o.qty) AS units
        {FULL_12_JOIN_FROM}
        GROUP BY seg.seg_name, ch.chan_name
        ORDER BY revenue DESC, segment ASC, channel ASC
        LIMIT 20
        """,
    ),
    (
        "Q5 (12 joins): Revenue by category + brand",
        f"""
        SELECT cat.cat_name AS category, br.brand_name AS brand,
               COUNT(*) AS orders_cnt, SUM(o.amount) AS revenue
        {FULL_12_JOIN_FROM}
        GROUP BY cat.cat_name, br.brand_name
        ORDER BY revenue DESC, category ASC, brand ASC
        LIMIT 20
        """,
    ),
    (
        "Q6 (12 joins): Revenue by country + payment method",
        f"""
        SELECT ctry.country_code AS country, pm.pay_type AS payment,
               COUNT(*) AS orders_cnt, SUM(o.amount) AS revenue
        {FULL_12_JOIN_FROM}
        GROUP BY ctry.country_code, pm.pay_type
        ORDER BY revenue DESC, country ASC, payment ASC
        LIMIT 20
        """,
    ),
    (
        "Q7 (12 joins): Promo effectiveness by channel + promo",
        f"""
        SELECT ch.chan_name AS channel, pr.promo_code AS promo,
               COUNT(*) AS orders_cnt, SUM(o.amount) AS revenue
        {FULL_12_JOIN_FROM}
        GROUP BY ch.chan_name, pr.promo_code
        ORDER BY revenue DESC, channel ASC, promo ASC
        LIMIT 20
        """,
    ),
    (
        "Q8 (12 joins): Filtered LEFT JOIN C360 (outerToInner)",
        """
        SELECT o.order_id AS oid, c.name AS customer, seg.seg_name AS segment,
               ctry.country_code AS country, br.brand_name AS brand, o.amount AS amount
        FROM orders o
        INNER JOIN customers c        ON o.customer_id = c.id
        INNER JOIN segments seg       ON c.segment_id  = seg.id
        INNER JOIN regions reg        ON c.region_id   = reg.id
        INNER JOIN countries ctry     ON reg.country_id = ctry.id
        INNER JOIN products p         ON o.product_id  = p.id
        INNER JOIN categories cat     ON p.category_id = cat.id
        INNER JOIN brands br          ON p.brand_id    = br.id
        INNER JOIN suppliers sup      ON p.supplier_id = sup.id
        INNER JOIN stores st          ON o.store_id    = st.id
        INNER JOIN channels ch        ON st.channel_id = ch.id
        INNER JOIN promotions pr      ON o.promo_id    = pr.id
        LEFT JOIN payment_methods pm  ON o.payment_id  = pm.id
        WHERE pm.pay_type = 'pay_1' AND o.amount > 900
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


def explain_time_ms(sql: str, runs: int = 5) -> tuple[str, float]:
    out = psql_exec(sql, fetch=True)
    times = []
    explain_sql = f"EXPLAIN (ANALYZE, FORMAT JSON)\n{sql}"
    for _ in range(runs):
        raw = psql_exec(explain_sql, fetch=True)
        plan = json.loads(raw)
        times.append(float(plan[0]["Execution Time"]))
    return out, statistics.median(times)


def setup_c360_db(num_orders: int, num_customers: int) -> None:
    print(f"Setting up 13-table C360 PostgreSQL schema ({num_orders:,} orders, {num_customers:,} customers, 12 dimension tables)...")
    psql_exec(
        f"""
        DROP SCHEMA IF EXISTS {SCHEMA} CASCADE;
        CREATE SCHEMA {SCHEMA};
        SET search_path TO {SCHEMA};

        CREATE TABLE segments        (id BIGINT PRIMARY KEY, seg_name TEXT NOT NULL, updated_at TIMESTAMP NOT NULL);
        CREATE TABLE countries       (id BIGINT PRIMARY KEY, country_code TEXT NOT NULL, updated_at TIMESTAMP NOT NULL);
        CREATE TABLE regions         (id BIGINT PRIMARY KEY, reg_name TEXT NOT NULL, country_id BIGINT NOT NULL, updated_at TIMESTAMP NOT NULL);
        CREATE TABLE customers       (id BIGINT PRIMARY KEY, name TEXT NOT NULL, segment_id BIGINT NOT NULL, region_id BIGINT NOT NULL, updated_at TIMESTAMP NOT NULL);
        CREATE TABLE categories      (id BIGINT PRIMARY KEY, cat_name TEXT NOT NULL, updated_at TIMESTAMP NOT NULL);
        CREATE TABLE brands          (id BIGINT PRIMARY KEY, brand_name TEXT NOT NULL, updated_at TIMESTAMP NOT NULL);
        CREATE TABLE suppliers       (id BIGINT PRIMARY KEY, sup_name TEXT NOT NULL, updated_at TIMESTAMP NOT NULL);
        CREATE TABLE products        (id BIGINT PRIMARY KEY, sku TEXT NOT NULL, category_id BIGINT NOT NULL, brand_id BIGINT NOT NULL, supplier_id BIGINT NOT NULL, updated_at TIMESTAMP NOT NULL);
        CREATE TABLE channels        (id BIGINT PRIMARY KEY, chan_name TEXT NOT NULL, updated_at TIMESTAMP NOT NULL);
        CREATE TABLE stores          (id BIGINT PRIMARY KEY, store_name TEXT NOT NULL, channel_id BIGINT NOT NULL, updated_at TIMESTAMP NOT NULL);
        CREATE TABLE promotions      (id BIGINT PRIMARY KEY, promo_code TEXT NOT NULL, updated_at TIMESTAMP NOT NULL);
        CREATE TABLE payment_methods (id BIGINT PRIMARY KEY, pay_type TEXT NOT NULL, updated_at TIMESTAMP NOT NULL);
        CREATE TABLE orders (
            order_id BIGINT PRIMARY KEY,
            customer_id BIGINT NOT NULL,
            product_id BIGINT NOT NULL,
            store_id BIGINT NOT NULL,
            promo_id BIGINT NOT NULL,
            payment_id BIGINT NOT NULL,
            amount BIGINT NOT NULL,
            qty BIGINT NOT NULL,
            event_time TIMESTAMP NOT NULL
        );

        INSERT INTO segments        SELECT g::BIGINT, 'seg_' || g, TIMESTAMP '2026-01-01' FROM generate_series(1, 20) g;
        INSERT INTO countries       SELECT g::BIGINT, 'C' || g, TIMESTAMP '2026-01-01' FROM generate_series(1, 200) g;
        INSERT INTO regions         SELECT g::BIGINT, 'reg_' || g, 1 + ((g * 13) % 200), TIMESTAMP '2026-01-01' FROM generate_series(1, 50) g;
        INSERT INTO customers       SELECT g::BIGINT, 'cust_' || g, 1 + (g % 20), 1 + (g % 50), TIMESTAMP '2026-01-01' FROM generate_series(1, {num_customers}) g;
        INSERT INTO categories      SELECT g::BIGINT, 'cat_' || g, TIMESTAMP '2026-01-01' FROM generate_series(1, 100) g;
        INSERT INTO brands          SELECT g::BIGINT, 'brand_' || g, TIMESTAMP '2026-01-01' FROM generate_series(1, 500) g;
        INSERT INTO suppliers       SELECT g::BIGINT, 'sup_' || g, TIMESTAMP '2026-01-01' FROM generate_series(1, 1000) g;
        INSERT INTO products        SELECT g::BIGINT, 'SKU-' || g, 1 + (g % 100), 1 + (g % 500), 1 + (g % 1000), TIMESTAMP '2026-01-01' FROM generate_series(1, 20000) g;
        INSERT INTO channels        SELECT g::BIGINT, 'chan_' || g, TIMESTAMP '2026-01-01' FROM generate_series(1, 10) g;
        INSERT INTO stores          SELECT g::BIGINT, 'store_' || g, 1 + (g % 10), TIMESTAMP '2026-01-01' FROM generate_series(1, 500) g;
        INSERT INTO promotions      SELECT g::BIGINT, 'PROMO_' || g, TIMESTAMP '2026-01-01' FROM generate_series(1, 200) g;
        INSERT INTO payment_methods SELECT g::BIGINT, 'pay_' || g, TIMESTAMP '2026-01-01' FROM generate_series(1, 15) g;

        INSERT INTO orders (order_id, customer_id, product_id, store_id, promo_id, payment_id, amount, qty, event_time)
        SELECT
            g::BIGINT,
            1 + ((g::BIGINT * 7919) % {num_customers}),
            1 + ((g::BIGINT * 3571) % 20000),
            1 + ((g::BIGINT * 101) % 500),
            1 + ((g::BIGINT * 37) % 200),
            1 + ((g::BIGINT * 7) % 15),
            1 + ((g::BIGINT * 104729) % 1000),
            1 + (g % 5),
            TIMESTAMP '2026-01-01 00:00:00' + ((g % 300) * INTERVAL '1 second')
        FROM generate_series(1, {num_orders}) g;

        ANALYZE;
        """
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="13-table / 12-join C360 Live PostgreSQL Benchmark")
    parser.add_argument("--orders", type=int, default=1_000_000)
    parser.add_argument("--customers", type=int, default=50_000)
    parser.add_argument("--runs", type=int, default=5)
    args = parser.parse_args()

    setup_c360_db(args.orders, args.customers)

    sql_list = [q for _, q in C360_QUERIES]
    compiled = optimize_pg_workload(
        C360_MAPPING,
        sql_list,
        config={
            "sinkPrefix": "mat_c360_",
            "tumbleWindowMs": 60000,
            "mergeDisjunctiveFilters": True,
            "optimizeSql": True,
            "source": "postgres-cdc",
            "pgHost": "localhost",
            "pgPort": 5432,
            "pgDatabase": "postgres",
            "pgSchema": SCHEMA,
            "target": "postgres",
        },
    )

    print(
        f"\nCompiled {len(C360_QUERIES)} 12-join C360 PostgreSQL queries → "
        f"{compiled['dagNodes']} Flink DAG nodes, {compiled['dagSinks']} coalesced sinks, "
        f"{len(compiled['flinkSourceDDLs'])} postgres-cdc sources!"
    )

    print("\nMaterializing sinks + auto-indexes in live PostgreSQL...")
    for ddl in compiled["targetSinkDDLs"]:
        psql_exec(ddl)
    for backfill in compiled["backfillSqls"]:
        psql_exec(backfill)
    psql_exec("ANALYZE;")

    for i in range(compiled["dagSinks"]):
        cnt = int(psql_exec(f'SELECT COUNT(*) FROM "mat_c360_{i}";', fetch=True))
        print(f"  mat_c360_{i}: {cnt:,} rows (vs {args.orders:,} raw orders across 12 joins)")

    print(f"\n=== Live PostgreSQL C360 12-Join Benchmark ({args.orders:,} orders, median of {args.runs} EXPLAIN ANALYZE runs) ===")
    print(f"{'Query':<58} | {'Baseline (ms)':>13} | {'Mat (ms)':>10} | {'Speedup':>8} | {'Exact?':>6}")
    print("-" * 108)

    total_base = 0.0
    total_mat = 0.0
    for (label, orig_sql), res_sql in zip(C360_QUERIES, compiled["residualQueries"]):
        base_out, base_ms = explain_time_ms(orig_sql, runs=args.runs)
        mat_out, mat_ms = explain_time_ms(res_sql, runs=args.runs)
        if base_out != mat_out:
            print(f"MISMATCH on {label}!")
            print("BASE (first 3):", base_out.splitlines()[:3])
            print("MAT  (first 3):", mat_out.splitlines()[:3])
            sys.exit(1)
        speedup = base_ms / mat_ms if mat_ms > 0 else 0.0
        total_base += base_ms
        total_mat += mat_ms
        print(f"{label:<58} | {base_ms:13.2f} | {mat_ms:10.2f} | {speedup:7.2f}x | {'YES':>6}")

    print("-" * 108)
    print(f"{'TOTAL 8-QUERY C360 WORKLOAD (96 JOINS ELIMINATED)':<58} | {total_base:13.2f} | {total_mat:10.2f} | {total_base / total_mat:7.2f}x | {'ALL OK':>6}")

    psql_exec(f"DROP SCHEMA IF EXISTS {SCHEMA} CASCADE;")


if __name__ == "__main__":
    main()
