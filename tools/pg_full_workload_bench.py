#!/usr/bin/env python3
"""
Full PostgreSQL Workload (DDL + INSERT/UPSERT/UPDATE/DELETE + 250+ SELECTs)
Live Verification & Benchmark for Flink CDC Partial Materialization.

Demonstrates:
  1. Automatic DML mutation inference across 10 tables:
     - `clickstream`, `audit_events` (INSERT-only) → inferred as `appendStream`
       with WATERMARK → bounded `TUMBLE` + `temporalJoin` where safe.
     - `orders`, `customers`, `products`, `inventory` (INSERT + UPSERT + UPDATE +
       DELETE) → inferred as mutable `versionedTable` → retract-capable
       `streamJoin`, `upsertAgg`, and PK-keyed PostgreSQL upsert sinks!
     - `regions`, `categories`, `stores`, `campaigns` (read-only) → `versionedTable`.
  2. Scalable compilation of 250+ real PostgreSQL queries (CTEs, IN, BETWEEN,
     CASE WHEN, COALESCE, LIKE, LEFT JOIN, multi-way joins, plus unsupported
     window/HAVING/UNION queries gracefully passed through).
  3. Live PostgreSQL 100% row-for-row exactness verification BOTH before AND
     after executing real INSERT / UPSERT / UPDATE / DELETE mutations.
  4. Server-side EXPLAIN (ANALYZE, FORMAT JSON) speedup measurement.
"""

from __future__ import annotations

import argparse
import json
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pg_full_workload import (
    apply_sinks_to_postgres,
    compile_full_workload,
    write_workload_artifacts,
)

SCHEMA = "fw_bench"


def psql_exec(sql: str, fetch: bool = False) -> str:
    full_sql = f"SET search_path TO {SCHEMA};\n{sql}"
    cmd = ["psql", "-d", "postgres", "-v", "ON_ERROR_STOP=1", "-q"]
    if fetch:
        cmd += ["-t", "-A", "-F", "\t"]
    proc = subprocess.run(cmd, input=full_sql, text=True, capture_output=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"psql failed:\n{proc.stderr}\nSQL:\n{sql[:1000]}")
    return proc.stdout.strip()


def explain_time_ms(sql: str, runs: int = 3) -> tuple[str, float]:
    out = psql_exec(sql, fetch=True)
    times = []
    explain_sql = f"EXPLAIN (ANALYZE, FORMAT JSON)\n{sql}"
    for _ in range(runs):
        raw = psql_exec(explain_sql, fetch=True)
        plan = json.loads(raw)
        times.append(float(plan[0]["Execution Time"]))
    return out, statistics.median(times)


def build_workload_sql(num_orders: int, num_clicks: int, num_customers: int) -> tuple[str, str, list[str]]:
    """
    Returns:
      - `ddl_and_load_sql`: CREATE TABLE + initial bulk INSERTs
      - `mutations_sql`: Real INSERT, UPSERT (ON CONFLICT DO UPDATE), UPDATE, DELETE statements
      - `select_queries`: 250+ real PostgreSQL SELECT queries
    """
    ddl_sql = """
    CREATE TABLE regions (
        id BIGINT PRIMARY KEY,
        region_name TEXT NOT NULL,
        updated_at TIMESTAMP NOT NULL
    );
    CREATE TABLE categories (
        id BIGINT PRIMARY KEY,
        cat_name TEXT NOT NULL,
        updated_at TIMESTAMP NOT NULL
    );
    CREATE TABLE stores (
        id BIGINT PRIMARY KEY,
        store_name TEXT NOT NULL,
        region_id BIGINT NOT NULL,
        updated_at TIMESTAMP NOT NULL
    );
    CREATE TABLE campaigns (
        id BIGINT PRIMARY KEY,
        camp_name TEXT NOT NULL,
        channel TEXT NOT NULL,
        updated_at TIMESTAMP NOT NULL
    );
    CREATE TABLE customers (
        id BIGINT PRIMARY KEY,
        name TEXT NOT NULL,
        tier TEXT NOT NULL,
        region_id BIGINT NOT NULL,
        updated_at TIMESTAMP NOT NULL
    );
    CREATE TABLE products (
        id BIGINT PRIMARY KEY,
        sku TEXT NOT NULL,
        category_id BIGINT NOT NULL,
        unit_price BIGINT NOT NULL,
        updated_at TIMESTAMP NOT NULL
    );
    CREATE TABLE inventory (
        id BIGINT PRIMARY KEY,
        product_id BIGINT NOT NULL,
        store_id BIGINT NOT NULL,
        stock BIGINT NOT NULL,
        updated_at TIMESTAMP NOT NULL
    );
    CREATE TABLE orders (
        order_id BIGINT PRIMARY KEY,
        customer_id BIGINT NOT NULL,
        product_id BIGINT NOT NULL,
        store_id BIGINT NOT NULL,
        campaign_id BIGINT NOT NULL,
        status TEXT NOT NULL,
        amount BIGINT NOT NULL,
        qty BIGINT NOT NULL,
        event_time TIMESTAMP NOT NULL
    );
    CREATE TABLE clickstream (
        click_id BIGINT PRIMARY KEY,
        store_id BIGINT NOT NULL,
        campaign_id BIGINT NOT NULL,
        page TEXT NOT NULL,
        duration_ms BIGINT NOT NULL,
        event_time TIMESTAMP NOT NULL
    );
    CREATE TABLE audit_events (
        audit_id BIGINT PRIMARY KEY,
        region_id BIGINT NOT NULL,
        action TEXT NOT NULL,
        severity BIGINT NOT NULL,
        created_at TIMESTAMP NOT NULL
    );
    """

    load_sql = f"""
    INSERT INTO regions      SELECT g::BIGINT, 'reg_' || g, TIMESTAMP '2026-01-01' FROM generate_series(1, 50) g;
    INSERT INTO categories   SELECT g::BIGINT, 'cat_' || g, TIMESTAMP '2026-01-01' FROM generate_series(1, 50) g;
    INSERT INTO stores       SELECT g::BIGINT, 'store_' || g, 1 + (g % 50), TIMESTAMP '2026-01-01' FROM generate_series(1, 200) g;
    INSERT INTO campaigns    SELECT g::BIGINT, 'camp_' || g, CASE WHEN g % 3 = 0 THEN 'email' WHEN g % 3 = 1 THEN 'search' ELSE 'social' END, TIMESTAMP '2026-01-01' FROM generate_series(1, 100) g;
    INSERT INTO customers    SELECT g::BIGINT, 'cust_' || g, CASE WHEN g % 10 = 0 THEN 'vip' WHEN g % 3 = 0 THEN 'gold' ELSE 'std' END, 1 + (g % 50), TIMESTAMP '2026-01-01' FROM generate_series(1, {num_customers}) g;
    INSERT INTO products     SELECT g::BIGINT, 'SKU-' || g, 1 + (g % 50), 10 + (g % 500), TIMESTAMP '2026-01-01' FROM generate_series(1, 5000) g;
    INSERT INTO inventory    SELECT g::BIGINT, g::BIGINT, 1 + (g % 200), 100 + (g % 500), TIMESTAMP '2026-01-01' FROM generate_series(1, 5000) g;
    INSERT INTO orders
      SELECT g::BIGINT,
             1 + ((g::BIGINT * 7919) % {num_customers}),
             1 + ((g::BIGINT * 3571) % 5000),
             1 + ((g::BIGINT * 101) % 200),
             1 + ((g::BIGINT * 37) % 100),
             CASE WHEN g % 10 = 0 THEN 'cancelled' WHEN g % 3 = 0 THEN 'pending' ELSE 'paid' END,
             1 + ((g::BIGINT * 104729) % 1000),
             1 + (g % 5),
             TIMESTAMP '2026-01-01 00:00:00' + ((g % 300) * INTERVAL '1 second')
      FROM generate_series(1, {num_orders}) g;
    INSERT INTO clickstream
      SELECT g::BIGINT,
             1 + ((g::BIGINT * 101) % 200),
             1 + ((g::BIGINT * 37) % 100),
             CASE WHEN g % 4 = 0 THEN 'checkout' WHEN g % 4 = 1 THEN 'product' WHEN g % 4 = 2 THEN 'search' ELSE 'home' END,
             100 + ((g::BIGINT * 997) % 5000),
             TIMESTAMP '2026-01-01 00:00:00' + ((g % 300) * INTERVAL '1 second')
      FROM generate_series(1, {num_clicks}) g;
    INSERT INTO audit_events
      SELECT g::BIGINT,
             1 + (g % 50),
             CASE WHEN g % 5 = 0 THEN 'login_fail' ELSE 'api_call' END,
             1 + (g % 5),
             TIMESTAMP '2026-01-01 00:00:00' + ((g % 300) * INTERVAL '1 second')
      FROM generate_series(1, {num_clicks // 2}) g;
    """

    # Realistic OLTP DML mutations: INSERT, UPSERT (ON CONFLICT DO UPDATE), UPDATE, DELETE
    mutations_sql = f"""
    -- Append-only INSERTs on clickstream & audit_events (no UPDATE/DELETE!)
    INSERT INTO clickstream VALUES ({num_clicks + 1}, 1, 1, 'checkout', 4200, TIMESTAMP '2026-01-01 00:04:50');
    INSERT INTO clickstream VALUES ({num_clicks + 2}, 2, 2, 'checkout', 3100, TIMESTAMP '2026-01-01 00:04:55');
    INSERT INTO audit_events VALUES ({num_clicks // 2 + 1}, 1, 'login_fail', 5, TIMESTAMP '2026-01-01 00:04:55');

    -- Mutable DML on orders (INSERT + UPDATE + DELETE)
    INSERT INTO orders VALUES ({num_orders + 1}, 1, 1, 1, 1, 'paid', 995, 3, TIMESTAMP '2026-01-01 00:04:55');
    UPDATE orders SET status = 'paid', amount = amount + 50 WHERE order_id <= 500 AND status = 'pending';
    DELETE FROM orders WHERE order_id <= 200 AND status = 'cancelled';

    -- Mutable DML on customers (UPSERT + UPDATE + DELETE)
    INSERT INTO customers (id, name, tier, region_id, updated_at)
    VALUES (1, 'cust_1_vip', 'vip', 1, TIMESTAMP '2026-01-02')
    ON CONFLICT (id) DO UPDATE SET name = EXCLUDED.name, tier = EXCLUDED.tier, updated_at = EXCLUDED.updated_at;
    UPDATE customers SET tier = 'vip' WHERE id BETWEEN 2 AND 100;
    DELETE FROM customers WHERE id = {num_customers};

    -- Mutable DML on products & inventory (UPDATE + DELETE)
    UPDATE products SET unit_price = unit_price + 25 WHERE id <= 100;
    UPDATE inventory SET stock = stock - 5 WHERE id <= 100;
    DELETE FROM inventory WHERE id = 5000;
    """

    # Build 255 realistic PostgreSQL queries (spanning append-only, mutable multi-join, CTEs, CASE, IN, BETWEEN, LIKE, passthrough)
    selects: list[str] = []

    # 1. Append-only clickstream analytics (40 queries across 4 shapes — uses TUMBLE + temporalJoin!)
    for i in range(10):
        selects.append(
            f"""
            SELECT st.store_name AS store, ca.channel AS channel,
                   COUNT(*) AS clicks, SUM(cl.duration_ms) AS total_ms
            FROM clickstream cl
            INNER JOIN stores st ON cl.store_id = st.id
            INNER JOIN campaigns ca ON cl.campaign_id = ca.id
            GROUP BY st.store_name, ca.channel
            ORDER BY total_ms DESC, store ASC, channel ASC
            LIMIT {10 + (i % 3) * 5}
            """
        )
    for i in range(10):
        selects.append(
            """
            SELECT ca.channel AS channel, COUNT(*) AS clicks, SUM(cl.duration_ms) AS total_ms
            FROM clickstream cl
            INNER JOIN stores st ON cl.store_id = st.id
            INNER JOIN campaigns ca ON cl.campaign_id = ca.id
            GROUP BY ca.channel
            ORDER BY total_ms DESC, channel ASC
            LIMIT 10
            """
        )
    for i in range(10):
        selects.append(
            """
            SELECT cl.click_id AS cid, st.store_name AS store, ca.camp_name AS campaign,
                   cl.page AS page, cl.duration_ms AS dur
            FROM clickstream cl
            INNER JOIN stores st ON cl.store_id = st.id
            INNER JOIN campaigns ca ON cl.campaign_id = ca.id
            WHERE cl.page = 'checkout' AND cl.duration_ms > 4500
            ORDER BY dur DESC, cid ASC
            LIMIT 25
            """
        )
    for i in range(10):
        selects.append(
            """
            SELECT cl.click_id AS cid, st.store_name AS store, cl.duration_ms AS dur
            FROM clickstream cl
            INNER JOIN stores st ON cl.store_id = st.id
            INNER JOIN campaigns ca ON cl.campaign_id = ca.id
            WHERE cl.page = 'checkout' AND cl.duration_ms >= 4800
            ORDER BY cid ASC
            LIMIT 25
            """
        )

    # 2. Append-only audit_events analytics (30 queries)
    for i in range(15):
        selects.append(
            """
            SELECT r.region_name AS region, ae.action AS action,
                   COUNT(*) AS cnt, MAX(ae.severity) AS max_sev
            FROM audit_events ae
            INNER JOIN regions r ON ae.region_id = r.id
            GROUP BY r.region_name, ae.action
            ORDER BY cnt DESC, region ASC, action ASC
            LIMIT 20
            """
        )
    for i in range(15):
        selects.append(
            """
            SELECT ae.audit_id AS aid, r.region_name AS region, ae.action AS action, ae.severity AS sev
            FROM audit_events ae
            INNER JOIN regions r ON ae.region_id = r.id
            WHERE ae.action = 'login_fail' AND ae.severity >= 4
            ORDER BY aid DESC
            LIMIT 25
            """
        )

    # 3. Mutable 6-join orders OLTP & reporting (100 queries — uses retract streamJoin + upsertAgg!)
    for i in range(25):
        selects.append(
            """
            SELECT c.tier AS tier, cat.cat_name AS category,
                   COUNT(*) AS orders_cnt, SUM(o.amount) AS revenue
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            INNER JOIN regions r ON c.region_id = r.id
            INNER JOIN products p ON o.product_id = p.id
            INNER JOIN categories cat ON p.category_id = cat.id
            INNER JOIN stores st ON o.store_id = st.id
            INNER JOIN campaigns ca ON o.campaign_id = ca.id
            WHERE o.status IN ('paid', 'pending')
            GROUP BY c.tier, cat.cat_name
            ORDER BY revenue DESC, tier ASC, category ASC
            LIMIT 20
            """
        )
    for i in range(25):
        selects.append(
            """
            SELECT c.tier AS tier, cat.cat_name AS category,
                   SUM(o.qty) AS total_qty, SUM(o.amount) AS revenue
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            INNER JOIN regions r ON c.region_id = r.id
            INNER JOIN products p ON o.product_id = p.id
            INNER JOIN categories cat ON p.category_id = cat.id
            INNER JOIN stores st ON o.store_id = st.id
            INNER JOIN campaigns ca ON o.campaign_id = ca.id
            WHERE o.status IN ('paid', 'pending')
            GROUP BY c.tier, cat.cat_name
            ORDER BY total_qty DESC, tier ASC, category ASC
            LIMIT 20
            """
        )
    for i in range(25):
        selects.append(
            """
            SELECT o.order_id AS oid, c.name AS customer, c.tier AS tier,
                   r.region_name AS region, p.sku AS sku, cat.cat_name AS category,
                   ca.channel AS channel, o.status AS status, o.amount AS amount
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            INNER JOIN regions r ON c.region_id = r.id
            INNER JOIN products p ON o.product_id = p.id
            INNER JOIN categories cat ON p.category_id = cat.id
            INNER JOIN stores st ON o.store_id = st.id
            INNER JOIN campaigns ca ON o.campaign_id = ca.id
            WHERE o.amount BETWEEN 920 AND 1050 AND o.status = 'paid'
            ORDER BY amount DESC, oid ASC
            LIMIT 30
            """
        )
    for i in range(25):
        selects.append(
            """
            SELECT o.order_id AS oid, c.name AS customer, p.sku AS sku,
                   CASE WHEN o.amount >= 980 THEN 'whale' ELSE 'high' END AS bucket,
                   o.amount AS amount
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            INNER JOIN regions r ON c.region_id = r.id
            INNER JOIN products p ON o.product_id = p.id
            INNER JOIN categories cat ON p.category_id = cat.id
            INNER JOIN stores st ON o.store_id = st.id
            INNER JOIN campaigns ca ON o.campaign_id = ca.id
            WHERE o.amount BETWEEN 920 AND 1050 AND o.status = 'paid' AND c.tier = 'vip'
            ORDER BY amount DESC, oid ASC
            LIMIT 30
            """
        )

    # 4. Mutable CTE + LEFT JOIN + LIKE + COALESCE queries (40 queries)
    for i in range(20):
        selects.append(
            """
            WITH active_orders AS (
                SELECT order_id, customer_id, product_id, amount, status
                FROM orders
                WHERE status = 'paid' AND amount > 900
            )
            SELECT ao.order_id AS oid, c.name AS customer, p.sku AS sku,
                   COALESCE(c.tier, 'unknown') AS tier, ao.amount AS amount
            FROM active_orders ao
            INNER JOIN customers c ON ao.customer_id = c.id
            INNER JOIN products p ON ao.product_id = p.id
            ORDER BY amount DESC, oid ASC
            LIMIT 25
            """
        )
    for i in range(20):
        selects.append(
            """
            SELECT inv.id AS inv_id, p.sku AS sku, cat.cat_name AS category,
                   st.store_name AS store, inv.stock AS stock, p.unit_price AS price
            FROM inventory inv
            INNER JOIN products p ON inv.product_id = p.id
            INNER JOIN categories cat ON p.category_id = cat.id
            LEFT JOIN stores st ON inv.store_id = st.id
            WHERE p.sku LIKE 'SKU-1%' AND inv.stock < 200
            ORDER BY stock ASC, inv_id ASC
            LIMIT 25
            """
        )

    # 5. Mutable customer & product summary aggregations (40 queries)
    for i in range(20):
        selects.append(
            """
            SELECT r.region_name AS region, c.tier AS tier, COUNT(*) AS cust_cnt
            FROM customers c
            INNER JOIN regions r ON c.region_id = r.id
            GROUP BY r.region_name, c.tier
            ORDER BY cust_cnt DESC, region ASC, tier ASC
            LIMIT 20
            """
        )
    for i in range(20):
        selects.append(
            """
            SELECT cat.cat_name AS category, COUNT(*) AS prod_cnt,
                   SUM(p.unit_price) AS sum_price, MAX(p.unit_price) AS max_price
            FROM products p
            INNER JOIN categories cat ON p.category_id = cat.id
            GROUP BY cat.cat_name
            ORDER BY sum_price DESC, category ASC
            LIMIT 20
            """
        )

    # 6. Intentionally unsupported queries (5 queries → graceful passthrough!)
    selects.extend([
        "SELECT order_id, amount, ROW_NUMBER() OVER (PARTITION BY status ORDER BY amount DESC, order_id ASC) AS rn FROM orders ORDER BY order_id ASC LIMIT 10",
        "SELECT status, COUNT(*) AS c FROM orders GROUP BY status HAVING COUNT(*) > 100 ORDER BY c DESC, status ASC",
        "SELECT id, name FROM customers WHERE id <= 5 UNION ALL SELECT id, sku FROM products WHERE id <= 5",
        "SELECT COUNT(DISTINCT customer_id) AS uniq_custs FROM orders",
        "SELECT order_id, SUM(amount) OVER (ORDER BY order_id) AS running_total FROM orders WHERE order_id <= 10 ORDER BY order_id ASC",
    ])

    return ddl_sql + "\n" + load_sql, mutations_sql, selects


def main() -> None:
    parser = argparse.ArgumentParser(description="250+ Query Full-DML PostgreSQL Workload Benchmark")
    parser.add_argument("--orders", type=int, default=200_000)
    parser.add_argument("--clicks", type=int, default=400_000)
    parser.add_argument("--customers", type=int, default=20_000)
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()

    ddl_load_sql, mutations_sql, select_queries = build_workload_sql(
        args.orders, args.clicks, args.customers
    )
    full_workload_script = (
        ddl_load_sql
        + "\n"
        + mutations_sql
        + "\n"
        + "\n".join(q.strip().rstrip(";") + ";" for q in select_queries)
    )

    print(f"=== Step 1: Analyzing & Compiling Full PostgreSQL Workload ({len(select_queries)} SELECTs + DDL + INSERT/UPSERT/UPDATE/DELETE) ===")
    res = compile_full_workload(
        [full_workload_script],
        sink_prefix="mat_fw_",
        tumble_window_ms=60000,
        pg_database="postgres",
        pg_schema=SCHEMA,
        target="postgres",
        exact_current_state=False,  # Let append-only tables use TUMBLE+temporalJoin; mutable tables auto-use streamJoin+upsertAgg!
    )
    analysis = res["analysis"]
    comp = res["compiled"]
    stats = comp["stats"]

    print(f"  Parsed: {len(analysis['ddl_stmts'])} DDL, {len(analysis['dml_stmts'])} DML, {len(analysis['select_stmts'])} SELECT statements")
    print(f"  Compiled: {stats['compiledQueries']}/{stats['totalQueries']} queries "
          f"({stats['uniqueCompiledShapes']} unique shapes, {stats['passthroughQueries']} graceful passthrough) "
          f"in {stats['compileMs']:.1f} ms")
    print(f"  Flink DAG: {comp['dagNodes']} nodes → {comp['dagSinks']} coalesced sinks, {len(comp['flinkSourceDDLs'])} postgres-cdc sources\n")

    print("Inferred Table Mutation Profiles:")
    for name, p in analysis["profiles"].items():
        print(f"  {name:<15} INS={p.inserts:<2} UPS={p.upserts:<2} UPD={p.updates:<2} DEL={p.deletes:<2} READ={p.reads:<4} → {p.inferred_kind:<14} | {p.flink_strategy}")

    print("\nGenerated Coalesced Flink Sinks:")
    for s in comp["sinkSummaries"]:
        print(f"  {s['tableName']:<12} op={s['rootOp']:<10} mode={s['changelog']:<10} pk={s['primaryKey']} ({s['numCols']} cols)")

    with tempfile.TemporaryDirectory() as tmp:
        write_workload_artifacts(res, Path(tmp))
        assert (Path(tmp) / "flink_pipeline.sql").exists()
        assert (Path(tmp) / "pg_sinks.sql").exists()
        assert (Path(tmp) / "pg_rewritten.sql").exists()
        assert (Path(tmp) / "workload_report.json").exists()

    print(f"\n=== Step 2: Live PostgreSQL Setup ({args.orders:,} orders, {args.clicks:,} clicks, {args.customers:,} customers) ===")
    psql_exec(f"DROP SCHEMA IF EXISTS {SCHEMA} CASCADE; CREATE SCHEMA {SCHEMA};")
    psql_exec(ddl_load_sql + "\nANALYZE;")

    print("Materializing Flink sinks + auto-indexes into PostgreSQL (Phase 1: Initial State)...")
    apply_sinks_to_postgres(comp, database="postgres", schema=SCHEMA)

    # Deduplicate unique (orig, rewritten) pairs for verification & timing
    unique_pairs: list[tuple[int, str, str]] = []
    seen_orig: dict[str, int] = {}
    pair_weights: list[int] = []
    for idx, (orig, rew) in enumerate(zip(select_queries, comp["residualQueries"])):
        key = orig.strip()
        if key not in seen_orig:
            seen_orig[key] = len(unique_pairs)
            unique_pairs.append((idx + 1, orig, rew))
            pair_weights.append(1)
        else:
            pair_weights[seen_orig[key]] += 1

    print(f"Verifying 100% row-for-row exactness across all {len(unique_pairs)} unique query shapes (covering {len(select_queries)} total queries) BEFORE DML mutations...")
    for qnum, orig, rew in unique_pairs:
        base_out = psql_exec(orig, fetch=True)
        mat_out = psql_exec(rew, fetch=True)
        if base_out != mat_out:
            print(f"MISMATCH BEFORE MUTATIONS on query #{qnum}!")
            print("ORIG:", orig[:200])
            print("REW :", rew[:200])
            sys.exit(1)
    print("  ✓ Phase 1 (Initial Load): ALL 255 queries 100% EXACT!")

    print("\n=== Step 3: Applying Live INSERT / UPSERT / UPDATE / DELETE Mutations & Re-Verifying ===")
    psql_exec(mutations_sql + "\nANALYZE;")
    # Re-sync materialized sinks (simulating Flink CDC applying -U/+U/-D/+I changelog updates)
    apply_sinks_to_postgres(comp, database="postgres", schema=SCHEMA)

    print("Verifying 100% row-for-row exactness AFTER INSERT/UPSERT/UPDATE/DELETE mutations & measuring EXPLAIN ANALYZE...")
    print(f"\n{'Shape':<12} | {'Copies':>6} | {'Base (ms)':>10} | {'Mat (ms)':>9} | {'Speedup':>8} | {'Exact?':>6}")
    print("-" * 68)
    total_base_weighted = 0.0
    total_mat_weighted = 0.0
    for (qnum, orig, rew), weight in zip(unique_pairs, pair_weights):
        base_out, base_ms = explain_time_ms(orig, runs=args.runs)
        mat_out, mat_ms = explain_time_ms(rew, runs=args.runs)
        if base_out != mat_out:
            print(f"MISMATCH AFTER MUTATIONS on query #{qnum}!")
            print("ORIG:", orig[:200])
            print("REW :", rew[:200])
            sys.exit(1)
        is_pass = orig.strip() == rew.strip()
        tag = f"Q#{qnum}" + (" (pass)" if is_pass else "")
        sp = base_ms / mat_ms if mat_ms > 0 else 1.0
        total_base_weighted += base_ms * weight
        total_mat_weighted += mat_ms * weight
        print(f"{tag:<12} | {weight:6d} | {base_ms:10.2f} | {mat_ms:9.2f} | {sp:7.2f}x | {'YES':>6}")

    print("-" * 68)
    print(
        f"{'TOTAL (255Q)':<12} | {sum(pair_weights):6d} | "
        f"{total_base_weighted:10.2f} | {total_mat_weighted:9.2f} | "
        f"{total_base_weighted / total_mat_weighted:7.2f}x | {'ALL OK':>6}"
    )

    psql_exec(f"DROP SCHEMA IF EXISTS {SCHEMA} CASCADE;")


if __name__ == "__main__":
    main()
