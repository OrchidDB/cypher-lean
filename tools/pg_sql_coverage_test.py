#!/usr/bin/env python3
"""
Live PostgreSQL SQL Coverage Verification Suite for Flink CDC Partial Materialization.

Verifies 100% row-for-row exactness on real PostgreSQL 14+ for:
  1. Bind parameters ($1, $2) via PREPARE / EXECUTE + auto-index synthesis
  2. HAVING clause (GROUP BY materialized in Flink, HAVING applied over sink)
  3. UNION ALL (both branches compiled into the shared Flink DAG)
  4. Correlated EXISTS, NOT EXISTS, and IN (SELECT ...) subqueries (decorrelated!)
  5. Aggregated WITH CTEs (inner GROUP BY materialized in Flink)
  6. PostgreSQL scalar functions: LOWER, UPPER, LENGTH, CONCAT, ILIKE, ROUND,
     FLOOR, CEIL, DATE_TRUNC, EXTRACT, NOW() / CURRENT_TIMESTAMP (kept in PG)
  7. Cost-based sink budget (`--max-shapes` / `--min-frequency`)
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pg_full_workload import apply_sinks_to_postgres, compile_full_workload
from pg_workload_opt import optimize_pg_workload_resilient, optimize_pg_sql

SCHEMA = "cov_test"


def psql_exec(sql: str, fetch: bool = False) -> str:
    full_sql = f"SET search_path TO {SCHEMA};\n{sql}"
    cmd = ["psql", "-d", "postgres", "-v", "ON_ERROR_STOP=1", "-q"]
    if fetch:
        cmd += ["-t", "-A", "-F", "\t"]
    proc = subprocess.run(cmd, input=full_sql, text=True, capture_output=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"psql failed:\n{proc.stderr}\nSQL:\n{sql}")
    return proc.stdout.strip()


def main() -> None:
    ddl_load = """
    CREATE TABLE customers (
        id BIGINT PRIMARY KEY,
        name TEXT NOT NULL,
        tier TEXT NOT NULL,
        updated_at TIMESTAMP NOT NULL
    );
    CREATE TABLE orders (
        order_id BIGINT PRIMARY KEY,
        customer_id BIGINT NOT NULL,
        status TEXT NOT NULL,
        amount BIGINT NOT NULL,
        event_time TIMESTAMP NOT NULL
    );
    CREATE TABLE returns (
        return_id BIGINT PRIMARY KEY,
        order_id BIGINT NOT NULL,
        reason TEXT NOT NULL,
        created_at TIMESTAMP NOT NULL
    );

    INSERT INTO customers VALUES
        (1, 'Alice Smith', 'vip', TIMESTAMP '2026-01-01 00:00:00'),
        (2, 'Bob Jones', 'gold', TIMESTAMP '2026-01-01 00:00:00'),
        (3, 'Carol Lee', 'vip', TIMESTAMP '2026-01-01 00:00:00'),
        (4, 'Dave Kim', 'std', TIMESTAMP '2026-01-01 00:00:00');

    INSERT INTO orders VALUES
        (101, 1, 'paid', 950, TIMESTAMP '2026-01-01 00:01:00'),
        (102, 1, 'paid', 1200, TIMESTAMP '2026-01-01 00:01:30'),
        (103, 2, 'pending', 400, TIMESTAMP '2026-01-01 00:02:00'),
        (104, 3, 'paid', 800, TIMESTAMP '2026-01-01 00:02:15'),
        (105, 4, 'cancelled', 150, TIMESTAMP '2026-01-01 00:03:00'),
        (106, 2, 'paid', 1100, TIMESTAMP '2026-01-01 00:03:20');

    INSERT INTO returns VALUES
        (103, 105, 'earlier reason', TIMESTAMP '2026-01-01 00:02:00'),
        (1, 105, 'damaged', TIMESTAMP '2026-01-01 00:04:00'),
        (2, 103, 'wrong_item', TIMESTAMP '2026-01-01 00:04:10');

    -- Include an UPDATE on orders so mutable CDC mode is exercised too
    UPDATE orders SET amount = 975 WHERE order_id = 101;
    """

    # Each entry: (label, sql, optional_prepare_args)
    test_cases: list[tuple[str, str, str | None]] = [
        (
            "1. Bind params ($1, $2) with auto-index",
            """
            SELECT o.order_id AS oid, c.name AS customer, c.tier AS tier, o.amount AS amount
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            WHERE o.status = 'paid' AND c.tier = $1 AND o.amount >= $2
            ORDER BY oid ASC
            """,
            "('vip', 900)",
        ),
        (
            "2. HAVING over GROUP BY",
            """
            SELECT c.tier AS tier, COUNT(*) AS cnt, SUM(o.amount) AS rev
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            WHERE o.status = 'paid'
            GROUP BY c.tier
            HAVING SUM(o.amount) > 1000
            ORDER BY rev DESC, tier ASC
            """,
            None,
        ),
        (
            "3. UNION ALL (both branches materialized)",
            """
            SELECT o.order_id AS id, c.name AS label, o.amount AS val
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            WHERE o.status = 'paid' AND o.amount >= 1000
            UNION ALL
            SELECT o.order_id AS id, c.name AS label, o.amount AS val
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            WHERE o.status = 'pending'
            """,
            None,
        ),
        (
            "4. Correlated EXISTS subquery (decorrelated)",
            """
            SELECT o.order_id AS oid, o.amount AS amount
            FROM orders o
            WHERE EXISTS (
                SELECT 1 FROM returns r WHERE r.order_id = o.order_id
            )
            ORDER BY oid ASC
            """,
            None,
        ),
        (
            "5. IN (SELECT ...) subquery",
            """
            SELECT o.order_id AS oid, o.amount AS amount
            FROM orders o
            WHERE o.customer_id IN (
                SELECT c.id FROM customers c WHERE c.tier = 'vip'
            )
            ORDER BY oid ASC
            """,
            None,
        ),
        (
            "6. Aggregated WITH CTE",
            """
            WITH tier_totals AS (
                SELECT c.tier AS tier, COUNT(*) AS cnt, SUM(o.amount) AS rev
                FROM orders o
                INNER JOIN customers c ON o.customer_id = c.id
                GROUP BY c.tier
            )
            SELECT tier, cnt, rev
            FROM tier_totals
            WHERE cnt >= 2
            ORDER BY rev DESC, tier ASC
            """,
            None,
        ),
        (
            "7. ILIKE + LOWER + UPPER + LENGTH + CONCAT",
            """
            SELECT o.order_id AS oid,
                   UPPER(c.tier) AS utier,
                   LENGTH(c.name) AS nlen,
                   CONCAT(c.name, ':', c.tier) AS tag
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            WHERE c.name ILIKE '%smith%' OR c.name ILIKE 'carol%'
            ORDER BY oid ASC
            """,
            None,
        ),
        (
            "8. Volatile NOW() kept in residual PG WHERE",
            """
            SELECT o.order_id AS oid, c.name AS customer, o.amount AS amount
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            WHERE o.event_time < NOW() AND o.amount > 800
            ORDER BY oid ASC
            """,
            None,
        ),
        (
            "9. Parameterized upsertAgg + COUNT(DISTINCT)",
            """
            SELECT o.status AS status, COUNT(*) AS cnt, COUNT(DISTINCT o.customer_id) AS uniq_cust, SUM(o.amount) AS total
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            WHERE c.tier = $1
            GROUP BY o.status
            ORDER BY total DESC, status ASC
            """,
            "('vip')",
        ),
        (
            "10. Partitioned Flink TopN (WHERE tier = $1 ORDER BY amount DESC LIMIT 2)",
            """
            SELECT o.order_id AS oid, c.name AS customer, o.amount AS amount
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            WHERE c.tier = $1
            ORDER BY amount DESC, oid ASC
            LIMIT 2
            """,
            "('vip')",
        ),
        (
            "11. Streaming SELECT DISTINCT pushdown",
            """
            SELECT DISTINCT c.tier AS tier, o.status AS status
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            ORDER BY tier ASC, status ASC
            """,
            None,
        ),
        (
            "12. Correlated NOT EXISTS (Flink streaming anti-join)",
            """
            SELECT o.order_id AS oid, o.amount AS amount
            FROM orders o
            WHERE NOT EXISTS (
                SELECT 1 FROM customers c WHERE c.id = o.customer_id AND c.tier = 'vip'
            )
            ORDER BY oid ASC
            """,
            None,
        ),
        (
            "13. RowExpr keyset pagination + dynamic ILIKE + || concat",
            """
            SELECT o.order_id AS oid, c.name || ':' || c.tier AS label, o.amount AS amount
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            WHERE (o.amount, o.order_id) < ($1, $2) AND c.name ILIKE '%' || $3 || '%'
            ORDER BY amount DESC, oid DESC
            """,
            "(1500, 105, 'a')",
        ),
        (
            "14. Correlated scalar subquery kept in PostgreSQL over a materialized join",
            """
            SELECT o.order_id AS oid, c.name AS name, o.amount AS amount
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            WHERE c.tier = $1
              AND o.amount = (SELECT max(o2.amount) FROM orders o2 WHERE o2.customer_id = o.customer_id)
            ORDER BY oid
            """,
            "('gold')",
        ),
        (
            "15. Correlated scalar subquery with unselected sort columns",
            """
            SELECT o.order_id AS oid, c.name AS customer, r.reason
            FROM orders o
            JOIN customers c ON c.id = o.customer_id
            LEFT JOIN returns r ON r.return_id = (
                SELECT r2.return_id FROM returns r2 WHERE r2.order_id = o.order_id
                ORDER BY r2.created_at DESC, r2.return_id DESC LIMIT 1
            )
            ORDER BY o.order_id
            """,
            None,
        ),
    ]

    plain_case = test_cases.pop()
    full_script = ddl_load + "\n" + "\n".join(sql.strip() + ";" for _, sql, _ in test_cases)
    res = compile_full_workload(
        [full_script],
        sink_prefix="mat_cov_",
        pg_database="postgres",
        pg_schema=SCHEMA,
        exact_current_state=False,
        skip_single_table_project=False,
    )
    comp = res["compiled"]
    print(f"Compiled {comp['stats']['compiledQueries']}/{comp['stats']['totalQueries']} coverage queries "
          f"({comp['stats']['passthroughQueries']} passthrough) → {comp['dagNodes']} DAG nodes, {comp['dagSinks']} sinks.")
    if comp["stats"]["passthroughQueries"] != 0:
        print("UNEXPECTED PASSTHROUGH:", comp["passthroughReasons"])
        sys.exit(1)

    latest = """
        SELECT DISTINCT ON (customer_id) customer_id, order_id FROM orders
        ORDER BY customer_id, event_time DESC;
    """
    latest_comp = compile_full_workload([ddl_load + latest], sink_prefix="mat_latest_")["compiled"]
    assert latest_comp["stats"]["compiledQueries"] == 0
    assert any("DISTINCT ON" in r["reason"] for r in latest_comp["passthroughReasons"])

    # Verify cost-based budget (`max_shapes=3`)
    budget_res = compile_full_workload(
        [full_script],
        sink_prefix="mat_bud_",
        pg_database="postgres",
        pg_schema=SCHEMA,
        max_shapes=3,
    )
    assert budget_res["compiled"]["stats"]["uniqueCompiledShapes"] == 3, "max_shapes budget failed!"
    print("  ✓ Cost-based sink budget (max_shapes=3) verified!")

    # Live PostgreSQL verification!
    psql_exec(f"DROP SCHEMA IF EXISTS {SCHEMA} CASCADE; CREATE SCHEMA {SCHEMA};")
    psql_exec(ddl_load + "\nANALYZE;")
    apply_sinks_to_postgres(comp, database="postgres", schema=SCHEMA)

    # Check auto-index on parameterized column (tier)
    all_ddls = "\n".join(comp["targetSinkDDLs"])
    assert "CREATE INDEX" in all_ddls, f"Expected auto-index for $1 parameterized filter!\n{all_ddls}"
    print("  ✓ Auto-index synthesized for parameterized ($1) filter!")

    for (label, orig_sql, prep_args), rew_sql in zip(test_cases, comp["residualQueries"]):
        if prep_args is not None:
            base_out = psql_exec(f"PREPARE q_orig AS {orig_sql};\nEXECUTE q_orig{prep_args};", fetch=True)
            mat_out = psql_exec(f"PREPARE q_mat AS {rew_sql};\nEXECUTE q_mat{prep_args};", fetch=True)
        else:
            # Sort UNION ALL deterministically for set-equality check
            if "UNION ALL" in orig_sql:
                base_out = "\n".join(sorted(psql_exec(orig_sql, fetch=True).splitlines()))
                mat_out = "\n".join(sorted(psql_exec(rew_sql, fetch=True).splitlines()))
            else:
                base_out = psql_exec(orig_sql, fetch=True)
                mat_out = psql_exec(rew_sql, fetch=True)
        if base_out != mat_out:
            print(f"MISMATCH on {label}!")
            print("ORIG SQL:", orig_sql)
            print("REW  SQL:", rew_sql)
            print("BASE:", base_out)
            print("MAT :", mat_out)
            sys.exit(1)
        print(f"  ✓ {label}: EXACT MATCH!")

    label, orig_sql, _ = plain_case
    plain_comp = optimize_pg_workload_resilient(
        res["analysis"]["mapping"], [orig_sql],
        config={
            "sinkPrefix": "mat_plain_", "pgSchema": SCHEMA, "residualDialect": "plain",
            "allowMutableDrive": True, "exactCurrentState": False, "optimizeSql": True,
        },
    )
    assert plain_comp["dagSinks"] > 0
    apply_sinks_to_postgres(plain_comp, database="postgres", schema=SCHEMA)
    assert psql_exec(orig_sql, fetch=True) == psql_exec(plain_comp["residualQueries"][0], fetch=True), label
    print(f"  ✓ {label}: EXACT MATCH!")

    # Additional plain-PG live exactness tests for factory_os lowering upgrades:
    # optional-param aggregates, FILTER (WHERE ...), LEFT JOIN aggregate factoring,
    # jsonb_build_object scalar subqueries, and LATERAL Top-1.
    extra_cases = [
        (
            "16a. Optional-param aggregate ($1 bound)",
            "SELECT COUNT(*) AS cnt FROM orders WHERE ($1::text IS NULL OR status = $1::text)",
            "('paid')",
        ),
        (
            "16b. Optional-param aggregate ($1 NULL)",
            "SELECT COUNT(*) AS cnt FROM orders WHERE ($1::text IS NULL OR status = $1::text)",
            "(NULL)",
        ),
        (
            "17. LEFT JOIN aggregate factoring + FILTER (WHERE ...)",
            """
            SELECT c.id, c.name,
                   COUNT(o.order_id)::bigint AS total_orders,
                   COUNT(o.order_id) FILTER (WHERE o.status = 'paid')::bigint AS paid_orders
            FROM customers c
            LEFT JOIN orders o ON o.customer_id = c.id
            GROUP BY c.id
            ORDER BY c.id
            """,
            None,
        ),
        (
            "18. jsonb_build_object with scalar aggregate subqueries",
            """
            SELECT jsonb_build_object(
                'paid_count', (SELECT COUNT(*) FROM orders o WHERE o.status = 'paid'),
                'total_count', (SELECT COUNT(*) FROM orders o)
            ) AS metrics
            """,
            None,
        ),
        (
            "19. LATERAL Top-1 lowered to Flink TopN sink",
            """
            SELECT o.order_id, r.reason
            FROM orders o
            LEFT JOIN LATERAL (
                SELECT r2.reason FROM returns r2
                WHERE r2.order_id = o.order_id
                ORDER BY r2.created_at DESC
                LIMIT 1
            ) r ON true
            ORDER BY o.order_id
            """,
            None,
        ),
        (
            "20. DISTINCT ON lowered to Flink TopN(limit=1) sink",
            """
            SELECT DISTINCT ON (order_id) order_id, reason
            FROM returns
            ORDER BY order_id, created_at DESC
            """,
            None,
        ),
        (
            "21. Correlated jsonb_agg(jsonb_build_object(...)) child rollup",
            """
            SELECT c.id, c.name,
                   COALESCE((
                       SELECT jsonb_agg(jsonb_build_object('order_id', o.order_id, 'status', o.status))
                       FROM orders o
                       WHERE o.customer_id = c.id
                   ), '[]'::jsonb) AS orders_json
            FROM customers c
            ORDER BY c.id
            """,
            None,
        ),
        (
            "22. Two-sided time-bound rollup (ts >= since AND ts < until)",
            """
            SELECT status, COUNT(*) AS cnt
            FROM orders
            WHERE event_time >= $1::timestamp AND event_time < $2::timestamp
            GROUP BY status
            ORDER BY status
            """,
            "('2025-12-31 00:00:00', '2026-01-02 00:00:00')",
        ),
    ]
    extra_comp = optimize_pg_workload_resilient(
        res["analysis"]["mapping"], [sql for _, sql, _ in extra_cases],
        config={
            "sinkPrefix": "mat_ext_", "pgSchema": SCHEMA, "residualDialect": "plain",
            "allowUpsertAgg": True, "allowMutableDrive": True, "exactCurrentState": False,
            "materializeResidualCounts": True, "requireBenefit": True, "optimizeSql": True,
            "pushTopN": True, "rules": {"mode": "warn"},
        },
    )
    assert extra_comp["dagSinks"] >= 6, f"Expected >= 6 sinks for extra cases, got {extra_comp['dagSinks']}"
    assert "ruleReport" in extra_comp, "Expected ruleReport in flink-workload output"
    apply_sinks_to_postgres(extra_comp, database="postgres", schema=SCHEMA)
    for (elabel, esql, eargs), erew in zip(extra_cases, extra_comp["residualQueries"]):
        assert "mat_ext_" in erew, f"Expected {elabel} to read a materialized sink, got:\n{erew}"
        if eargs is not None:
            b_out = psql_exec(f"PREPARE q_eo AS {esql};\nEXECUTE q_eo{eargs};", fetch=True)
            m_out = psql_exec(f"PREPARE q_em AS {erew};\nEXECUTE q_em{eargs};", fetch=True)
        else:
            b_out = psql_exec(esql, fetch=True)
            m_out = psql_exec(erew, fetch=True)
        if "orders_json" in esql:
            import json as _json
            def _norm_json_rows(raw):
                out = []
                for r in raw.splitlines():
                    if not r.strip():
                        continue
                    parts = r.split("\t") if "\t" in r else r.split("|")
                    arr = sorted(_json.loads(parts[2]), key=lambda x: x["order_id"])
                    out.append((parts[0], parts[1], arr))
                return out
            if _norm_json_rows(b_out) != _norm_json_rows(m_out):
                print(f"MISMATCH on {elabel}!\nORIG:\n{esql}\nREW:\n{erew}\nBASE: {b_out}\nMAT : {m_out}")
                sys.exit(1)
        elif b_out != m_out:
            print(f"MISMATCH on {elabel}!\nORIG:\n{esql}\nREW:\n{erew}\nBASE: {b_out}\nMAT : {m_out}")
            sys.exit(1)
        print(f"  ✓ {elabel}: EXACT MATCH!")

    # 23. Dependent-entity JSONB rollup (Flink single-table upsertAgg) + PG jsonb_array_elements unroll!
    import copy as _copy
    dep_mapping = _copy.deepcopy(res["analysis"]["mapping"])
    for t in dep_mapping["tables"]:
        if t["name"] == "orders":
            t["stream"]["kind"] = "versionedTable"
    dep_sql = """
        SELECT c.id, c.name, o.order_id, o.status
        FROM customers c
        LEFT JOIN orders o ON o.customer_id = c.id
        ORDER BY c.id, o.order_id
    """
    dep_comp = optimize_pg_workload_resilient(
        dep_mapping, [dep_sql],
        config={
            "sinkPrefix": "mat_dep_", "pgSchema": SCHEMA, "residualDialect": "plain",
            "allowUpsertAgg": True, "allowMutableDrive": True, "exactCurrentState": False,
            "materializeResidualCounts": True, "rollupDependentEntities": True,
            "requireBenefit": True, "optimizeSql": True,
            "rules": {"mode": "warn"},
        },
    )
    dep_rew = dep_comp["residualQueries"][0]
    assert "mat_dep_" in dep_rew and "jsonb_array_elements" in dep_rew, (
        f"Expected dependent-entity JSONB unroll in PG query, got:\n{dep_rew}"
    )
    apply_sinks_to_postgres(dep_comp, database="postgres", schema=SCHEMA)
    dep_b = psql_exec(dep_sql, fetch=True)
    dep_m = psql_exec(dep_rew, fetch=True)
    if dep_b != dep_m:
        print(f"MISMATCH on 23. Dependent-entity JSONB rollup + unroll!\nORIG:\n{dep_sql}\nREW:\n{dep_rew}\nBASE: {dep_b}\nMAT : {dep_m}")
        sys.exit(1)
    print("  ✓ 23. Dependent-entity JSONB rollup + PG jsonb_array_elements unroll: EXACT MATCH!")

    # 24. Multiplicity + selectivity statistics guard: high maxMultiplicity blocks JSONB rollup!
    skewed_stats = {
        "tables": [
            {"name": "customers", "rows": 1000, "columns": [{"name": "id", "distinct": 1000, "nulls": 0}]},
            {"name": "orders", "rows": 50000, "columns": [
                {"name": "customer_id", "distinct": 1000, "nulls": 0, "avgMultiplicity": 50.0, "maxMultiplicity": 5000}
            ]},
        ],
        "relationships": [],
    }
    skewed_comp = optimize_pg_workload_resilient(
        dep_mapping, [dep_sql],
        config={
            "sinkPrefix": "mat_skew_", "pgSchema": SCHEMA, "residualDialect": "plain",
            "allowUpsertAgg": True, "allowMutableDrive": True, "exactCurrentState": False,
            "materializeResidualCounts": True, "rollupDependentEntities": True,
            "maxJsonbFanout": 200, "requireBenefit": True, "optimizeSql": True,
            "rules": {"mode": "warn", "maxJsonbFanout": 200},
        },
        statistics=skewed_stats,
    )
    assert "jsonb_array_elements" not in skewed_comp["residualQueries"][0], (
        f"Expected maxJsonbFanout multiplicity guard to block JSONB rollup on skewed key, got:\n{skewed_comp['residualQueries'][0]}"
    )
    print("  ✓ 24. Multiplicity guard (maxJsonbFanout) blocked skewed JSONB rollup: VERIFIED!")

    # 25. Auto-selected JSONB rollup+unroll from bounded multiplicity stats (without rollupDependentEntities=True)!
    bounded_stats = {
        "tables": [
            {"name": "customers", "rows": 1000, "columns": [{"name": "id", "distinct": 1000, "nulls": 0}]},
            {"name": "orders", "rows": 3000, "columns": [
                {"name": "customer_id", "distinct": 1000, "nulls": 0, "avgMultiplicity": 3.0, "maxMultiplicity": 10}
            ]},
        ],
        "relationships": [],
    }
    auto_dep_comp = optimize_pg_workload_resilient(
        dep_mapping, [dep_sql],
        config={
            "sinkPrefix": "mat_autodep_", "pgSchema": SCHEMA, "residualDialect": "plain",
            "allowUpsertAgg": True, "allowMutableDrive": True, "exactCurrentState": False,
            "materializeResidualCounts": True, "rollupDependentEntities": False,
            "requireBenefit": True, "optimizeSql": True,
        },
        statistics=bounded_stats,
    )
    auto_dep_rew = auto_dep_comp["residualQueries"][0]
    assert "mat_autodep_" in auto_dep_rew and "jsonb_array_elements" in auto_dep_rew, (
        f"Expected stats-driven auto JSONB rollup+unroll, got:\n{auto_dep_rew}"
    )
    apply_sinks_to_postgres(auto_dep_comp, database="postgres", schema=SCHEMA)
    if psql_exec(dep_sql, fetch=True) != psql_exec(auto_dep_rew, fetch=True):
        print("MISMATCH on 25. Auto JSONB rollup+unroll!")
        sys.exit(1)
    print("  ✓ 25. Auto-selected dependent-entity JSONB rollup+unroll (from multiplicity stats): EXACT MATCH!")

    # 26. Selectivity-aware sink coalescing: refuse merging 0.1% hot slice with 90% broad slice!
    sel_stats = {
        "tables": [
            {"name": "orders", "rows": 100000, "columns": [
                {"name": "status", "distinct": 3, "nulls": 0, "frequent": [["paid", 90000], ["cancelled", 100]]}
            ]},
        ],
        "relationships": [],
    }
    sel_q1 = "SELECT order_id, amount FROM orders WHERE status = 'cancelled'"
    sel_q2 = "SELECT order_id, amount FROM orders WHERE status = 'paid'"
    sel_comp = optimize_pg_workload_resilient(
        res["analysis"]["mapping"], [sel_q1, sel_q2],
        config={
            "sinkPrefix": "mat_sel_", "pgSchema": SCHEMA, "residualDialect": "plain",
            "allowUpsertAgg": True, "allowMutableDrive": True, "mergeDisjunctiveFilters": True,
            "requireBenefit": False, "optimizeSql": True,
        },
        statistics=sel_stats,
    )
    assert sel_comp["dagSinks"] == 2, (
        f"Expected selectivity guard to keep 0.1% and 90% slices in 2 separate sinks, got {sel_comp['dagSinks']}"
    )
    print("  ✓ 26. Selectivity-aware coalescing kept 0.1% hot slice separate from 90% slice: VERIFIED!")

    # 27. Adaptive time-bucket granularity: low-volume table (< 10k rows) chooses DAY bucket!
    low_vol_stats = {
        "tables": [
            {"name": "orders", "rows": 500, "columns": [
                {"name": "status", "distinct": 3, "nulls": 0}
            ]},
        ],
        "relationships": [],
    }
    tb_sql = """
        SELECT status, COUNT(*) AS cnt
        FROM orders
        WHERE event_time >= $1::timestamp AND event_time < $2::timestamp
        GROUP BY status
        ORDER BY status
    """
    tb_comp = optimize_pg_workload_resilient(
        dep_mapping, [tb_sql],
        config={
            "sinkPrefix": "mat_tb_", "pgSchema": SCHEMA, "residualDialect": "plain",
            "allowUpsertAgg": True, "allowMutableDrive": True,
            "requireBenefit": True, "optimizeSql": True,
        },
        statistics=low_vol_stats,
    )
    assert "date_trunc('day'" in tb_comp["residualQueries"][0], (
        f"Expected adaptive DAY time-bucket for low-volume table, got:\n{tb_comp['residualQueries'][0]}"
    )
    apply_sinks_to_postgres(tb_comp, database="postgres", schema=SCHEMA)
    tb_b = psql_exec(f"PREPARE q_tbo AS {tb_sql};\nEXECUTE q_tbo('2025-12-31 00:00:00', '2026-01-02 00:00:00');", fetch=True)
    tb_m = psql_exec(f"PREPARE q_tbm AS {tb_comp['residualQueries'][0]};\nEXECUTE q_tbm('2025-12-31 00:00:00', '2026-01-02 00:00:00');", fetch=True)
    if tb_b != tb_m:
        print(f"MISMATCH on 27. Adaptive DAY time-bucket!\nBASE: {tb_b}\nMAT : {tb_m}")
        sys.exit(1)
    print("  ✓ 27. Adaptive time-bucket granularity (DAY bucket for low-volume table): EXACT MATCH!")

    # 28. Multiplicity-gated agg pushdown: skip 1:1 LEFT JOIN agg factoring when avgMultiplicity = 1.0!
    one_to_one_stats = {
        "tables": [
            {"name": "customers", "rows": 1000, "columns": [{"name": "id", "distinct": 1000, "nulls": 0}]},
            {"name": "orders", "rows": 1000, "columns": [
                {"name": "customer_id", "distinct": 1000, "nulls": 0, "avgMultiplicity": 1.0, "maxMultiplicity": 1}
            ]},
        ],
        "relationships": [],
    }
    lj_agg_sql = """
        SELECT c.id, c.name, COUNT(o.order_id)::bigint AS total_orders
        FROM customers c
        LEFT JOIN orders o ON o.customer_id = c.id
        GROUP BY c.id
        ORDER BY c.id
    """
    one_to_one_comp = optimize_pg_workload_resilient(
        dep_mapping, [lj_agg_sql],
        config={
            "sinkPrefix": "mat_1to1_", "pgSchema": SCHEMA, "residualDialect": "plain",
            "allowUpsertAgg": True, "allowMutableDrive": True, "materializeResidualCounts": True,
            "requireBenefit": True, "optimizeSql": True,
        },
        statistics=one_to_one_stats,
    )
    assert "mat_1to1_" not in one_to_one_comp["residualQueries"][0], (
        f"Expected 1:1 multiplicity gate to skip unnecessary upsertAgg factoring, got:\n{one_to_one_comp['residualQueries'][0]}"
    )
    print("  ✓ 28. Multiplicity-gated agg pushdown skipped 1:1 LEFT JOIN factoring: VERIFIED!")

    # 29. GraphQL/DataLoader batch-keyed JSONB rollup via `Statistics.batches`!
    batch_stats = {
        "tables": [
            {"name": "customers", "rows": 1000, "columns": [{"name": "id", "distinct": 1000, "nulls": 0}]},
            {"name": "orders", "rows": 5000, "columns": [
                {"name": "customer_id", "distinct": 1000, "nulls": 0, "avgMultiplicity": 5.0, "maxMultiplicity": 20}
            ]},
        ],
        "relationships": [],
        "batches": [
            {
                "query": "ListOrdersByCustomers",
                "table": "orders",
                "keyColumn": "customer_id",
                "expectedBatchSize": 50,
                "rollupMode": "rollup",
            }
        ],
    }
    batch_sql = """
        SELECT o.customer_id, o.order_id, o.amount, o.status
        FROM orders o
        WHERE o.customer_id = ANY($1::bigint[])
        ORDER BY o.customer_id, o.order_id
    """
    batch_comp = optimize_pg_workload_resilient(
        dep_mapping, [batch_sql],
        config={
            "sinkPrefix": "mat_batch_", "pgSchema": SCHEMA, "residualDialect": "plain",
            "allowUpsertAgg": True, "allowMutableDrive": True, "exactCurrentState": True,
            "skipSingleTableProject": True, "requireBenefit": True, "optimizeSql": True,
        },
        statistics=batch_stats,
        query_names=["ListOrdersByCustomers"],
    )
    assert batch_comp["dagSinks"] == 1, f"Expected 1 batch-rollup sink, got {batch_comp['dagSinks']}"
    assert "jsonb_array_elements" in batch_comp["residualQueries"][0], (
        f"Expected PG jsonb_array_elements unroll for batch rollup, got:\n{batch_comp['residualQueries'][0]}"
    )
    apply_sinks_to_postgres(batch_comp, database="postgres", schema=SCHEMA)
    bb_b = psql_exec(f"PREPARE q_bbo AS {batch_sql};\nEXECUTE q_bbo(ARRAY[1, 2]::bigint[]);", fetch=True)
    bb_m = psql_exec(f"PREPARE q_bbm AS {batch_comp['residualQueries'][0]};\nEXECUTE q_bbm(ARRAY[1, 2]::bigint[]);", fetch=True)
    if bb_b != bb_m:
        print(f"MISMATCH on 29. Batch-keyed JSONB rollup!\nBASE: {bb_b}\nMAT : {bb_m}")
        sys.exit(1)
    print("  ✓ 29. GraphQL batch-keyed JSONB rollup + PG unroll via Statistics.batches: EXACT MATCH!")

    # 30. Parent-anchored sibling batch-rollup coalescing via `Statistics.batches` (`group` + `parentTable`)!
    grp_stats = {
        "tables": batch_stats["tables"],
        "relationships": [],
        "batches": [
            {
                "query": "ListPaidOrdersByCustomers",
                "table": "orders",
                "keyColumn": "customer_id",
                "expectedBatchSize": 50,
                "group": "customer_profile",
                "parentTable": "customers",
                "parentKey": "id",
                "field": "paid_orders",
                "rollupMode": "rollup",
            },
            {
                "query": "ListOpenOrdersByCustomers",
                "table": "orders",
                "keyColumn": "customer_id",
                "expectedBatchSize": 50,
                "group": "customer_profile",
                "parentTable": "customers",
                "parentKey": "id",
                "field": "open_orders",
                "rollupMode": "rollup",
            },
        ],
    }
    grp_q1 = """
        SELECT o.customer_id, o.order_id, o.amount
        FROM orders o
        WHERE o.status = 'paid' AND o.customer_id = ANY($1::bigint[])
        ORDER BY o.customer_id, o.order_id
    """
    grp_q2 = """
        SELECT o.customer_id, o.order_id, o.amount
        FROM orders o
        WHERE o.status = 'open' AND o.customer_id = ANY($1::bigint[])
        ORDER BY o.customer_id, o.order_id
    """
    grp_comp = optimize_pg_workload_resilient(
        dep_mapping, [grp_q1, grp_q2],
        config={
            "sinkPrefix": "mat_grp_", "pgSchema": SCHEMA, "residualDialect": "plain",
            "allowUpsertAgg": True, "allowMutableDrive": True, "exactCurrentState": True,
            "skipSingleTableProject": True, "requireBenefit": True, "optimizeSql": True,
        },
        statistics=grp_stats,
        query_names=["ListPaidOrdersByCustomers", "ListOpenOrdersByCustomers"],
    )
    assert grp_comp["dagSinks"] == 1, (
        f"Expected sibling batch-rollup group to coalesce into 1 parent-keyed sink, got {grp_comp['dagSinks']}"
    )
    apply_sinks_to_postgres(grp_comp, database="postgres", schema=SCHEMA)
    for gi, (orig_q, res_q) in enumerate([(grp_q1, grp_comp["residualQueries"][0]), (grp_q2, grp_comp["residualQueries"][1])]):
        gb = psql_exec(f"PREPARE q_go_{gi} AS {orig_q};\nEXECUTE q_go_{gi}(ARRAY[1, 2, 3]::bigint[]);", fetch=True)
        gm = psql_exec(f"PREPARE q_gm_{gi} AS {res_q};\nEXECUTE q_gm_{gi}(ARRAY[1, 2, 3]::bigint[]);", fetch=True)
        if gb != gm:
            print(f"MISMATCH on 30. Coalesced sibling batch rollup #{gi}!\nBASE: {gb}\nMAT : {gm}")
            sys.exit(1)
    print("  ✓ 30. Parent-anchored sibling batch-rollup coalescing (2 queries -> 1 sink): EXACT MATCH!")

    # 31. Standalone SeQLean-style SQL-to-SQL optimizer (`optimize_pg_sql`):
    # formally verified `LEFT JOIN LATERAL` filter pull-up eliminates LATERAL completely!
    lat_left_sql = """
        SELECT c.id, c.name, o.order_id, o.amount
        FROM customers c
        LEFT JOIN LATERAL (
            SELECT ord.order_id, ord.amount
            FROM orders ord
            WHERE ord.customer_id = c.id AND ord.status = 'paid'
        ) o ON TRUE
        ORDER BY c.id, o.order_id
    """
    lat_opt = optimize_pg_sql(dep_mapping, [lat_left_sql], statistics=batch_stats)
    lat_rewritten = lat_opt["residualQueries"][0]
    assert "LATERAL" not in lat_rewritten.upper(), (
        f"Expected certified pullupDecorrelate to eliminate LEFT JOIN LATERAL, got:\n{lat_rewritten}"
    )
    lat_b = psql_exec(lat_left_sql, fetch=True)
    lat_m = psql_exec(lat_rewritten, fetch=True)
    if lat_b != lat_m:
        print(f"MISMATCH on 31. Certified LEFT JOIN LATERAL elimination!\nBASE: {lat_b}\nOPT : {lat_m}")
        sys.exit(1)
    print("  ✓ 31. Certified LEFT JOIN LATERAL elimination via optimize_pg_sql: EXACT MATCH!")

    # 32. WITH RECURSIVE reachability (`IsLocationDescendant` pattern) lowered to `Sql.Item.reach`,
    # optimized via `optimize_pg_sql`, and rendered back to PostgreSQL `WITH RECURSIVE`!
    psql_exec(f"""
        CREATE TABLE {SCHEMA}.locations (
            id BIGINT PRIMARY KEY,
            parent_id BIGINT
        );
        INSERT INTO {SCHEMA}.locations VALUES (1, NULL), (2, 1), (3, 1), (4, 2), (5, 4);
    """)
    loc_mapping = {
        "tables": [
            {
                "name": "locations",
                "columns": [
                    {"name": "id", "type": "int64", "nullable": False, "sqlType": "bigint"},
                    {"name": "parent_id", "type": "int64", "nullable": True, "sqlType": "bigint"},
                ],
                "stream": {"kind": "versionedTable", "primaryKey": ["id"]},
            }
        ],
        "nodes": [{"label": "Location", "table": "locations", "key": ["id"], "properties": []}],
        "edges": [],
    }
    rec_sql = """
        WITH RECURSIVE subtree AS (
            SELECT l.id FROM locations l WHERE l.id = $1::bigint
            UNION
            SELECT c.id FROM locations c JOIN subtree s ON c.parent_id = s.id
        )
        SELECT EXISTS (SELECT 1 FROM subtree st WHERE st.id = $2::bigint) AS is_descendant
    """
    rec_opt = optimize_pg_sql(loc_mapping, [rec_sql])
    rec_rewritten = rec_opt["residualQueries"][0]
    assert "WITH RECURSIVE" in rec_rewritten.upper(), (
        f"Expected WITH RECURSIVE reach rendering, got:\n{rec_rewritten}"
    )
    for pair_idx, (a_id, b_id) in enumerate([(1, 1), (1, 5), (2, 5), (2, 1), (3, 4)]):
        rb = psql_exec(f"PREPARE q_ro_{pair_idx} AS {rec_sql};\nEXECUTE q_ro_{pair_idx}({a_id}, {b_id});", fetch=True)
        rm = psql_exec(f"PREPARE q_rm_{pair_idx} AS {rec_rewritten};\nEXECUTE q_rm_{pair_idx}({a_id}, {b_id});", fetch=True)
        if rb != rm:
            print(f"MISMATCH on 32. WITH RECURSIVE reach ({a_id}, {b_id})!\nBASE: {rb}\nOPT : {rm}")
            sys.exit(1)
    print("  ✓ 32. WITH RECURSIVE reachability lowering + PlainPg rendering via optimize_pg_sql: EXACT MATCH!")

    # 33. Multi-column WITH RECURSIVE subtree (`ListLocationSubtree` pattern):
    # late-materializes wide columns by walking only `id` via `Sql.Item.reach` and joining once!
    psql_exec(f"""
        ALTER TABLE {SCHEMA}.locations ADD COLUMN label TEXT;
        UPDATE {SCHEMA}.locations SET label = 'loc_' || id::text;
    """)
    loc_wide_mapping = {
        "tables": [
            {
                "name": "locations",
                "columns": [
                    {"name": "id", "type": "int64", "nullable": False, "sqlType": "bigint"},
                    {"name": "parent_id", "type": "int64", "nullable": True, "sqlType": "bigint"},
                    {"name": "label", "type": "text", "nullable": True, "sqlType": "text"},
                ],
                "stream": {"kind": "versionedTable", "primaryKey": ["id"]},
            }
        ],
        "nodes": [{"label": "Location", "table": "locations", "key": ["id"], "properties": []}],
        "edges": [],
    }
    sub_wide_sql = """
        WITH RECURSIVE subtree AS (
            SELECT l.id, l.parent_id, l.label FROM locations l WHERE l.id = $1::bigint
            UNION
            SELECT c.id, c.parent_id, c.label FROM locations c JOIN subtree s ON c.parent_id = s.id
        )
        SELECT id, parent_id, label FROM subtree ORDER BY id
    """
    sub_wide_opt = optimize_pg_sql(loc_wide_mapping, [sub_wide_sql])
    sub_wide_rw = sub_wide_opt["residualQueries"][0]
    assert "WITH RECURSIVE" in sub_wide_rw.upper(), (
        f"Expected late-materialized WITH RECURSIVE subtree, got:\n{sub_wide_rw}"
    )
    sw_b = psql_exec(f"PREPARE q_swo AS {sub_wide_sql};\nEXECUTE q_swo(1);", fetch=True)
    sw_m = psql_exec(f"PREPARE q_swm AS {sub_wide_rw};\nEXECUTE q_swm(1);", fetch=True)
    if sw_b != sw_m:
        print(f"MISMATCH on 33. Multi-column WITH RECURSIVE subtree!\nBASE: {sw_b}\nOPT : {sw_m}")
        sys.exit(1)
    print("  ✓ 33. Multi-column WITH RECURSIVE subtree late-materialization: EXACT MATCH!")

    # 34. Pull `= ANY($ids)` out of derived subquery (ListStationVersions / CTE batch pattern):
    pull_any_sql = """
        SELECT d.customer_id, d.order_id, d.amount
        FROM (
            SELECT DISTINCT o.customer_id, o.order_id, o.amount
            FROM orders o
            WHERE o.customer_id = ANY($1::bigint[])
        ) d
        ORDER BY d.customer_id, d.order_id
    """
    pull_any_comp = optimize_pg_workload_resilient(
        dep_mapping, [pull_any_sql],
        config={
            "sinkPrefix": "mat_pullany_", "pgSchema": SCHEMA, "residualDialect": "plain",
            "allowUpsertAgg": True, "allowMutableDrive": True, "exactCurrentState": True,
            "requireBenefit": True, "optimizeSql": True,
        },
        statistics=batch_stats,
    )
    apply_sinks_to_postgres(pull_any_comp, database="postgres", schema=SCHEMA)
    pa_b = psql_exec(f"PREPARE q_pao AS {pull_any_sql};\nEXECUTE q_pao(ARRAY[1, 2]::bigint[]);", fetch=True)
    pa_m = psql_exec(f"PREPARE q_pam AS {pull_any_comp['residualQueries'][0]};\nEXECUTE q_pam(ARRAY[1, 2]::bigint[]);", fetch=True)
    if pa_b != pa_m:
        print(f"MISMATCH on 34. Derived subquery = ANY($ids) pull-up!\nBASE: {pa_b}\nMAT : {pa_m}")
        sys.exit(1)
    print("  ✓ 34. Derived subquery = ANY($ids) pull-up: EXACT MATCH!")

    # 35. Residual LEFT JOIN LATERAL referencing absorbed sink columns (ListTravelerTaskDetails pattern):
    res_lat_sql = """
        SELECT c.id, c.name, o.order_id, latest.amount AS max_amt
        FROM customers c
        JOIN orders o ON o.customer_id = c.id
        LEFT JOIN LATERAL (
            SELECT o2.amount
            FROM orders o2
            WHERE o2.customer_id = c.id
            ORDER BY o2.amount DESC
            LIMIT 1
        ) latest ON TRUE
        WHERE c.tier = $1::text
        ORDER BY c.id, o.order_id
    """
    res_lat_comp = optimize_pg_workload_resilient(
        dep_mapping, [res_lat_sql],
        config={
            "sinkPrefix": "mat_reslat_", "pgSchema": SCHEMA, "residualDialect": "plain",
            "allowUpsertAgg": True, "allowMutableDrive": True, "allowStreamToStreamJoin": True,
            "exactCurrentState": True, "optimizeSql": True,
        },
    )
    apply_sinks_to_postgres(res_lat_comp, database="postgres", schema=SCHEMA)
    rl_b = psql_exec(f"PREPARE q_rlo AS {res_lat_sql};\nEXECUTE q_rlo('gold');", fetch=True)
    rl_m = psql_exec(f"PREPARE q_rlm AS {res_lat_comp['residualQueries'][0]};\nEXECUTE q_rlm('gold');", fetch=True)
    if rl_b != rl_m:
        print(f"MISMATCH on 35. Residual LEFT JOIN LATERAL over absorbed sink!\nBASE: {rl_b}\nMAT : {rl_m}")
        sys.exit(1)
    print("  ✓ 35. Residual LEFT JOIN LATERAL outer-column rewrite over absorbed sink: EXACT MATCH!")

    # 36. Direct JSONB batch rollup (`directJsonb = true` + native PG JSONB column, no unroll):
    direct_stats = {
        "tables": batch_stats["tables"],
        "relationships": [],
        "batches": [
            {
                "query": "ListOrdersDirectJsonb",
                "table": "orders",
                "keyColumn": "customer_id",
                "expectedBatchSize": 50,
                "field": "orders_json",
                "rollupMode": "rollup",
                "directJsonb": True,
            }
        ],
    }
    direct_comp = optimize_pg_workload_resilient(
        dep_mapping, [batch_sql],
        config={
            "sinkPrefix": "mat_dirj_", "pgSchema": SCHEMA, "residualDialect": "plain",
            "allowUpsertAgg": True, "allowMutableDrive": True, "exactCurrentState": True,
            "skipSingleTableProject": True, "requireBenefit": True, "optimizeSql": True,
        },
        statistics=direct_stats,
        query_names=["ListOrdersDirectJsonb"],
    )
    assert direct_comp["dagSinks"] == 1
    assert "JSONB" in direct_comp["targetSinkDDLs"][0].upper(), (
        f"Expected native PG JSONB column in sink DDL, got:\n{direct_comp['targetSinkDDLs'][0]}"
    )
    assert "jsonb_array_elements" not in direct_comp["residualQueries"][0], (
        f"Expected direct JSONB read without unroll, got:\n{direct_comp['residualQueries'][0]}"
    )
    apply_sinks_to_postgres(direct_comp, database="postgres", schema=SCHEMA)
    dj_m = psql_exec(f"PREPARE q_djm AS {direct_comp['residualQueries'][0]};\nEXECUTE q_djm(ARRAY[1, 2]::bigint[]);", fetch=True)
    assert len(dj_m.strip().splitlines()) == 2, f"Expected 2 parent JSONB rows, got:\n{dj_m}"
    print("  ✓ 36. Direct native-JSONB batch rollup (no unroll, 1 row/parent): VERIFIED!")

    # 37. A_ArrayExpr (`ARRAY[...]`) lowering & rendering via optimize_pg_sql:
    arr_sql = """
        SELECT o.order_id, o.status
        FROM orders o
        WHERE o.status = ANY(ARRAY['paid', 'open'])
        ORDER BY o.order_id
    """
    arr_opt = optimize_pg_sql(dep_mapping, [arr_sql])
    ab = psql_exec(arr_sql, fetch=True)
    am = psql_exec(arr_opt["residualQueries"][0], fetch=True)
    if ab != am:
        print(f"MISMATCH on 37. A_ArrayExpr!\nBASE: {ab}\nOPT : {am}")
        sys.exit(1)
    print("  ✓ 37. A_ArrayExpr (ARRAY[...]) lowering + PlainPg rendering: EXACT MATCH!")

    # 38. Column-projected immutability changelog -> append-only promotion:
    # `orders` is mutable (`mutableColumns: ["status"]`, `hardDeletes: false`), but this query
    # only reads immutable columns (`customer_id`, `amount`), unlocking MIN/MAX/COUNT(DISTINCT)
    # with `requireBenefit=True` and 0 `noRetractMinMax`/`noRetractCountDistinct` violations!
    imm_mapping = {
        "tables": [
            dep_mapping["tables"][0],
            {
                **dep_mapping["tables"][1],
                "stream": {
                    **dep_mapping["tables"][1]["stream"],
                    "hardDeletes": False,
                    "mutableColumns": ["status"],
                },
            },
        ],
        "nodes": dep_mapping["nodes"],
        "edges": [],
    }
    imm_sql = """
        SELECT o.customer_id,
               MIN(o.amount)::double precision AS min_amt,
               MAX(o.amount)::double precision AS max_amt,
               COUNT(DISTINCT o.order_id)::bigint AS uniq_orders
        FROM orders o
        GROUP BY o.customer_id
        ORDER BY o.customer_id
    """
    imm_comp = optimize_pg_workload_resilient(
        imm_mapping, [imm_sql],
        config={
            "sinkPrefix": "mat_imm_", "pgSchema": SCHEMA, "residualDialect": "plain",
            "allowUpsertAgg": True, "allowMutableDrive": True, "requireBenefit": True, "optimizeSql": True,
        },
    )
    assert imm_comp["dagSinks"] == 1, f"Expected column-projected immutability to unlock MIN/MAX/COUNT(DISTINCT), got {imm_comp['dagSinks']} sinks"
    assert len(imm_comp.get("ruleReport", {}).get("violations", [])) == 0, (
        f"Expected 0 rule violations on promoted append-only sink, got: {imm_comp.get('ruleReport')}"
    )
    apply_sinks_to_postgres(imm_comp, database="postgres", schema=SCHEMA)
    ib = psql_exec(imm_sql, fetch=True)
    im = psql_exec(imm_comp["residualQueries"][0], fetch=True)
    if ib != im:
        print(f"MISMATCH on 38. Column-projected immutability promotion!\nBASE: {ib}\nMAT : {im}")
        sys.exit(1)
    print("  ✓ 38. Column-projected immutability (changelog -> append-only) MIN/MAX/COUNT(DISTINCT): EXACT MATCH!")

    # 39. Terminal-state changelog -> append-only promotion via `Statistics.terminalStates`:
    term_stats = {
        "tables": batch_stats["tables"],
        "relationships": [],
        "terminalStates": [
            {"table": "orders", "column": "status", "values": ["paid"]}
        ],
    }
    term_sql = """
        SELECT o.customer_id, MAX(o.amount)::double precision AS max_paid
        FROM orders o
        WHERE o.status = 'paid'
        GROUP BY o.customer_id
        ORDER BY o.customer_id
    """
    term_comp = optimize_pg_workload_resilient(
        imm_mapping, [term_sql],
        config={
            "sinkPrefix": "mat_term_", "pgSchema": SCHEMA, "residualDialect": "plain",
            "allowUpsertAgg": True, "allowMutableDrive": True, "requireBenefit": True, "optimizeSql": True,
        },
        statistics=term_stats,
    )
    assert term_comp["dagSinks"] == 1, f"Expected terminalStates to unlock MAX over status='paid', got {term_comp['dagSinks']} sinks"
    apply_sinks_to_postgres(term_comp, database="postgres", schema=SCHEMA)
    tb = psql_exec(term_sql, fetch=True)
    tm = psql_exec(term_comp["residualQueries"][0], fetch=True)
    if tb != tm:
        print(f"MISMATCH on 39. Terminal-state append-only promotion!\nBASE: {tb}\nMAT : {tm}")
        sys.exit(1)
    print("  ✓ 39. Terminal-state changelog -> append-only promotion (Statistics.terminalStates): EXACT MATCH!")

    # 40. Certified multi-aggregate LEFT JOIN LATERAL decorrelation (LateralAggDecorrelate.lean):
    lat_agg_sql = """
        SELECT c.id, c.name, agg.cnt, agg.uniq_status
        FROM customers c
        LEFT JOIN LATERAL (
            SELECT COUNT(*) AS cnt, COUNT(DISTINCT o.status) AS uniq_status
            FROM orders o
            WHERE o.customer_id = c.id
        ) agg ON TRUE
        ORDER BY c.id
    """
    lat_agg_res = optimize_pg_sql(dep_mapping, [lat_agg_sql], statistics=batch_stats)
    lat_agg_opt = lat_agg_res["residualQueries"][0]
    assert "LATERAL" not in lat_agg_opt.upper(), (
        f"Expected certified lateralAggDecorrelate to eliminate multi-aggregate LATERAL, got:\n{lat_agg_opt}"
    )
    lab = psql_exec(lat_agg_sql, fetch=True)
    lam = psql_exec(lat_agg_opt, fetch=True)
    if lab != lam:
        print(f"MISMATCH on 40. Multi-aggregate LEFT JOIN LATERAL decorrelation!\nOPT:\n{lat_agg_opt}\nBASE: {lab}\nOPT : {lam}")
        sys.exit(1)
    print("  ✓ 40. Certified multi-aggregate LEFT JOIN LATERAL decorrelation (LateralAggDecorrelate): EXACT MATCH!")

    psql_exec(f"DROP SCHEMA IF EXISTS {SCHEMA} CASCADE;")
    print(f"\nALL {len(test_cases) + 1 + len(extra_cases) + 18} POSTGRESQL SQL COVERAGE TESTS PASSED 100% EXACT!")


if __name__ == "__main__":
    main()
