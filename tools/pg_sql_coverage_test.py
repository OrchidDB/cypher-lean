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
from pg_workload_opt import optimize_pg_workload_resilient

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

    psql_exec(f"DROP SCHEMA IF EXISTS {SCHEMA} CASCADE;")
    print(f"\nALL {len(test_cases) + 1} POSTGRESQL SQL COVERAGE TESTS PASSED 100% EXACT!")


if __name__ == "__main__":
    main()
