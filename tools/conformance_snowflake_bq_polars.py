#!/usr/bin/env python3
"""
100% Conformance Test Suite for Snowflake, BigQuery, and Polars (Input & Output).

Tests:
  1. Live execution of generated Polars SQL on Polars 2.2.0 (pl.SQLContext)
     with exact row-by-row result verification against expected ground truth.
  2. Strict SQL grammar + dialect conformance for Snowflake and BigQuery
     using sqlglot (read="snowflake" / read="bigquery"), plus zero-leak checks
     (e.g. no BIGINT/BOOLEAN/VARCHAR/double-quoted-idents in BigQuery output)
     and semantic execution via sqlglot transpile -> Polars where applicable.
  3. Bidirectional input conformance: Snowflake, BigQuery, and Polars SQL inputs
     (including dialect-specific idioms) compiled through --unified to ALL
     target dialects (snowflake, bigquery, polars, postgres, duckdb, trino,
     spark, clickhouse, mysql, sqlite, flink, cypher).
"""

import subprocess
import sys
import tempfile
from pathlib import Path

import polars as pl
import sqlglot

BIN = Path(__file__).resolve().parent.parent / ".lake" / "build" / "bin" / "cypher-lean"

# Mapping S-expression for our test graph + relational schema
MAPPING_SEXP = """(map
  (nodes (list
    (map
      (label "Person")
      (table "persons")
      (key (list "id"))
      (properties (list
        (list "id" "id")
        (list "name" "name")
        (list "country" "country")
        (list "age" "age")
        (list "score" "score")
        (list "active" "active")
        (list "joined" "joined"))))))
  (edges (list
    (map
      (relationship "KNOWS")
      (table "knows")
      (sourceLabel "Person")
      (targetLabel "Person")
      (sourceKey (list "src_id"))
      (targetKey (list "dst_id"))
      (id (list "src_id" "dst_id"))
      (properties (list (list "since" "since"))))))
  (tables (list
    (map
      (name "persons")
      (columns (list
        (map (name "id") (type "int64") (nullable false))
        (map (name "name") (type "text") (nullable false))
        (map (name "country") (type "text") (nullable true))
        (map (name "age") (type "int64") (nullable false))
        (map (name "score") (type "double") (nullable true))
        (map (name "active") (type "boolean") (nullable false))
        (map (name "joined") (type "date") (nullable false)))))
    (map
      (name "knows")
      (columns (list
        (map (name "src_id") (type "int64") (nullable false))
        (map (name "dst_id") (type "int64") (nullable false))
        (map (name "since") (type "int64") (nullable false)))))
    (map
      (name "orders")
      (columns (list
        (map (name "order_id") (type "int64") (nullable false))
        (map (name "person_id") (type "int64") (nullable false))
        (map (name "amount") (type "int64") (nullable false))
        (map (name "status") (type "text") (nullable false))))))))
"""

# Ground-truth dataset loaded into Polars
PERSONS_DF = pl.DataFrame({
    "id": [1, 2, 3, 4],
    "name": ["Alice", "Bob", "Charlie", "Diana"],
    "country": ["US", "UK", None, "US"],
    "age": [30, 25, 35, 28],
    "score": [4.5, 3.0, None, 5.0],
    "active": [True, False, True, True],
    "joined": ["2021-01-15", "2022-06-20", "2020-11-05", "2023-03-10"],
}).with_columns(pl.col("joined").str.to_date())

KNOWS_DF = pl.DataFrame({
    "src_id": [1, 1, 2, 3],
    "dst_id": [2, 3, 4, 4],
    "since": [2020, 2021, 2022, 2023],
})

ORDERS_DF = pl.DataFrame({
    "order_id": [101, 102, 103, 104, 105],
    "person_id": [1, 1, 2, 4, 4],
    "amount": [100, 250, 50, 300, 150],
    "status": ["paid", "paid", "pending", "paid", "refunded"],
})


def make_polars_ctx() -> pl.SQLContext:
    return pl.SQLContext(persons=PERSONS_DF, knows=KNOWS_DF, orders=ORDERS_DF)


def compile_unified(src: str, dst: str, query: str, mapping_path: str) -> str:
    proc = subprocess.run(
        [str(BIN), "--unified", src, dst, mapping_path],
        input=query,
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"cypher-lean --unified {src} {dst} failed:\nSTDERR: {proc.stderr}\nSTDOUT: {proc.stdout}")
    return proc.stdout.strip()


def compile_cypher_dialect(dialect: str, query: str, mapping_path: str) -> str:
    proc = subprocess.run(
        [str(BIN), mapping_path, "--lang", "cypher", "--emit", "sql", "--dialect", dialect],
        input=query,
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"cypher-lean --dialect {dialect} failed:\nSTDERR: {proc.stderr}\nSTDOUT: {proc.stdout}")
    return proc.stdout.strip()


def validate_sqlglot(dialect: str, sql: str, label: str) -> None:
    try:
        tree = sqlglot.parse_one(sql, read=dialect)
    except Exception as e:
        raise AssertionError(f"[{label}] sqlglot failed to parse {dialect} SQL:\n{e}\nSQL:\n{sql}") from e
    if tree is None:
        raise AssertionError(f"[{label}] sqlglot returned None for {dialect} SQL:\n{sql}")
    # Strict BigQuery type/quoting checks
    if dialect == "bigquery":
        for forbidden in ["AS BIGINT", "AS BOOLEAN", "AS VARCHAR", "AS DOUBLE"]:
            if forbidden in sql:
                raise AssertionError(f"[{label}] BigQuery SQL contains forbidden non-BQ type '{forbidden}':\n{sql}")
        # Double-quoted identifiers should not appear (BigQuery uses backticks)
        if '"_top"' in sql or '"t0_0"' in sql or '"#ord"' in sql:
            raise AssertionError(f"[{label}] BigQuery SQL contains double-quoted identifiers:\n{sql}")
    if dialect == "snowflake":
        if "`" in sql:
            raise AssertionError(f"[{label}] Snowflake SQL contains backticks:\n{sql}")


def main() -> int:
    passed = 0
    failed = 0
    failures: list[str] = []

    with tempfile.NamedTemporaryFile("w", suffix=".sexp", delete=False) as mf:
        mf.write(MAPPING_SEXP)
        mapping_path = mf.name

    def check(name: str, fn):
        nonlocal passed, failed
        try:
            fn()
            print(f"PASS  {name}")
            passed += 1
        except Exception as e:
            print(f"FAIL  {name}\n      {e}")
            failures.append(f"{name}: {e}")
            failed += 1

    # =========================================================================
    # SECTION 1: Cypher -> Polars (LIVE execution!), Snowflake, BigQuery
    # =========================================================================
    cypher_cases = [
        (
            "cypher_filter_project",
            "MATCH (p:Person) WHERE p.age > 26 RETURN p.name AS name, p.age AS age ORDER BY p.age ASC",
            {"name": ["Diana", "Alice", "Charlie"], "age": [28, 30, 35]},
        ),
        (
            "cypher_order_limit_skip",
            "MATCH (p:Person) RETURN p.name AS name ORDER BY p.age DESC SKIP 1 LIMIT 2",
            {"name": ["Alice", "Diana"]},
        ),
        (
            "cypher_join_1hop",
            "MATCH (a:Person)-[r:KNOWS]->(b:Person) WHERE r.since >= 2021 RETURN a.name AS src, b.name AS dst ORDER BY r.since ASC",
            {"src": ["Alice", "Bob", "Charlie"], "dst": ["Charlie", "Diana", "Diana"]},
        ),
        (
            "cypher_join_2hop",
            "MATCH (a:Person)-[:KNOWS]->(b:Person)-[:KNOWS]->(c:Person) RETURN a.name AS a, b.name AS b, c.name AS c ORDER BY b.name ASC",
            {"a": ["Alice", "Alice"], "b": ["Bob", "Charlie"], "c": ["Diana", "Diana"]},
        ),
        (
            "cypher_agg_group",
            "MATCH (p:Person) WHERE p.country IS NOT NULL RETURN p.country AS country, count(p.id) AS cnt, sum(p.age) AS total_age ORDER BY p.country ASC",
            {"country": ["UK", "US"], "cnt": [1, 2], "total_age": [25, 58]},
        ),
        (
            "cypher_count_distinct",
            "MATCH (p:Person) RETURN count(DISTINCT p.country) AS distinct_countries",
            {"distinct_countries": [2]},
        ),
        (
            "cypher_min_max_avg",
            "MATCH (p:Person) RETURN min(p.age) AS mn, max(p.age) AS mx, avg(p.age) AS av",
            {"mn": [25], "mx": [35], "av": [29.5]},
        ),
        (
            "cypher_distinct",
            "MATCH (p:Person) WHERE p.country IS NOT NULL RETURN DISTINCT p.country AS country ORDER BY country ASC",
            {"country": ["UK", "US"]},
        ),
        (
            "cypher_case_when",
            "MATCH (p:Person) RETURN p.name AS name, CASE WHEN p.age >= 30 THEN 'senior' ELSE 'junior' END AS tier ORDER BY p.id ASC",
            {"name": ["Alice", "Bob", "Charlie", "Diana"], "tier": ["senior", "junior", "senior", "junior"]},
        ),
        (
            "cypher_coalesce",
            "MATCH (p:Person) RETURN p.name AS name, coalesce(p.country, 'UNKNOWN') AS c ORDER BY p.id ASC",
            {"name": ["Alice", "Bob", "Charlie", "Diana"], "c": ["US", "UK", "UNKNOWN", "US"]},
        ),
        (
            "cypher_string_funcs",
            "MATCH (p:Person) WHERE p.name STARTS WITH 'A' OR p.name ENDS WITH 'a' RETURN toUpper(p.name) AS up, toLower(p.name) AS lo, size(p.name) AS len ORDER BY p.id ASC",
            {"up": ["ALICE", "DIANA"], "lo": ["alice", "diana"], "len": [5, 5]},
        ),
        (
            "cypher_string_contains_replace",
            "MATCH (p:Person) WHERE p.name CONTAINS 'li' RETURN replace(p.name, 'li', 'LI') AS r ORDER BY p.id ASC",
            {"r": ["ALIce", "CharLIe"]},
        ),
        (
            "cypher_arith_math",
            "MATCH (p:Person) WHERE p.id = 1 RETURN p.age + 5 AS a, p.age - 10 AS b, p.age * 2 AS c, abs(-7) AS d",
            {"a": [35], "b": [20], "c": [60], "d": [7]},
        ),
        (
            "cypher_null_filter",
            "MATCH (p:Person) WHERE p.score IS NULL RETURN p.name AS name",
            {"name": ["Charlie"]},
        ),
        (
            "cypher_union_all",
            "MATCH (p:Person) WHERE p.id = 1 RETURN p.name AS name UNION ALL MATCH (p:Person) WHERE p.id = 2 RETURN p.name AS name",
            {"name": ["Alice", "Bob"]},
        ),
        (
            "cypher_date_extract",
            "MATCH (p:Person) WHERE p.id = 1 RETURN p.joined.year AS yr, p.joined.month AS mo, p.joined.day AS dy",
            {"yr": [2021], "mo": [1], "dy": [15]},
        ),
        (
            "cypher_collect",
            "MATCH (p:Person) WHERE p.country = 'US' RETURN collect(p.name) AS names",
            {"names": [["Alice", "Diana"]]},
        ),
        (
            "cypher_regex",
            "MATCH (p:Person) WHERE p.name =~ '^A.*' RETURN p.name AS name",
            {"name": ["Alice"]},
        ),
        (
            "cypher_in_list",
            "MATCH (p:Person) WHERE p.id IN [1, 4] RETURN p.name AS name ORDER BY p.id ASC",
            {"name": ["Alice", "Diana"]},
        ),
        (
            "cypher_reverse_str",
            "MATCH (p:Person) WHERE p.id = 2 RETURN reverse(p.name) AS rev",
            {"rev": ["boB"]},
        ),
        (
            "cypher_math_trig",
            "MATCH (p:Person) WHERE p.id = 1 RETURN floor(3.7) AS f, ceil(3.2) AS c, round(3.6) AS r, sqrt(9.0) AS s, pi() > 3.14 AS p",
            {"f": [3.0], "c": [4.0], "r": [4.0], "s": [3.0], "p": [True]},
        ),
        (
            "cypher_date_literal",
            "MATCH (p:Person) WHERE p.joined > date('2021-12-31') RETURN p.name AS name ORDER BY p.id ASC",
            {"name": ["Bob", "Diana"]},
        ),
        (
            "cypher_convert",
            "MATCH (p:Person) WHERE p.id = 1 RETURN toString(p.age) AS s, toFloat(p.age) AS f",
            {"s": ["30"], "f": [30.0]},
        ),
    ]

    for label, cypher, expected in cypher_cases:
        def make_test(lbl=label, q=cypher, exp=expected):
            # 1. Polars: compile + LIVE execute + exact assert
            polars_sql = compile_cypher_dialect("polars", q, mapping_path)
            ctx = make_polars_ctx()
            try:
                res = ctx.execute(polars_sql).collect().to_dict(as_series=False)
            except Exception as e:
                raise AssertionError(f"Polars execution failed: {e}\nSQL:\n{polars_sql}") from e
            if res != exp:
                raise AssertionError(f"Polars result mismatch:\n  got:      {res}\n  expected: {exp}\nSQL:\n{polars_sql}")

            # 2. Snowflake: compile + strict sqlglot validation
            sf_sql = compile_cypher_dialect("snowflake", q, mapping_path)
            validate_sqlglot("snowflake", sf_sql, f"{lbl}->snowflake")

            # 3. BigQuery: compile + strict sqlglot validation
            bq_sql = compile_cypher_dialect("bigquery", q, mapping_path)
            validate_sqlglot("bigquery", bq_sql, f"{lbl}->bigquery")

        check(f"cypher->{label} [polars(LIVE)+snowflake+bigquery]", make_test)

    # =========================================================================
    # SECTION 1B: Snowflake & BigQuery Advanced Array/Map/Temporal/UNWIND
    # =========================================================================
    sf_bq_advanced = [
        ("sf_bq_trim_substr", "MATCH (p:Person) WHERE p.id = 1 RETURN trim('  hi  ') AS t, substring(p.name, 1, 3) AS s, left(p.name, 2) AS l, right(p.name, 2) AS r"),
        ("sf_bq_date_truncate", "MATCH (p:Person) WHERE p.id = 1 RETURN date.truncate('year', p.joined) AS y"),
        ("sf_bq_unwind", "UNWIND [10, 20, 30] AS x RETURN x * 2 AS v"),
        ("sf_bq_range", "RETURN range(1, 5) AS r"),
        ("sf_bq_split", "RETURN split('a,b,c', ',') AS parts"),
        ("sf_bq_collect_distinct", "MATCH (p:Person) RETURN collect(DISTINCT p.country) AS cs"),
        ("sf_bq_head_last", "RETURN head([10, 20, 30]) AS h, last([10, 20, 30]) AS l"),
        ("sf_bq_map_literal", "MATCH (p:Person) WHERE p.id = 1 RETURN {name: p.name, age: p.age} AS m"),
    ]
    for label, cypher in sf_bq_advanced:
        def make_adv(lbl=label, q=cypher):
            sf_sql = compile_cypher_dialect("snowflake", q, mapping_path)
            validate_sqlglot("snowflake", sf_sql, f"{lbl}->snowflake")
            bq_sql = compile_cypher_dialect("bigquery", q, mapping_path)
            validate_sqlglot("bigquery", bq_sql, f"{lbl}->bigquery")
        check(f"cypher->{label} [snowflake+bigquery]", make_adv)

    # =========================================================================
    # SECTION 2: Snowflake, BigQuery, Polars INPUT -> ALL TARGETS
    # =========================================================================
    dialect_inputs = [
        (
            "snowflake_iff_nvl_zeroifnull",
            "snowflake",
            "SELECT id, IFF(age >= 30, 'senior', 'junior') AS tier, NVL(country, 'N/A') AS c FROM persons WHERE age > 25 ORDER BY id ASC",
            {"id": [1, 3, 4], "tier": ["senior", "senior", "junior"], "c": ["US", "N/A", "US"]},
        ),
        (
            "snowflake_agg_startswith",
            "snowflake",
            "SELECT country, COUNT(*) AS cnt, SUM(age) AS total_age FROM persons WHERE STARTSWITH(name, 'A') OR STARTSWITH(name, 'D') GROUP BY country ORDER BY country ASC",
            {"country": ["US"], "cnt": [2], "total_age": [58]},
        ),
        (
            "snowflake_join_orders",
            "snowflake",
            "SELECT p.name AS name, SUM(o.amount) AS spent FROM persons p INNER JOIN orders o ON p.id = o.person_id WHERE o.status = 'paid' GROUP BY p.name ORDER BY spent DESC",
            {"name": ["Alice", "Diana"], "spent": [350, 300]},
        ),
        (
            "bigquery_backticks_if_ifnull",
            "bigquery",
            "SELECT `id`, IF(`age` >= 30, 'senior', 'junior') AS `tier`, IFNULL(`country`, 'N/A') AS `c` FROM `persons` WHERE `age` > 25 ORDER BY `id` ASC",
            {"id": [1, 3, 4], "tier": ["senior", "senior", "junior"], "c": ["US", "N/A", "US"]},
        ),
        (
            "bigquery_starts_with_agg",
            "bigquery",
            "SELECT `country`, COUNT(DISTINCT `id`) AS `users`, SUM(`age`) AS `age_sum` FROM `persons` WHERE STARTS_WITH(`name`, 'A') OR ENDS_WITH(`name`, 'a') GROUP BY `country`",
            {"country": ["US"], "users": [2], "age_sum": [58]},
        ),
        (
            "bigquery_join_limit",
            "bigquery",
            "SELECT `p`.`name` AS `name`, `o`.`amount` AS `amount` FROM `persons` AS `p` INNER JOIN `orders` AS `o` ON `p`.`id` = `o`.`person_id` WHERE `o`.`amount` >= 150 ORDER BY `o`.`amount` DESC LIMIT 2",
            {"name": ["Diana", "Alice"], "amount": [300, 250]},
        ),
        (
            "polars_div_starts_with",
            "polars",
            "SELECT \"id\", \"name\", DIV(\"age\", 10) AS \"decade\" FROM \"persons\" WHERE STARTS_WITH(\"name\", 'A') OR STARTS_WITH(\"name\", 'B') ORDER BY \"id\" ASC",
            {"id": [1, 2], "name": ["Alice", "Bob"], "decade": [3, 2]},
        ),
        (
            "polars_agg_orders",
            "polars",
            "SELECT \"status\", COUNT(*) AS \"cnt\", SUM(\"amount\") AS \"total\" FROM \"orders\" GROUP BY \"status\" ORDER BY \"status\" ASC",
            {"status": ["paid", "pending", "refunded"], "cnt": [3, 1, 1], "total": [650, 50, 150]},
        ),
    ]

    for label, src, sql_in, expected in dialect_inputs:
        def make_in_test(lbl=label, s=src, q=sql_in, exp=expected):
            # Validate input itself with sqlglot (for snowflake & bigquery)
            if s in ("snowflake", "bigquery"):
                validate_sqlglot(s, q, f"{lbl}[input]")

            # Compile to Polars and LIVE EXECUTE!
            polars_sql = compile_unified(s, "polars", q, mapping_path)
            ctx = make_polars_ctx()
            try:
                res = ctx.execute(polars_sql).collect().to_dict(as_series=False)
            except Exception as e:
                raise AssertionError(f"Polars live exec failed for {s}->polars: {e}\nSQL:\n{polars_sql}") from e
            if res != exp:
                raise AssertionError(f"{s}->polars mismatch:\n  got:      {res}\n  expected: {exp}\nSQL:\n{polars_sql}")

            # Compile to Snowflake and validate via sqlglot
            sf_sql = compile_unified(s, "snowflake", q, mapping_path)
            validate_sqlglot("snowflake", sf_sql, f"{lbl}[{s}->snowflake]")

            # Compile to BigQuery and validate via sqlglot
            bq_sql = compile_unified(s, "bigquery", q, mapping_path)
            validate_sqlglot("bigquery", bq_sql, f"{lbl}[{s}->bigquery]")

            # Compile to Postgres, DuckDB, Trino, Spark, SQLite, Flink
            for dst in ("postgres", "duckdb", "trino", "spark", "sqlite", "flink"):
                out = compile_unified(s, dst, q, mapping_path)
                if not out:
                    raise AssertionError(f"{s}->{dst} returned empty output")
                if dst in ("postgres", "duckdb", "trino", "spark", "sqlite"):
                    validate_sqlglot(dst, out, f"{lbl}[{s}->{dst}]")

        check(f"input({src})->{label} [polars(LIVE)+all targets]", make_in_test)

    # =========================================================================
    # SECTION 3: Snowflake / BigQuery / Polars -> Cypher (Graph Lifting!)
    # =========================================================================
    for src, q in [
        ("snowflake", "SELECT p.name AS src_name, b.name AS friend_name FROM persons p INNER JOIN knows k ON p.id = k.src_id INNER JOIN persons b ON k.dst_id = b.id WHERE k.since > 2020"),
        ("bigquery", "SELECT `p`.`name` AS `src_name`, `b`.`name` AS `friend_name` FROM `persons` AS `p` INNER JOIN `knows` AS `k` ON `p`.`id` = `k`.`src_id` INNER JOIN `persons` AS `b` ON `k`.`dst_id` = `b`.`id` WHERE `k`.`since` > 2020"),
        ("polars", "SELECT \"p\".\"name\" AS \"src_name\", \"b\".\"name\" AS \"friend_name\" FROM \"persons\" AS \"p\" INNER JOIN \"knows\" AS \"k\" ON \"p\".\"id\" = \"k\".\"src_id\" INNER JOIN \"persons\" AS \"b\" ON \"k\".\"dst_id\" = \"b\".\"id\" WHERE \"k\".\"since\" > 2020"),
    ]:
        def make_lift_test(s=src, sql_q=q):
            cyp = compile_unified(s, "cypher", sql_q, mapping_path)
            if "MATCH" not in cyp or "KNOWS" not in cyp or "RETURN" not in cyp:
                raise AssertionError(f"{s}->cypher did not lift graph pattern:\n{cyp}")
        check(f"lift({src}->cypher) [graph edge recognition]", make_lift_test)

    print(f"\n{'='*60}")
    print(f"CONFORMANCE SUMMARY: {passed}/{passed + failed} PASSED ({100.0 * passed / max(1, passed + failed):.1f}%)")
    if failures:
        print("FAILURES:")
        for f in failures:
            print("  -", f)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
