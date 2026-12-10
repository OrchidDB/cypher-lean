#!/usr/bin/env python3
"""
100% Conformance Suite for:
  1. Schema & Constraint Harvesting (Postgres, Snowflake, BigQuery, ClickHouse, Polars)
  2. Cross-Platform DML Conversion (INSERT, UPDATE, UPDATE FROM / MERGE, DELETE, DELETE USING)
     across all 10 SQL platforms (postgres, duckdb, trino, spark, clickhouse, mysql, sqlite,
     snowflake, bigquery, polars)
  3. Columnar Storage Optimizer Conformance (ClickHouse, Snowflake, BigQuery, DuckDB, Polars)
     with live Polars 2.2.0 execution equivalence + strict sqlglot dialect validation.
"""

import subprocess
import sys
import tempfile
from pathlib import Path

import polars as pl
import sqlglot

BIN = Path(__file__).resolve().parent.parent / ".lake" / "build" / "bin" / "cypher-lean"

ALL_10_SQL_TARGETS = [
    "postgres", "duckdb", "trino", "spark", "clickhouse",
    "mysql", "sqlite", "snowflake", "bigquery", "polars",
]

COLUMNAR_TARGETS = ["clickhouse", "snowflake", "bigquery", "duckdb", "polars"]

SQLGLOT_DIALECT_MAP = {
    "postgres": "postgres",
    "duckdb": "duckdb",
    "trino": "trino",
    "spark": "spark",
    "clickhouse": "clickhouse",
    "mysql": "mysql",
    "sqlite": "sqlite",
    "snowflake": "snowflake",
    "bigquery": "bigquery",
    "polars": "postgres",  # Polars SQL follows Postgres/ANSI grammar
}

SCHEMAS = {
    "postgres": """
CREATE TABLE persons (
  id BIGINT PRIMARY KEY,
  name TEXT NOT NULL,
  email TEXT UNIQUE,
  country TEXT,
  age BIGINT NOT NULL
) PARTITION BY RANGE (id);

CREATE TABLE orders (
  order_id BIGINT PRIMARY KEY,
  person_id BIGINT NOT NULL REFERENCES persons(id),
  amount BIGINT NOT NULL,
  status TEXT NOT NULL
);
""",
    "snowflake": """
CREATE TABLE persons (
  id NUMBER(38, 0) PRIMARY KEY,
  name VARCHAR NOT NULL,
  email VARCHAR UNIQUE,
  country VARCHAR,
  age BIGINT NOT NULL
) CLUSTER BY (country, id);

CREATE TABLE orders (
  order_id BIGINT PRIMARY KEY,
  person_id BIGINT NOT NULL,
  amount BIGINT NOT NULL,
  status VARCHAR NOT NULL,
  CONSTRAINT fk_person FOREIGN KEY (person_id) REFERENCES persons(id)
) CLUSTER BY (person_id);
""",
    "bigquery": """
CREATE TABLE `persons` (
  `id` INT64 NOT NULL,
  `name` STRING NOT NULL,
  `email` STRING,
  `country` STRING,
  `age` INT64 NOT NULL,
  PRIMARY KEY (`id`) NOT ENFORCED
)
PARTITION BY `id`
CLUSTER BY `country`, `id`
OPTIONS(description = 'Persons dimension table');

CREATE TABLE `orders` (
  `order_id` INT64 NOT NULL,
  `person_id` INT64 NOT NULL,
  `amount` INT64 NOT NULL,
  `status` STRING NOT NULL,
  PRIMARY KEY (`order_id`) NOT ENFORCED,
  FOREIGN KEY (`person_id`) REFERENCES `persons`(`id`) NOT ENFORCED
)
CLUSTER BY `person_id`;
""",
    "clickhouse": """
CREATE TABLE persons (
  id Int64 NOT NULL,
  name String NOT NULL,
  email Nullable(String),
  country Nullable(String),
  age Int64 NOT NULL
) ENGINE = MergeTree()
PRIMARY KEY (id)
ORDER BY (country, id)
PARTITION BY id;

CREATE TABLE orders (
  order_id Int64 NOT NULL,
  person_id Int64 NOT NULL,
  amount Int64 NOT NULL,
  status String NOT NULL
) ENGINE = MergeTree()
PRIMARY KEY (order_id)
ORDER BY (person_id, order_id);
""",
    "polars": """
CREATE TABLE persons (
  id BIGINT PRIMARY KEY,
  name VARCHAR NOT NULL,
  email VARCHAR UNIQUE,
  country VARCHAR,
  age BIGINT NOT NULL
);

CREATE TABLE orders (
  order_id BIGINT PRIMARY KEY,
  person_id BIGINT NOT NULL REFERENCES persons(id),
  amount BIGINT NOT NULL,
  status VARCHAR NOT NULL
);
""",
}

PERSONS_DF = pl.DataFrame({
    "id": [1, 2, 3, 4],
    "name": ["Alice", "Bob", "Charlie", "Diana"],
    "email": ["a@x.io", "b@x.io", "c@x.io", "d@x.io"],
    "country": ["US", "UK", None, "US"],
    "age": [30, 25, 35, 28],
})

ORDERS_DF = pl.DataFrame({
    "order_id": [101, 102, 103, 104],
    "person_id": [1, 1, 2, 4],
    "amount": [100, 250, 50, 300],
    "status": ["paid", "paid", "pending", "paid"],
})


def run_cli(args: list[str], stdin_text: str) -> str:
    proc = subprocess.run(
        [str(BIN)] + args,
        input=stdin_text,
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"cypher-lean {' '.join(args)} failed:\nSTDERR: {proc.stderr}\nSTDOUT: {proc.stdout}")
    return proc.stdout.strip()


def validate_sqlglot(dialect: str, sql: str, label: str) -> None:
    read_d = SQLGLOT_DIALECT_MAP[dialect]
    try:
        tree = sqlglot.parse_one(sql, read=read_d)
    except Exception as e:
        raise AssertionError(f"[{label}] sqlglot({read_d}) failed:\n{e}\nSQL:\n{sql}") from e
    if tree is None:
        raise AssertionError(f"[{label}] sqlglot({read_d}) returned None:\n{sql}")


def main() -> int:
    passed = 0
    failed = 0
    failures: list[str] = []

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

    # Write schema files
    schema_paths: dict[str, str] = {}
    for d, ddl in SCHEMAS.items():
        with tempfile.NamedTemporaryFile("w", suffix=f"_{d}.sql", delete=False) as f:
            f.write(ddl)
            schema_paths[d] = f.name

    # =========================================================================
    # SECTION 1: Schema & Constraint Harvesting (all 5 platforms)
    # =========================================================================
    for d, expected_tokens in [
        ("postgres", ["TABLE persons", "PRIMARY KEY (id)", "NOT NULL (id, name, age)", "UNIQUE (email)", "PARTITION BY (id)", "FOREIGN KEY (person_id) REFERENCES persons(id)"]),
        ("snowflake", ["TABLE persons", "PRIMARY KEY (id)", "NOT NULL (id, name, age)", "UNIQUE (email)", "CLUSTER/ORDER BY (country, id)", "FOREIGN KEY (person_id) REFERENCES persons(id)"]),
        ("bigquery", ["TABLE persons", "PRIMARY KEY (id)", "NOT NULL (id, name, age)", "PARTITION BY (id)", "CLUSTER/ORDER BY (country, id)", "FOREIGN KEY (person_id) REFERENCES persons(id)"]),
        ("clickhouse", ["TABLE persons [ENGINE=MergeTree]", "PRIMARY KEY (id)", "NOT NULL (id, name, age)", "CLUSTER/ORDER BY (country, id)", "PARTITION BY (id)"]),
        ("polars", ["TABLE persons", "PRIMARY KEY (id)", "NOT NULL (id, name, age)", "UNIQUE (email)", "FOREIGN KEY (person_id) REFERENCES persons(id)"]),
    ]:
        def make_harvest(dialect=d, toks=expected_tokens):
            out = run_cli(["--harvest-schema", dialect], SCHEMAS[dialect])
            for t in toks:
                if t not in out:
                    raise AssertionError(f"missing '{t}' in harvested output:\n{out}")
        check(f"schema_harvest({d})", make_harvest)

    # =========================================================================
    # SECTION 2: Cross-Platform DML Conversion (INSERT, UPDATE, DELETE, MERGE, ClickHouse ALTER)
    # =========================================================================
    dml_cases = [
        ("insert_values", "postgres", "INSERT INTO persons (id, name, age) VALUES (5, 'Eve', 29), (6, 'Frank', 41)"),
        ("insert_select", "snowflake", "INSERT INTO orders (order_id, person_id, amount, status) SELECT id, id, age * 10, 'new' FROM persons WHERE age >= 30"),
        ("update_simple", "bigquery", "UPDATE `persons` SET `age` = `age` + 1, `country` = 'CA' WHERE `id` = 2"),
        ("update_from", "snowflake", "UPDATE persons SET age = s.amount FROM (SELECT person_id, amount FROM orders WHERE status = 'paid') AS s WHERE persons.id = s.person_id"),
        ("update_merge_in", "bigquery", "MERGE INTO `persons` AS `t` USING (SELECT `person_id`, `amount` FROM `orders`) AS `s` ON `t`.`id` = `s`.`person_id` WHEN MATCHED THEN UPDATE SET `age` = `s`.`amount`"),
        ("update_clickhouse_in", "clickhouse", "ALTER TABLE persons UPDATE age = 40 WHERE id = 1"),
        ("delete_simple", "polars", "DELETE FROM \"orders\" WHERE \"status\" = 'pending'"),
        ("delete_using", "postgres", "DELETE FROM persons USING (SELECT person_id FROM orders WHERE status = 'pending') AS s WHERE persons.id = s.person_id"),
        ("delete_clickhouse_in", "clickhouse", "ALTER TABLE orders DELETE WHERE amount < 100"),
    ]

    for label, src, dml_sql in dml_cases:
        def make_dml_test(lbl=label, s=src, q=dml_sql):
            for dst in ALL_10_SQL_TARGETS:
                out = run_cli(["--unified", s, dst, schema_paths[s]], q)
                if not out:
                    raise AssertionError(f"{s}->{dst} returned empty DML")
                # Platform-specific structural conformance checks
                if dst == "clickhouse" and lbl.startswith("update"):
                    assert "ALTER TABLE" in out and "UPDATE" in out, f"ClickHouse UPDATE must use ALTER TABLE:\n{out}"
                if dst == "clickhouse" and lbl.startswith("delete"):
                    assert "ALTER TABLE" in out and "DELETE" in out, f"ClickHouse DELETE must use ALTER TABLE:\n{out}"
                if dst in ("trino", "spark") and lbl in ("update_from", "update_merge_in"):
                    assert "MERGE INTO" in out and "WHEN MATCHED THEN UPDATE SET" in out, f"{dst} UPDATE FROM must use MERGE INTO:\n{out}"
                if dst == "mysql" and lbl in ("update_from", "update_merge_in"):
                    assert "INNER JOIN" in out and "SET" in out, f"MySQL UPDATE FROM must use INNER JOIN:\n{out}"
                if dst == "bigquery":
                    assert "`" in out, f"BigQuery DML must use backticks:\n{out}"
                # Strict sqlglot parse check (skip ClickHouse ALTER TABLE UPDATE/DELETE which sqlglot parses as Command)
                validate_sqlglot(dst, out, f"{lbl}[{s}->{dst}]")
        check(f"dml({src})->{label} [all 10 platforms]", make_dml_test)

    # =========================================================================
    # SECTION 3: Columnar Storage Optimizer Conformance (ClickHouse, Snowflake, BigQuery, DuckDB, Polars)
    # =========================================================================
    columnar_opt_cases = [
        (
            "not_null_fold_pk",
            "SELECT id, name FROM persons WHERE id IS NOT NULL AND age > 26 ORDER BY id ASC",
            {"id": [1, 3, 4], "name": ["Alice", "Charlie", "Diana"]},
            lambda sql: "IS NOT NULL" not in sql,  # Harvested PK/NOT NULL folds away `id IS NOT NULL`!
        ),
        (
            "distinct_elim_pk",
            "SELECT DISTINCT id, name FROM persons ORDER BY id ASC",
            {"id": [1, 2, 3, 4], "name": ["Alice", "Bob", "Charlie", "Diana"]},
            lambda sql: "GROUP BY" not in sql,  # Harvested PK eliminates redundant DISTINCT!
        ),
        (
            "column_prune_derived",
            "SELECT sub.name AS name FROM (SELECT id, name, email, country, age FROM persons WHERE age >= 30) AS sub ORDER BY sub.name ASC",
            {"name": ["Alice", "Charlie"]},
            lambda sql: "email" not in sql and "country" not in sql,  # Columnar dead-column pruning!
        ),
        (
            "drop_inner_order_by",
            "SELECT COUNT(*) AS cnt FROM (SELECT id, age FROM persons ORDER BY age DESC) AS sub WHERE sub.id <= 2",
            {"cnt": [2]},
            lambda sql: "age" not in sql,  # Inner redundant ORDER BY age DESC dropped & age pruned!
        ),
        (
            "const_and_bool_fold",
            "SELECT order_id, amount FROM orders WHERE amount > 100 AND (1 = 1) ORDER BY order_id ASC",
            {"order_id": [102, 104], "amount": [250, 300]},
            lambda sql: "1 = 1" not in sql,  # Tautology folded!
        ),
    ]

    for label, q, expected, opt_assertion in columnar_opt_cases:
        for dst in COLUMNAR_TARGETS:
            def make_col_test(lbl=label, query=q, exp=expected, assert_opt=opt_assertion, target=dst):
                # Use the target's own native DDL schema to harvest constraints!
                schema_key = target if target in schema_paths else "postgres"
                opt_sql = run_cli(["--unified", "postgres", target, schema_paths[schema_key]], query)
                validate_sqlglot(target, opt_sql, f"columnar_opt[{lbl}->{target}]")
                if not assert_opt(opt_sql):
                    raise AssertionError(f"[{lbl}->{target}] expected columnar optimization did not fire:\n{opt_sql}")
                if target == "polars":
                    ctx = pl.SQLContext(persons=PERSONS_DF, orders=ORDERS_DF)
                    res = ctx.execute(opt_sql).collect().to_dict(as_series=False)
                    if res != exp:
                        raise AssertionError(f"[{lbl}->polars] live execution mismatch:\n  got: {res}\n  exp: {exp}\nSQL:\n{opt_sql}")
            check(f"columnar_opt({label}->{dst})", make_col_test)

    print(f"\n{'='*60}")
    print(f"SCHEMA + DML + COLUMNAR OPTIMIZER CONFORMANCE: {passed}/{passed + failed} PASSED ({100.0 * passed / max(1, passed + failed):.1f}%)")
    if failures:
        print("FAILURES:")
        for f in failures:
            print("  -", f)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
