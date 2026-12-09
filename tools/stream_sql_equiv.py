#!/usr/bin/env python3
"""Live differential execution conformance harness for CypherLean.StreamSql.

De-event-streams real Flink SQL queries via `cypher-lean --stream-sql` and
executes the generated SQL on BOTH live PostgreSQL 16 and live Apache Spark,
asserting exact row-for-row agreement with the expected Flink quiescent output.
"""
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake/build/bin/cypher-lean"
PG_CONTAINER = os.environ.get("PG_CONTAINER", "flink-plan-bench-postgres-1")
SPARK_SQL = os.environ.get("SPARK_SQL", shutil.which("spark-sql") or "spark-sql")

PG_SETUP = """
SET TIME ZONE 'UTC';
DROP SCHEMA IF EXISTS stream_equiv CASCADE;
CREATE SCHEMA stream_equiv;
SET search_path TO stream_equiv;

CREATE TABLE orders (
  order_id BIGINT,
  user_id BIGINT,
  currency TEXT,
  amount BIGINT,
  order_time TIMESTAMP
);
INSERT INTO orders VALUES
  (1, 10, 'EUR', 100, TIMESTAMP '2026-01-01 00:01:00'),
  (2, 10, 'EUR', 200, TIMESTAMP '2026-01-01 00:01:00'),
  (3, 10, 'EUR', 50,  TIMESTAMP '2026-01-01 00:06:00'),
  (4, 20, 'GBP', 300, TIMESTAMP '2026-01-01 00:07:00'),
  (5, 20, 'JPY', 400, TIMESTAMP '2026-01-01 00:12:00');

CREATE TABLE rates (
  currency TEXT,
  rate BIGINT,
  update_time TIMESTAMP
);
INSERT INTO rates VALUES
  ('EUR', 2, TIMESTAMP '2026-01-01 00:00:00'),
  ('EUR', 3, TIMESTAMP '2026-01-01 00:05:00'),
  ('GBP', 4, TIMESTAMP '2026-01-01 00:00:00');

CREATE TABLE dim_users (
  id BIGINT,
  name TEXT
);
INSERT INTO dim_users VALUES
  (10, 'alice'),
  (20, 'bob');

CREATE TABLE events (
  user_id BIGINT,
  event_ts TIMESTAMP
);
INSERT INTO events VALUES
  (1, TIMESTAMP '2026-01-01 00:00:00'),
  (1, TIMESTAMP '2026-01-01 00:04:00'),
  (1, TIMESTAMP '2026-01-01 00:20:00'),
  (2, TIMESTAMP '2026-01-01 00:02:00');

CREATE TABLE ticker (
  symbol TEXT,
  rowtime TIMESTAMP,
  price BIGINT
);
INSERT INTO ticker VALUES
  ('ACME', TIMESTAMP '2026-01-01 00:00:00', 120),
  ('ACME', TIMESTAMP '2026-01-01 00:05:00', 90),
  ('ACME', TIMESTAMP '2026-01-01 00:25:00', 150),
  ('ACME', TIMESTAMP '2026-01-01 00:30:00', 160);

CREATE TABLE users (
  id BIGINT,
  name TEXT,
  nick TEXT,
  tags TEXT[]
);
INSERT INTO users VALUES
  (1, 'alice', NULL, ARRAY['a', 'b']),
  (2, 'bob', 'bobby', ARRAY['c']);
"""

SPARK_SETUP = """
CREATE OR REPLACE TEMP VIEW orders AS SELECT * FROM VALUES
  (1L, 10L, 'EUR', 100L, TIMESTAMP '2026-01-01 00:01:00'),
  (2L, 10L, 'EUR', 200L, TIMESTAMP '2026-01-01 00:01:00'),
  (3L, 10L, 'EUR', 50L,  TIMESTAMP '2026-01-01 00:06:00'),
  (4L, 20L, 'GBP', 300L, TIMESTAMP '2026-01-01 00:07:00'),
  (5L, 20L, 'JPY', 400L, TIMESTAMP '2026-01-01 00:12:00')
AS t(order_id, user_id, currency, amount, order_time);

CREATE OR REPLACE TEMP VIEW rates AS SELECT * FROM VALUES
  ('EUR', 2L, TIMESTAMP '2026-01-01 00:00:00'),
  ('EUR', 3L, TIMESTAMP '2026-01-01 00:05:00'),
  ('GBP', 4L, TIMESTAMP '2026-01-01 00:00:00')
AS t(currency, rate, update_time);

CREATE OR REPLACE TEMP VIEW dim_users AS SELECT * FROM VALUES
  (10L, 'alice'),
  (20L, 'bob')
AS t(id, name);

CREATE OR REPLACE TEMP VIEW events AS SELECT * FROM VALUES
  (1L, TIMESTAMP '2026-01-01 00:00:00'),
  (1L, TIMESTAMP '2026-01-01 00:04:00'),
  (1L, TIMESTAMP '2026-01-01 00:20:00'),
  (2L, TIMESTAMP '2026-01-01 00:02:00')
AS t(user_id, event_ts);

CREATE OR REPLACE TEMP VIEW ticker AS SELECT * FROM VALUES
  ('ACME', TIMESTAMP '2026-01-01 00:00:00', 120L),
  ('ACME', TIMESTAMP '2026-01-01 00:05:00', 90L),
  ('ACME', TIMESTAMP '2026-01-01 00:25:00', 150L),
  ('ACME', TIMESTAMP '2026-01-01 00:30:00', 160L)
AS t(symbol, rowtime, price);

CREATE OR REPLACE TEMP VIEW users AS SELECT * FROM VALUES
  (1L, 'alice', CAST(NULL AS STRING), ARRAY('a', 'b')),
  (2L, 'bob', 'bobby', ARRAY('c'))
AS t(id, name, nick, tags);
"""

CASES = [
    (
        "tumble_tvf",
        """
        SELECT window_start, window_end, user_id, SUM(amount) AS total_amt
        FROM TABLE(TUMBLE(TABLE orders, DESCRIPTOR(order_time), INTERVAL '5' MINUTE))
        GROUP BY window_start, window_end, user_id
        ORDER BY window_start, user_id;
        """,
        [
            ("2026-01-01 00:00:00", "2026-01-01 00:05:00", "10", "300"),
            ("2026-01-01 00:05:00", "2026-01-01 00:10:00", "10", "50"),
            ("2026-01-01 00:05:00", "2026-01-01 00:10:00", "20", "300"),
            ("2026-01-01 00:10:00", "2026-01-01 00:15:00", "20", "400"),
        ],
    ),
    (
        "hop_tvf",
        """
        SELECT window_start, window_end, COUNT(*) AS cnt
        FROM TABLE(HOP(TABLE orders, DESCRIPTOR(order_time), INTERVAL '5' MINUTE, INTERVAL '10' MINUTE))
        GROUP BY window_start, window_end
        ORDER BY window_start;
        """,
        [
            ("2025-12-31 23:55:00", "2026-01-01 00:05:00", "2"),
            ("2026-01-01 00:00:00", "2026-01-01 00:10:00", "4"),
            ("2026-01-01 00:05:00", "2026-01-01 00:15:00", "3"),
            ("2026-01-01 00:10:00", "2026-01-01 00:20:00", "1"),
        ],
    ),
    (
        "cumulate_tvf",
        """
        SELECT window_start, window_end, SUM(amount) AS total_amt
        FROM TABLE(CUMULATE(TABLE orders, DESCRIPTOR(order_time), INTERVAL '5' MINUTE, INTERVAL '15' MINUTE))
        GROUP BY window_start, window_end
        ORDER BY window_start, window_end;
        """,
        [
            ("2026-01-01 00:00:00", "2026-01-01 00:05:00", "300"),
            ("2026-01-01 00:00:00", "2026-01-01 00:10:00", "650"),
            ("2026-01-01 00:00:00", "2026-01-01 00:15:00", "1050"),
        ],
    ),
    (
        "session_tvf",
        """
        SELECT user_id, window_start, window_end, COUNT(*) AS cnt
        FROM TABLE(SESSION(TABLE events PARTITION BY (user_id), DESCRIPTOR(event_ts), INTERVAL '10' MINUTE))
        GROUP BY user_id, window_start, window_end
        ORDER BY user_id, window_start;
        """,
        [
            ("1", "2026-01-01 00:00:00", "2026-01-01 00:14:00", "2"),
            ("1", "2026-01-01 00:20:00", "2026-01-01 00:30:00", "1"),
            ("2", "2026-01-01 00:02:00", "2026-01-01 00:12:00", "1"),
        ],
    ),
    (
        "temporal_join_asof",
        """
        SELECT o.order_id, o.amount * r.rate AS usd_amount
        FROM orders AS o
        LEFT JOIN rates FOR SYSTEM_TIME AS OF o.order_time AS r
          ON o.currency = r.currency
        ORDER BY o.order_id;
        """,
        [
            ("1", "200"),
            ("2", "400"),
            ("3", "150"),
            ("4", "1200"),
            ("5", "NULL"),
        ],
    ),
    (
        "proctime_lookup_join",
        """
        SELECT o.order_id, u.name
        FROM orders AS o
        INNER JOIN dim_users FOR SYSTEM_TIME AS OF o.proc_time AS u
          ON o.user_id = u.id
        ORDER BY o.order_id;
        """,
        [
            ("1", "alice"),
            ("2", "alice"),
            ("3", "alice"),
            ("4", "bob"),
            ("5", "bob"),
        ],
    ),
    (
        "dedup_keep_last",
        """
        SELECT user_id, order_id, amount
        FROM (
          SELECT user_id, order_id, amount,
                 ROW_NUMBER() OVER (PARTITION BY user_id ORDER BY order_time DESC, order_id DESC) AS __rn
          FROM orders
        ) AS t
        WHERE __rn = 1
        ORDER BY user_id;
        """,
        [
            ("10", "3", "50"),
            ("20", "5", "400"),
        ],
    ),
    (
        "match_recognize_seq",
        """
        SELECT symbol, start_price, drop_price
        FROM ticker
        MATCH_RECOGNIZE (
          PARTITION BY symbol
          ORDER BY rowtime ASC
          MEASURES
            A.price AS start_price,
            B.price AS drop_price
          ONE ROW PER MATCH
          AFTER MATCH SKIP PAST LAST ROW
          PATTERN (A B)
          WITHIN INTERVAL '10' MINUTE
          DEFINE
            A AS A.price > 100,
            B AS B.price < A.price
        ) AS m
        ORDER BY symbol;
        """,
        [
            ("ACME", "120", "90"),
        ],
    ),
    (
        "unnest_and_ifnull",
        """
        SELECT u.id, t.tag, IFNULL(u.nick, 'anon') AS nick
        FROM users AS u
        CROSS JOIN UNNEST(u.tags) AS t(tag)
        ORDER BY u.id, t.tag;
        """,
        [
            ("1", "a", "anon"),
            ("1", "b", "anon"),
            ("2", "c", "bobby"),
        ],
    ),
]


def convert(src: str, dst: str, sql: str) -> str:
    p = subprocess.run([str(BIN), "--stream-sql", src, dst], input=sql, text=True, capture_output=True)
    if p.returncode != 0:
        raise RuntimeError(f"convert {src}->{dst} failed: {p.stderr}")
    return p.stdout


def norm_cell(v: str) -> str:
    v = v.strip()
    if v == "" or v.upper() == "NULL":
        return "NULL"
    # Strip trailing +00 timezone suffix from Postgres TIMESTAMPTZ
    if len(v) == 22 and v.endswith("+00"):
        v = v[:-3]
    return v


def run_pg(queries: list[tuple[str, str]]) -> dict[str, list[tuple[str, ...]]]:
    script = [PG_SETUP]
    for name, sql in queries:
        script.append(f"SELECT '__MARKER__:{name}';")
        script.append(sql)
    full = "\n".join(script)
    p = subprocess.run(
        ["docker", "exec", "-i", PG_CONTAINER, "psql", "-U", "postgres", "-d", "postgres",
         "-v", "ON_ERROR_STOP=1", "-t", "-A", "-F", "\t", "-P", "null=NULL"],
        input=full, text=True, capture_output=True,
    )
    if p.returncode != 0:
        raise RuntimeError(f"PostgreSQL execution failed:\n{p.stderr}\n{p.stdout}")
    results = {}
    cur = None
    for line in p.stdout.splitlines():
        if line.startswith("__MARKER__:"):
            cur = line.split(":", 1)[1].strip()
            results[cur] = []
        elif cur is not None and line.strip():
            results[cur].append(tuple(norm_cell(c) for c in line.split("\t")))
    return results


def run_spark(queries: list[tuple[str, str]]) -> dict[str, list[tuple[str, ...]]]:
    with tempfile.TemporaryDirectory(prefix="stream_sql_spark_") as tmp:
        script = [SPARK_SETUP]
        for name, sql in queries:
            script.append(f"SELECT '__MARKER__:{name}';")
            script.append(sql)
        sql_file = Path(tmp) / "run.sql"
        sql_file.write_text("\n".join(script), encoding="utf-8")
        docker_img = os.environ.get("SPARK_DOCKER_IMAGE", "apache/spark:3.5.8")
        if os.environ.get("SPARK_HOME"):
            cmd = [
                SPARK_SQL, "-S",
                "--conf", "spark.sql.session.timeZone=UTC",
                "--conf", "spark.ui.enabled=false",
                "--conf", f"spark.sql.warehouse.dir={tmp}/warehouse",
                "--conf", f"javax.jdo.option.ConnectionURL=jdbc:derby:;databaseName={tmp}/metastore_db;create=true",
                "-f", str(sql_file),
            ]
        else:
            cmd = [
                "docker", "run", "--rm",
                "-v", f"{tmp}:/work",
                docker_img,
                "/opt/spark/bin/spark-sql", "-S",
                "--conf", "spark.sql.session.timeZone=UTC",
                "--conf", "spark.ui.enabled=false",
                "--conf", "spark.sql.warehouse.dir=/work/warehouse",
                "--conf", "javax.jdo.option.ConnectionURL=jdbc:derby:;databaseName=/work/metastore_db;create=true",
                "-f", "/work/run.sql",
            ]
        p = subprocess.run(cmd, cwd=tmp, text=True, capture_output=True)
        if p.returncode != 0:
            raise RuntimeError(f"Spark execution failed:\n{p.stderr}\n{p.stdout}")
        results = {}
        cur = None
        for line in p.stdout.splitlines():
            if line.startswith("__MARKER__:"):
                cur = line.split(":", 1)[1].strip()
                results[cur] = []
            elif cur is not None and line.strip() and not line.startswith("Time taken:"):
                results[cur].append(tuple(norm_cell(c) for c in line.split("\t")))
        return results


def main():
    pg_queries = []
    spark_queries = []
    for name, flink_sql, _ in CASES:
        pg_queries.append((name, convert("flink", "postgres", flink_sql)))
        spark_queries.append((name, convert("flink", "spark", flink_sql)))

    print("Running de-event-streamed queries on live PostgreSQL 16...")
    pg_res = run_pg(pg_queries)
    print("Running de-event-streamed queries on live Apache Spark...")
    spark_res = run_spark(spark_queries)

    failures = 0
    for name, _, expected in CASES:
        pg_rows = pg_res.get(name, [])
        sp_rows = spark_res.get(name, [])
        ok_pg = pg_rows == expected
        ok_sp = sp_rows == expected
        if ok_pg and ok_sp:
            print(f"PASS [{name}] (PG == Spark == Flink expected: {len(expected)} rows)")
        else:
            failures += 1
            print(f"FAIL [{name}]:")
            print(f"  expected: {expected}")
            print(f"  postgres: {pg_rows}")
            print(f"  spark:    {sp_rows}")

    if failures:
        sys.exit(f"{failures} live execution conformance failures")
    print(f"\nAll {len(CASES)}/{len(CASES)} live differential execution tests PASSED (PostgreSQL 16 == Apache Spark == Flink expected)!")


if __name__ == "__main__":
    main()
