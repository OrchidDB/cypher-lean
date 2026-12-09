# StreamSql Conformance Inventory (Flink SQL ↔ Spark SQL ↔ PostgreSQL)

Generated automatically by `tools/stream_sql_inventory.py` against pinned upstream corpora:

- **Apache Flink `release-1.20.6`** (`d0c1816e2f3c2b3f9de782e093e231d04409369a`): 1207 streaming planner SQL cases across 47 XML suites, 206 built-in functions
- **Apache Spark `v3.5.8`** (`5a48a37b2dbd7b51e3640cd1d947438459556cc6`): 10661 golden SQL statements across 234 `.sql` files (10007 `SELECT`/`WITH`/`CREATE`/`INSERT`/`SET`), 415 built-in functions

## 1. Corpus Parse & Transform Baseline

| Direction | Corpus | Passed | Total | Pass Rate |
|---|---|---:|---:|---:|
| `flink -> spark` | Flink -> Spark | 1207 | 1207 | 100.0% |
| `flink -> postgres` | Flink -> Postgres | 1207 | 1207 | 100.0% |
| `spark -> flink` | Spark (SELECT/DDL/DML) -> Flink | 9508 | 10007 | 95.0% |
| `spark -> flink` | Spark (all) -> Flink | 9517 | 10661 | 89.3% |

> Note: These numbers measure **parse + IR transform + target SQL render** coverage. Live row-for-row execution conformance against Flink, Spark, and PostgreSQL is tracked separately in Section 5.

## 2. Flink Streaming SQL Breakdown by Planner Suite (`flink -> spark`)

| Flink Planner Suite | Passed | Total | Pass Rate |
|---|---:|---:|---:|
| `agg/WindowAggregateTest.xml` | 120 | 120 | 100.0% |
| `NonDeterministicDagTest.xml` | 105 | 105 | 100.0% |
| `join/SemiAntiJoinTest.xml` | 81 | 81 | 100.0% |
| `agg/DistinctAggregateTest.xml` | 72 | 72 | 100.0% |
| `SortLimitTest.xml` | 59 | 59 | 100.0% |
| `join/LookupJoinTest.xml` | 52 | 52 | 100.0% |
| `join/JoinReorderTest.xml` | 50 | 50 | 100.0% |
| `join/JoinTest.xml` | 47 | 47 | 100.0% |
| `join/WindowJoinTest.xml` | 37 | 37 | 100.0% |
| `agg/GroupingSetsTest.xml` | 35 | 35 | 100.0% |
| `LimitTest.xml` | 34 | 34 | 100.0% |
| `LimitableSourceTest.xml` | 34 | 34 | 100.0% |
| `RankTest.xml` | 31 | 31 | 100.0% |
| `TableScanTest.xml` | 31 | 31 | 100.0% |
| `CalcTest.xml` | 27 | 27 | 100.0% |
| `agg/GroupWindowTest.xml` | 25 | 25 | 100.0% |
| `LegacyTableSourceTest.xml` | 24 | 24 | 100.0% |
| `join/IntervalJoinTest.xml` | 24 | 24 | 100.0% |
| `SubplanReuseTest.xml` | 23 | 23 | 100.0% |
| `PartitionableSourceTest.xml` | 21 | 21 | 100.0% |
| `agg/AggregateTest.xml` | 21 | 21 | 100.0% |
| `WindowTableFunctionTest.xml` | 20 | 20 | 100.0% |
| `join/TemporalJoinTest.xml` | 20 | 20 | 100.0% |
| `agg/OverAggregateTest.xml` | 19 | 19 | 100.0% |
| `agg/IncrementalAggregateTest.xml` | 18 | 18 | 100.0% |
| `TableSourceTest.xml` | 17 | 17 | 100.0% |
| `RelTimeIndicatorConverterTest.xml` | 14 | 14 | 100.0% |
| `MiniBatchIntervalInferTest.xml` | 13 | 13 | 100.0% |
| `UnnestTest.xml` | 13 | 13 | 100.0% |
| `SetOperatorsTest.xml` | 12 | 12 | 100.0% |
| `WindowRankTest.xml` | 11 | 11 | 100.0% |
| `DeduplicateTest.xml` | 10 | 10 | 100.0% |
| `CalcMergeTest.xml` | 9 | 9 | 100.0% |
| `FilterableSourceTest.xml` | 9 | 9 | 100.0% |
| `SortTest.xml` | 9 | 9 | 100.0% |
| `SourceWatermarkTest.xml` | 9 | 9 | 100.0% |
| `WindowDeduplicateTest.xml` | 7 | 7 | 100.0% |
| `agg/TwoStageAggregateTest.xml` | 7 | 7 | 100.0% |
| `ModifiedMonotonicityTest.xml` | 6 | 6 | 100.0% |
| `PartitionableSinkTest.xml` | 6 | 6 | 100.0% |
| `MatchRecognizeTest.xml` | 5 | 5 | 100.0% |
| `DynamicFunctionPlanTest.xml` | 4 | 4 | 100.0% |
| `UnionTest.xml` | 4 | 4 | 100.0% |
| `ValuesTest.xml` | 4 | 4 | 100.0% |
| `join/TemporalFunctionJoinTest.xml` | 4 | 4 | 100.0% |
| `LegacyTableFactoryTest.xml` | 2 | 2 | 100.0% |
| `TableSinkTest.xml` | 2 | 2 | 100.0% |

## 3. Top Parse/Transform Gaps Ranked by Frequency

### 3a. Apache Flink `release-1.20.6` (`flink -> spark`)

| Rank | Count | Error Signature | Example Suite & Snippet |
|---:|---:|---|---|

### 3b. Apache Spark `v3.5.8` (`SELECT`/`DDL`/`DML` → `flink`)

| Rank | Count | Error Signature | Example File & Snippet |
|---:|---:|---|---|
| 1 | 23 | `near 'USING': expected keyword 'SELECT'` | `transform.sql`: `SELECT TRANSFORM(a) USING 'cat' AS (a) FROM t` |
| 2 | 16 | `expected keyword 'AS' (near '')` | `group-analytics.sql`: `SELECT a + b, b, SUM(a - b) FROM testData GROUP BY a + b, b WITH CUBE` |
| 3 | 14 | `expected keyword 'SELECT' (near 'a')` | `identifier-clause.sql`: `SELECT map('a', 1).IDENTIFIER('a') FROM VALUES(1) AS T(c1)` |
| 4 | 14 | `expected keyword 'SELECT' (near 'xx1')` | `postgreSQL/join.sql`: `select * from (x left join y on (x1 = y1)) left join x xx(xx1,xx2) on (x1 = xx1)` |
| 5 | 12 | `expected keyword 'SELECT' (near 'AS')` | `column-resolution-aggregate.sql`: `CREATE TEMPORARY VIEW v1 AS VALUES (1, 1, 1), (2, 2, 1) AS t(a, b, k)` |
| 6 | 12 | `expected keyword 'SELECT' (near '#')` | `ilike.sql`: `select 'Addb' ilike 'a%#%b' escape '#'` |
| 7 | 12 | `expected keyword 'SELECT' (near 'ZONE')` | `timezone.sql`: `SET TIME ZONE 'Asia/Hong_Kong'` |
| 8 | 11 | `expected keyword 'SELECT' (near '$')` | `ilike.sql`: `select 'Addb' ilike 'A%$%b' escape '$'` |
| 9 | 9 | `expected ')' (near '2005-01-01')` | `group-by-filter.sql`: `CREATE OR REPLACE TEMPORARY VIEW EMP AS SELECT * FROM VALUES (100, "emp 1", date "2005-01-01", 100.00D, 10), (` |
| 10 | 9 | `expected keyword 'SELECT' (near 'j')` | `postgreSQL/create_view.sql`: `create view v1a as select * from (tt2 natural join tt3) j` |
| 11 | 9 | `near 'NULLS': expected keyword 'SELECT'` | `window.sql`: `SELECT content, id, v, lead(v, 0) IGNORE NULLS OVER w lead_0, lead(v, 1) IGNORE NULLS OVER w lead_1, lead(v, 2` |
| 12 | 8 | `expected TABLE or VIEW after CREATE (near 'DATABASE')` | `columnresolution-negative.sql`: `CREATE DATABASE mydb1` |
| 13 | 8 | `expected ')' (near 'SETS')` | `group-analytics.sql`: `SELECT a, b, count(1) FROM testData GROUP BY a, GROUPING SETS(GROUPING SETS((a, b), (a), ()))` |
| 14 | 8 | `expected ')' (near '2003-01-01')` | `group-by-filter.sql`: `SELECT dept_id, SUM(salary) FILTER (WHERE hiredate > date "2003-01-01") FROM emp GROUP BY dept_id` |
| 15 | 8 | `expected keyword 'SELECT' (near '1')` | `interval.sql`: `select -interval -1 month 1 day -1 second` |
| 16 | 7 | `expected TABLE or VIEW after CREATE (near 'SCHEMA')` | `double-quoted-identifiers.sql`: `CREATE SCHEMA "myschema"` |
| 17 | 7 | `expected ')' (near 'as')` | `higher-order-functions.sql`: `select aggregate(ys, (0 as sum, 0 as n), (acc, x) -> (acc.sum + x, acc.n + 1), acc -> acc.sum / acc.n) as v fr` |
| 18 | 7 | `expected TABLE or VIEW after CREATE (near 'FUNCTION')` | `identifier-clause.sql`: `CREATE FUNCTION IDENTIFIER('ident.' \|\| 'myDoubleAvg') AS 'test.org.apache.spark.sql.MyDoubleAvg'` |
| 19 | 6 | `expected ')' (near 'year')` | `cast.sql`: `SELECT CAST("interval '3-1' year to month" AS interval year to month)` |
| 20 | 6 | `expected keyword 'SELECT' (near 'tbl')` | `except.sql`: `CREATE OR REPLACE TEMPORARY VIEW t3 AS VALUES (decimal(1)) tbl(v)` |

## 4. Built-in Function Inventory

| Metric | Count |
|---|---:|
| Flink `BuiltInFunctionDefinitions` (`release-1.20.6`) | 206 |
| Spark `FunctionRegistry` (`v3.5.8`) | 415 |
| Exact name overlap (Flink ∩ Spark) | 108 |
| Flink-only built-ins | 98 |
| Spark-only built-ins | 307 |
| Explicitly rewritten in `Transform.lean` | 42 |

**Sample Flink-only functions needing dialect mapping or passthrough review (first 40 of 98):**

`$hashcode$1`, `$replicate_rows$1`, `$unnest_rows$1`, `agg_decimal_minus`, `agg_decimal_plus`, `array_concat`, `array_reverse`, `array_slice`, `as`, `asc`, `at`, `between`, `charlength`, `collect`, `converttz`, `current_watermark`, `currentdatabase`, `currentdate`, `currentrowtimestamp`, `currenttime`, `currenttimestamp`, `dateformat`, `desc`, `distinct`, `divide`, `element`, `end`, `equals`, `frombase64`, `fromunixtime`, `greaterthan`, `greaterthanorequal`, `hive_agg_decimal_plus`, `ifthenelse`, `is_json`, `isfalse`, `isnotfalse`, `isnottrue`, `istrue`, `json_array`

**Sample Spark-only functions needing dialect mapping or passthrough review (first 40 of 307):**

`!`, `%`, `&`, `*`, `+`, `-`, `/`, `<`, `<=`, `<=>`, `=`, `==`, `>`, `>=`, `^`, `acosh`, `add_months`, `aes_decrypt`, `aes_encrypt`, `aggregate`, `any`, `any_value`, `approx_count_distinct`, `approx_percentile`, `array_compact`, `array_insert`, `array_repeat`, `array_size`, `arrays_overlap`, `arrays_zip`, `asinh`, `assert_true`, `atanh`, `base64`, `bit_and`, `bit_count`, `bit_get`, `bit_length`, `bit_or`, `bit_xor`

## 5. Streaming Operator, Proof & Live Engine Conformance Matrix

Live differential execution verified by `tools/stream_sql_equiv.py` (**9/9 PASS**: PostgreSQL 16 == Apache Spark 3.5.8 == Flink quiescent reference).

| Feature / Operator | Parsed | De-streamed (Spark) | De-streamed (PG) | Spark→Flink | Lean Proof | Live Engine Verified (PG16 + Spark 3.5.8) |
|---|---|---|---|---|---|---|
| `TUMBLE` Windowing TVF | Yes | Yes (`window(...)`) | Yes (epoch floor) | Yes (from `window()`) | Model + AST (`deStream_ast_tumble_sound`) | PASS (`tumble_tvf`) |
| `HOP` Windowing TVF | Yes | Yes (`explode(sequence)`) | Yes (`generate_series`) | Yes (from `window()`) | Proved (`deStream_hop_*`) | PASS (`hop_tvf`) |
| `CUMULATE` Windowing TVF | Yes | Yes (`explode(sequence)`) | Yes (`generate_series`) | No | Proved (`deStream_cumulate_*`) | PASS (`cumulate_tvf`) |
| `SESSION` Windowing TVF | Yes | Yes (`LAG` + `SUM`) | Yes (`LAG` + `SUM`) | No | Gap step proved | PASS (`session_tvf`) |
| Legacy `GROUP BY TUMBLE/HOP/...` | Yes | Yes | Yes | N/A | Via `tumble` proof | Covered via `tumble_tvf` |
| Event-time `FOR SYSTEM_TIME AS OF` | Yes | Yes (`__probe_row_id` + qualifier rewrite) | Yes (`__probe_row_id` + qualifier rewrite) | No | Model + AST (`deStream_ast_leftTemporalJoin_sound`) | PASS (`temporal_join_asof`) |
| Processing-time Lookup Join | Yes | Yes (regular `JOIN`) | Yes (regular `JOIN`) | N/A | Trivial | PASS (`proctime_lookup_join`) |
| Interval Join | Yes | Yes (batch `JOIN`) | Yes (batch `JOIN`) | Yes | Identity | Native batch SQL |
| Deduplication (`ROW_NUMBER() = 1`) | Yes | Yes (subquery or `QUALIFY`) | Yes (subquery) | Yes (`QUALIFY`→subquery) | Proved (`qualify_subquery_equiv`) | PASS (`dedup_keep_last`) |
| Top-N (`ROW_NUMBER() <= k`) | Yes | Yes | Yes | Yes | Via `qualify_subquery_equiv` | Covered via `dedup_keep_last` |
| `MATCH_RECOGNIZE` (fixed seq) | Yes | Yes (`LEAD`) | Yes (`LEAD`) | No | No | PASS (`match_recognize_seq`) |
| `MATCH_RECOGNIZE` (quantified/NFA) | Yes | Heuristic only | Heuristic only | No | No | No |
| `UNNEST` ↔ `LATERAL VIEW explode` | Yes | Yes | Yes (`LATERAL unnest`) | Yes | No | PASS (`unnest_and_ifnull`) |
| DDL (`WATERMARK`, Kafka `WITH`, `PROCTIME`) | Yes | Yes (`USING parquet`) | Yes (`PRIMARY KEY`) | Yes (watermark inject) | No | Unit tested |
| Streaming Hints (`STATE_TTL`, `LOOKUP`, `BROADCAST`) | Yes | Yes (strips Flink-only) | Yes (strips all) | Preserved | No | Unit tested |
