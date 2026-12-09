# StreamSql Conformance Inventory (Flink SQL ↔ Spark SQL ↔ PostgreSQL)

Generated automatically by `tools/stream_sql_inventory.py` against pinned upstream corpora:

- **Apache Flink `release-1.20.6`** (`d0c1816e2f3c2b3f9de782e093e231d04409369a`): 1207 streaming planner SQL cases across 47 XML suites, 206 built-in functions
- **Apache Flink `release-2.3.1`** (`ae887b4ee203565e859a7008a23dd4b86a6bbcfc` — separate Flink 2.x track): 1422 streaming planner SQL cases across 54 XML suites, 256 built-in functions
- **Apache Spark `v3.5.8`** (`5a48a37b2dbd7b51e3640cd1d947438459556cc6`): 10661 golden SQL statements across 234 `.sql` files (10007 `SELECT`/`WITH`/`CREATE`/`INSERT`/`SET`), 415 built-in functions

## 1. Corpus Parse & Transform Baseline

| Track / Direction | Corpus | Passed | Total | Pass Rate |
|---|---|---:|---:|---:|
| `flink -> spark` | Flink 1.20.6 -> Spark | 1207 | 1207 | 100.0% |
| `flink -> postgres` | Flink 1.20.6 -> Postgres | 1207 | 1207 | 100.0% |
| `flink -> spark` | Flink 2.3.1 -> Spark | 1422 | 1422 | 100.0% |
| `flink -> postgres` | Flink 2.3.1 -> Postgres | 1422 | 1422 | 100.0% |
| `spark -> flink` | Spark (valid SELECT/DDL/DML) -> Flink | 9843 | 9957 | 98.9% |
| `spark -> flink` | Spark (SELECT/DDL/DML) -> Flink | 9893 | 10007 | 98.9% |
| `spark -> flink` | Spark (all) -> Flink | 9902 | 10661 | 92.9% |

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

## 2b. Flink 2.3.1 Streaming SQL Breakdown (New & Changed Suites vs. 1.20.6)

| Flink 2.3.1 Planner Suite | Passed | Total | Pass Rate |
|---|---:|---:|---:|
| `agg/WindowAggregateTest.xml` | 120 | 120 | 100.0% |
| `NonDeterministicDagTest.xml` | 105 | 105 | 100.0% |
| `join/SemiAntiJoinTest.xml` | 81 | 81 | 100.0% |
| `agg/DistinctAggregateTest.xml` | 72 | 72 | 100.0% |
| `DeltaJoinTest.xml` | 70 | 70 | 100.0% |
| `MultiJoinTest.xml` | 59 | 59 | 100.0% |
| `SortLimitTest.xml` | 59 | 59 | 100.0% |
| `join/JoinReorderTest.xml` | 50 | 50 | 100.0% |
| `join/JoinTest.xml` | 47 | 47 | 100.0% |
| `MLPredictTableFunctionTest.xml` | 46 | 46 | 100.0% |
| `CalcTest.xml` | 37 | 37 | 100.0% |
| `join/WindowJoinTest.xml` | 37 | 37 | 100.0% |
| `agg/GroupingSetsTest.xml` | 36 | 36 | 100.0% |
| `LimitTest.xml` | 34 | 34 | 100.0% |
| `LimitableSourceTest.xml` | 34 | 34 | 100.0% |
| `RankTest.xml` | 34 | 34 | 100.0% |
| `TableScanTest.xml` | 30 | 30 | 100.0% |
| `UnnestTest.xml` | 28 | 28 | 100.0% |
| `join/LookupJoinTest.xml` | 28 | 28 | 100.0% |
| `agg/OverAggregateTest.xml` | 27 | 27 | 100.0% |
| `agg/GroupWindowTest.xml` | 25 | 25 | 100.0% |
| `SubplanReuseTest.xml` | 23 | 23 | 100.0% |
| `agg/AggregateTest.xml` | 23 | 23 | 100.0% |
| `join/IntervalJoinTest.xml` | 23 | 23 | 100.0% |
| `ProcessTableFunctionTest.xml` | 22 | 22 | 100.0% |
| `ChangelogNormalizeOptimizationTest.xml` | 21 | 21 | 100.0% |
| `PartitionableSourceTest.xml` | 21 | 21 | 100.0% |
| `WindowTableFunctionTest.xml` | 21 | 21 | 100.0% |
| `join/TemporalJoinTest.xml` | 20 | 20 | 100.0% |
| `agg/IncrementalAggregateTest.xml` | 18 | 18 | 100.0% |
| `TableSourceTest.xml` | 17 | 17 | 100.0% |
| `RelTimeIndicatorConverterTest.xml` | 15 | 15 | 100.0% |
| `MiniBatchIntervalInferTest.xml` | 13 | 13 | 100.0% |
| `SetOperatorsTest.xml` | 12 | 12 | 100.0% |
| `SourceWatermarkTest.xml` | 12 | 12 | 100.0% |
| `VectorSearchTableFunctionTest.xml` | 11 | 11 | 100.0% |
| `WindowRankTest.xml` | 11 | 11 | 100.0% |
| `CalcMergeTest.xml` | 9 | 9 | 100.0% |
| `SortTest.xml` | 9 | 9 | 100.0% |
| `FilterableSourceTest.xml` | 7 | 7 | 100.0% |
| `WindowDeduplicateTest.xml` | 7 | 7 | 100.0% |
| `agg/TwoStageAggregateTest.xml` | 7 | 7 | 100.0% |
| `ModifiedMonotonicityTest.xml` | 6 | 6 | 100.0% |
| `MatchRecognizeTest.xml` | 5 | 5 | 100.0% |
| `DynamicFunctionPlanTest.xml` | 4 | 4 | 100.0% |
| `PartitionableSinkTest.xml` | 4 | 4 | 100.0% |
| `UnionTest.xml` | 4 | 4 | 100.0% |
| `ValuesTest.xml` | 4 | 4 | 100.0% |
| `join/TemporalFunctionJoinTest.xml` | 4 | 4 | 100.0% |
| `ToChangelogTest.xml` | 3 | 3 | 100.0% |
| `FromChangelogTest.xml` | 2 | 2 | 100.0% |
| `LegacyTableFactoryTest.xml` | 2 | 2 | 100.0% |
| `TableSinkTest.xml` | 2 | 2 | 100.0% |
| `InsertIntoValuesTest.xml` | 1 | 1 | 100.0% |

## 3. Top Parse/Transform Gaps Ranked by Frequency

### 3a. Apache Flink `release-1.20.6` (`flink -> spark`) & `release-2.3.1` (`flink2 -> spark`)

**Zero parse/transform failures** on both Flink `release-1.20.6` (1,207/1,207) and Flink `release-2.3.1` (1,422/1,422)!

### 3b. Apache Spark `v3.5.8` (`SELECT`/`DDL`/`DML` → `flink`)

| Rank | Count | Error Signature | Example File & Snippet |
|---:|---:|---|---|
| 1 | 6 | `expected ')' (near 'string')` | `transform.sql`: `SELECT a, b, decode(c, 'UTF-8'), d, e, f, g, h, i, j, k, l FROM ( SELECT TRANSFORM(a, b, c, d, e, f, g, h, i, ` |
| 2 | 6 | `expected keyword 'SELECT' (near 'FORMAT')` | `transform.sql`: `SELECT TRANSFORM(a, b, c, null) ROW FORMAT DELIMITED FIELDS TERMINATED BY '@' LINES TERMINATED BY '\n' NULL DE` |
| 3 | 3 | `expected identifier (near 'v')` | `identifier-clause.sql`: `CREATE OR REPLACE VIEW IDENTIFIER('v')(c1) AS VALUES(1)` |
| 4 | 3 | `expected keyword 'SELECT' (near '12:11:10')` | `interval.sql`: `select interval '10-9' year to month '12:11:10' hour to second` |
| 5 | 2 | `expected keyword 'SELECT' (near 'CLUSTERED')` | `describe.sql`: `CREATE TABLE t (a STRING, b INT, c STRING, d STRING) USING parquet OPTIONS (a '1', b '2', password 'password')` |
| 6 | 2 | `near 'ROLLUP': expected keyword 'SELECT'` | `grouping_set.sql`: `SELECT a, b, c, count(d) FROM grouping GROUP BY WITH ROLLUP` |
| 7 | 2 | `near 'CUBE': expected keyword 'SELECT'` | `grouping_set.sql`: `SELECT a, b, c, count(d) FROM grouping GROUP BY WITH CUBE` |
| 8 | 2 | `expected identifier (near 'ta')` | `identifier-clause.sql`: `INSERT INTO IDENTIFIER('ta' \|\| 'b') VALUES(1)` |
| 9 | 2 | `expected keyword 'SELECT' (near 'c1')` | `identifier-clause.sql`: `SELECT IDENTIFIER('abs')(c1) FROM VALUES(-1) AS T(c1)` |
| 10 | 2 | `expected identifier (near 'a.b.c')` | `identifier-clause.sql`: `CREATE TABLE IDENTIFIER('a.b.c')(c1 INT) USING csv` |
| 11 | 2 | `expected identifier (near 't2')` | `identifier-clause.sql`: `create table identifier('t2') using csv as (select my_col from (values (1), (2), (1) as (my_col)) group by 1)` |
| 12 | 2 | `expected ')' (near '(')` | `identifier-clause.sql`: `SELECT T1.c1 FROM VALUES(1) AS T1(c1) JOIN VALUES(1) AS T2(c1) USING (IDENTIFIER('c1'))` |
| 13 | 2 | `expected keyword 'SELECT' (near '.')` | `identifier-clause.sql`: `SELECT * FROM IDENTIFIER('s').IDENTIFIER('tab')` |
| 14 | 2 | `expected SQL type name (near 'c1')` | `identifier-clause.sql`: `CREATE OR REPLACE VIEW v(IDENTIFIER('c1')) AS VALUES(1)` |
| 15 | 2 | `expected keyword 'SELECT' (near '3')` | `interval.sql`: `select interval 4 month 2 weeks 3 microseconds * 1.5` |
| 16 | 2 | `expected keyword 'SELECT' (near '9')` | `interval.sql`: `select interval 1 year 2 month 3 week 4 day 5 hour 6 minute 7 seconds 8 millisecond 9 microsecond` |
| 17 | 2 | `expected keyword 'SELECT' (near '25')` | `interval.sql`: `select interval '30' year '25' month '-100' day '40' hour '80' minute '299.889987299' second` |
| 18 | 2 | `expected keyword 'SELECT' (near '2-1')` | `interval.sql`: `select interval '10-9' year to month '2-1' year to month` |
| 19 | 2 | `expected keyword 'SELECT' (near '1')` | `interval.sql`: `select interval '10-9' year to month '1' year` |
| 20 | 2 | `near 'SORT': expected keyword 'SELECT'` | `order-by-ordinal.sql`: `select * from data sort by 1 desc` |

## 4. Built-in Function Inventory

| Metric | Count |
|---|---:|
| Flink 1.20.6 `BuiltInFunctionDefinitions` | 206 |
| Flink 2.3.1 `BuiltInFunctionDefinitions` | 256 |
| Spark 3.5.8 `FunctionRegistry` | 415 |
| Exact name overlap (Flink 1.20 ∩ Spark) | 108 |
| Exact name overlap (Flink 2.3 ∩ Spark) | 125 |
| Flink-only built-ins | 98 |
| Spark-only built-ins | 307 |
| Explicitly rewritten in `Transform.lean` | 42 |

**Sample Flink-only functions needing dialect mapping or passthrough review (first 40 of 98):**

`$hashcode$1`, `$replicate_rows$1`, `$unnest_rows$1`, `agg_decimal_minus`, `agg_decimal_plus`, `array_concat`, `array_reverse`, `array_slice`, `as`, `asc`, `at`, `between`, `charlength`, `collect`, `converttz`, `current_watermark`, `currentdatabase`, `currentdate`, `currentrowtimestamp`, `currenttime`, `currenttimestamp`, `dateformat`, `desc`, `distinct`, `divide`, `element`, `end`, `equals`, `frombase64`, `fromunixtime`, `greaterthan`, `greaterthanorequal`, `hive_agg_decimal_plus`, `ifthenelse`, `is_json`, `isfalse`, `isnotfalse`, `isnottrue`, `istrue`, `json_array`

**Sample Spark-only functions needing dialect mapping or passthrough review (first 40 of 307):**

`!`, `%`, `&`, `*`, `+`, `-`, `/`, `<`, `<=`, `<=>`, `=`, `==`, `>`, `>=`, `^`, `acosh`, `add_months`, `aes_decrypt`, `aes_encrypt`, `aggregate`, `any`, `any_value`, `approx_count_distinct`, `approx_percentile`, `array_compact`, `array_insert`, `array_repeat`, `array_size`, `arrays_overlap`, `arrays_zip`, `asinh`, `assert_true`, `atanh`, `base64`, `bit_and`, `bit_count`, `bit_get`, `bit_length`, `bit_or`, `bit_xor`

## 5. Streaming Operator, Proof & Live Engine Conformance Matrix

Live differential execution verified by `tools/stream_sql_equiv.py` (**13/13 PASS**: 3-way `Apache Flink == Apache Spark 3.5.8 == PostgreSQL 16` + reverse `Spark 3.5.8 -> Apache Flink`).

| Feature / Operator | Parsed | De-streamed (Spark) | De-streamed (PG) | Spark→Flink | Lean Proof | Live Engine Verified |
|---|---|---|---|---|---|---|
| `TUMBLE` Windowing TVF | Yes | Yes (`window(...)`) | Yes (epoch floor) | Yes (from `window()`) | Model + AST (`deStream_ast_tumble_sound`) | 3-WAY + REVERSE PASS (`Flink == Spark == PG16`) |
| `HOP` Windowing TVF | Yes | Yes (`explode(sequence)`) | Yes (`generate_series`) | Yes (from `window()`) | Model + AST (`deStream_ast_hop_sound`) | 3-WAY + REVERSE PASS (`Flink == Spark == PG16`) |
| `CUMULATE` Windowing TVF | Yes | Yes (`explode(sequence)`) | Yes (`generate_series`) | No | Model + AST (`deStream_ast_cumulate_sound`) | 3-WAY PASS (`Flink == Spark == PG16`) |
| `SESSION` Windowing TVF | Yes | Yes (`LAG` + `SUM`) | Yes (`LAG` + `SUM`) | No | Gap step proved | 2-WAY PASS (`Spark == PG16 == Flink ref`) |
| Legacy `GROUP BY TUMBLE/HOP/...` | Yes | Yes | Yes | N/A | Via `tumble` proof | Covered via `tumble_tvf` |
| Event-time `FOR SYSTEM_TIME AS OF` | Yes | Yes (`__probe_row_id` + qualifier rewrite) | Yes (`__probe_row_id` + qualifier rewrite) | No | Model + AST (`deStream_ast_leftTemporalJoin_sound`) | 2-WAY PASS (`Spark == PG16 == Flink ref`) |
| Processing-time Lookup Join | Yes | Yes (regular `JOIN`) | Yes (regular `JOIN`) | N/A | Trivial | 2-WAY PASS (`Spark == PG16 == Flink ref`) |
| Interval Join | Yes | Yes (batch `JOIN`) | Yes (batch `JOIN`) | Yes | Identity | Native batch SQL |
| Deduplication (`ROW_NUMBER() = 1`) | Yes | Yes (subquery or `QUALIFY`) | Yes (subquery) | Yes (`QUALIFY`→subquery) | Proved (`qualify_subquery_equiv`) | 3-WAY PASS (`Flink == Spark == PG16`) |
| Top-N (`ROW_NUMBER() <= k`) | Yes | Yes | Yes | Yes | Via `qualify_subquery_equiv` | Covered via `dedup_keep_last` |
| `MATCH_RECOGNIZE` (fixed seq) | Yes | Yes (`LEAD`) | Yes (`LEAD`) | No | No | 2-WAY PASS (`Spark == PG16 == Flink ref`) |
| `MATCH_RECOGNIZE` (quantified/NFA) | Yes | Rejected in strict mode (`deStreamScriptChecked`) | Rejected in strict mode | No | N/A | Explicitly rejected in strict mode |
| `UNNEST` ↔ `LATERAL VIEW explode` | Yes | Yes | Yes (`LATERAL unnest`) | Yes | No | 3-WAY + REVERSE PASS (`Flink == Spark == PG16`) |
| `RLIKE` ↔ `REGEXP(a, pat)` ↔ `~` | Yes | Yes (`RLIKE`) | Yes (`~`) | Yes (`REGEXP(a, pat)`) | N/A | REVERSE PASS (`Spark == Flink`) |
| DDL (`WATERMARK`, Kafka `WITH`, `PROCTIME`) | Yes | Yes (`USING parquet`) | Yes (`PRIMARY KEY`) | Yes (watermark inject) | No | Unit tested |
| Streaming Hints (`STATE_TTL`, `LOOKUP`, `BROADCAST`) | Yes | Yes (strips Flink-only) | Yes (strips all) | Preserved | No | Unit tested |
