# StreamSql Conformance Inventory (Flink SQL ↔ Spark SQL ↔ PostgreSQL)

Generated automatically by `tools/stream_sql_inventory.py` against pinned upstream corpora:

- **Apache Flink `release-1.20.6`** (`d0c1816e2f3c2b3f9de782e093e231d04409369a`): 1207 streaming planner SQL cases across 47 XML suites, 206 built-in functions
- **Apache Spark `v3.5.8`** (`5a48a37b2dbd7b51e3640cd1d947438459556cc6`): 10661 golden SQL statements across 234 `.sql` files (10007 `SELECT`/`WITH`/`CREATE`/`INSERT`/`SET`), 415 built-in functions

## 1. Corpus Parse & Transform Baseline

| Direction | Corpus | Passed | Total | Pass Rate |
|---|---|---:|---:|---:|
| `flink -> spark` | Flink -> Spark | 1207 | 1207 | 100.0% |
| `flink -> postgres` | Flink -> Postgres | 1207 | 1207 | 100.0% |
| `spark -> flink` | Spark (valid SELECT/DDL/DML) -> Flink | 9706 | 9957 | 97.5% |
| `spark -> flink` | Spark (SELECT/DDL/DML) -> Flink | 9754 | 10007 | 97.5% |
| `spark -> flink` | Spark (all) -> Flink | 9763 | 10661 | 91.6% |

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
| 1 | 11 | `expected keyword 'USING' (near 'as')` | `higher-order-functions.sql`: `select transform(zs, z -> z) as v from nested` |
| 2 | 9 | `expected keyword 'USING' (near 'ROW')` | `transform.sql`: `SELECT TRANSFORM(a, b, c, null) ROW FORMAT DELIMITED FIELDS TERMINATED BY '@' LINES TERMINATED BY '\n' NULL DE` |
| 3 | 6 | `expected ')' (near 'AS')` | `group-by.sql`: `SELECT count(1) FROM testData GROUP BY struct(a + 0.1 AS aa)` |
| 4 | 6 | `expected keyword 'SELECT' (near '2022-01-01 00:00:00')` | `timestamp-ntz.sql`: `select timestamp_ntz'2022-01-01 00:00:00' = date'2022-01-01'` |
| 5 | 6 | `near 'UNPIVOT': expected keyword 'SELECT'` | `unpivot.sql`: `SELECT * FROM courseEarnings UNPIVOT ( earningsYear FOR year IN ('2012', '2013', '2014') )` |
| 6 | 5 | `expected TABLE or VIEW after CREATE (near 'GLOBAL')` | `change-column.sql`: `CREATE GLOBAL TEMPORARY VIEW global_temp_view(a, b) AS SELECT 1, "one"` |
| 7 | 5 | `expected ')' (near '1582-10-15 13:10:15')` | `date.sql`: `select dayofweek('2007-02-03'), dayofweek('2009-07-30'), dayofweek('2017-05-27'), dayofweek(null), dayofweek('` |
| 8 | 5 | `expected keyword 'SELECT' (near 'cast')` | `higher-order-functions.sql`: `select exists(cast(null as array<int>), y -> y > 30) as v` |
| 9 | 5 | `expected ')' (near '=>')` | `named-function-arguments.sql`: `SELECT * FROM explode(collection => array(1, 2))` |
| 10 | 5 | `expected ')' (near 'int')` | `postgreSQL/join.sql`: `create or replace temporary view zt3(f3 int) using parquet` |
| 11 | 5 | `expected ')' (near 'xyz')` | `string-functions.sql`: `SELECT trim(BOTH 'xyz' FROM 'yxTomxx'), trim('xyz' FROM 'yxTomxx')` |
| 12 | 4 | `expected ')' (near '2011-11-11 12:12:12')` | `date.sql`: `select date_add(timestamp_ltz'2011-11-11 12:12:12', 1)` |
| 13 | 4 | `expected ')' (near 'COMMENT')` | `describe-query.sql`: `CREATE table desc_temp1 (key int COMMENT 'column_comment', val string) USING PARQUET` |
| 14 | 4 | `expected keyword 'SELECT' (near ')')` | `double-quoted-identifiers.sql`: `SELECT "not_exist"()` |
| 15 | 4 | `expected keyword 'SELECT' (near 'ALL')` | `except-all.sql`: `SELECT * FROM tab1 MINUS ALL SELECT * FROM tab2` |
| 16 | 4 | `expected keyword 'SELECT' (near 'MINUS')` | `except.sql`: `SELECT t1.k FROM t1 WHERE t1.v <= (SELECT max(t2.v) FROM t2 WHERE t2.k = t1.k) MINUS SELECT t1.k FROM t1 WHERE` |
| 17 | 4 | `expected interval literal (near '(')` | `interval.sql`: `select interval (-30) day` |
| 18 | 4 | `expected ')' (near 'integer')` | `postgreSQL/join.sql`: `create or replace temporary view a (i integer) using parquet` |
| 19 | 4 | `expected ')' (near 'PLACING')` | `postgreSQL/strings.sql`: `SELECT OVERLAY('abcdef' PLACING '45' FROM 4) AS 'abc45f'` |
| 20 | 4 | `expected ')' (near 'from')` | `postgreSQL/strings.sql`: `SELECT trim(binary('\\000') from binary('\\000Tom\\000'))` |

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
