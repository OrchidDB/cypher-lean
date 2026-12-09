# StreamSql Conformance Inventory (Flink SQL ↔ Spark SQL ↔ PostgreSQL)

Generated automatically by `tools/stream_sql_inventory.py` against pinned upstream corpora:

- **Apache Flink `release-1.20.6`** (`d0c1816e2f3c2b3f9de782e093e231d04409369a`): 1207 streaming planner SQL cases across 47 XML suites, 206 built-in functions
- **Apache Spark `v3.5.8`** (`5a48a37b2dbd7b51e3640cd1d947438459556cc6`): 10661 golden SQL statements across 234 `.sql` files (10007 `SELECT`/`WITH`/`CREATE`/`INSERT`/`SET`), 415 built-in functions

## 1. Corpus Parse & Transform Baseline

| Direction | Corpus | Passed | Total | Pass Rate |
|---|---|---:|---:|---:|
| `flink -> spark` | Flink -> Spark | 1137 | 1207 | 94.2% |
| `flink -> postgres` | Flink -> Postgres | 1137 | 1207 | 94.2% |
| `spark -> flink` | Spark (SELECT/DDL/DML) -> Flink | 7473 | 10007 | 74.7% |
| `spark -> flink` | Spark (all) -> Flink | 7478 | 10661 | 70.1% |

> Note: These numbers measure **parse + IR transform + target SQL render** coverage. Live row-for-row execution conformance against Flink, Spark, and PostgreSQL is tracked separately in Section 5.

## 2. Flink Streaming SQL Breakdown by Planner Suite (`flink -> spark`)

| Flink Planner Suite | Passed | Total | Pass Rate |
|---|---:|---:|---:|
| `agg/WindowAggregateTest.xml` | 95 | 120 | 79.2% |
| `NonDeterministicDagTest.xml` | 105 | 105 | 100.0% |
| `join/SemiAntiJoinTest.xml` | 73 | 81 | 90.1% |
| `agg/DistinctAggregateTest.xml` | 72 | 72 | 100.0% |
| `SortLimitTest.xml` | 58 | 59 | 98.3% |
| `join/LookupJoinTest.xml` | 52 | 52 | 100.0% |
| `join/JoinReorderTest.xml` | 50 | 50 | 100.0% |
| `join/JoinTest.xml` | 47 | 47 | 100.0% |
| `join/WindowJoinTest.xml` | 37 | 37 | 100.0% |
| `agg/GroupingSetsTest.xml` | 26 | 35 | 74.3% |
| `LimitTest.xml` | 30 | 34 | 88.2% |
| `LimitableSourceTest.xml` | 30 | 34 | 88.2% |
| `RankTest.xml` | 31 | 31 | 100.0% |
| `TableScanTest.xml` | 31 | 31 | 100.0% |
| `CalcTest.xml` | 23 | 27 | 85.2% |
| `agg/GroupWindowTest.xml` | 25 | 25 | 100.0% |
| `LegacyTableSourceTest.xml` | 24 | 24 | 100.0% |
| `join/IntervalJoinTest.xml` | 24 | 24 | 100.0% |
| `SubplanReuseTest.xml` | 23 | 23 | 100.0% |
| `PartitionableSourceTest.xml` | 21 | 21 | 100.0% |
| `agg/AggregateTest.xml` | 21 | 21 | 100.0% |
| `WindowTableFunctionTest.xml` | 15 | 20 | 75.0% |
| `join/TemporalJoinTest.xml` | 20 | 20 | 100.0% |
| `agg/OverAggregateTest.xml` | 19 | 19 | 100.0% |
| `agg/IncrementalAggregateTest.xml` | 18 | 18 | 100.0% |
| `TableSourceTest.xml` | 17 | 17 | 100.0% |
| `RelTimeIndicatorConverterTest.xml` | 13 | 14 | 92.9% |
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
| `PartitionableSinkTest.xml` | 2 | 6 | 33.3% |
| `MatchRecognizeTest.xml` | 5 | 5 | 100.0% |
| `DynamicFunctionPlanTest.xml` | 4 | 4 | 100.0% |
| `UnionTest.xml` | 4 | 4 | 100.0% |
| `ValuesTest.xml` | 0 | 4 | 0.0% |
| `join/TemporalFunctionJoinTest.xml` | 4 | 4 | 100.0% |
| `LegacyTableFactoryTest.xml` | 1 | 2 | 50.0% |
| `TableSinkTest.xml` | 2 | 2 | 100.0% |

## 3. Top Parse/Transform Gaps Ranked by Frequency

### 3a. Apache Flink `release-1.20.6` (`flink -> spark`)

| Rank | Count | Error Signature | Example Suite & Snippet |
|---:|---:|---|---|
| 1 | 25 | `expected keyword 'SELECT' (near 'SETS')` | `agg/GroupingSetsTest.xml`: `SELECT deptno, COUNT(*) AS c FROM emps GROUP BY GROUPING SETS ((), (deptno))` |
| 2 | 11 | `expected ')' (near ',')` | `ValuesTest.xml`: `SELECT * FROM (VALUES (1, 2.0), (3, CAST(4 AS BIGINT))) AS T(a, b)` |
| 3 | 9 | `expected ')' (near 'PARTITION')` | `WindowTableFunctionTest.xml`: `SELECT * FROM TABLE(SESSION(TABLE MyTable PARTITION BY (b, a), DESCRIPTOR(rowtime), INTERVAL '15' MINUTE))` |
| 4 | 5 | `near 'FETCH': expected keyword 'SELECT'` | `LimitTest.xml`: `SELECT a, c FROM MyTable FETCH FIRST 0 ROWS ONLY` |
| 5 | 4 | `expected ']' (near ',')` | `CalcTest.xml`: `SELECT MAP['a', 0.12, 'b', 0.5]` |
| 6 | 4 | `near 'ROWS': expected keyword 'SELECT'` | `LimitTest.xml`: `SELECT a, c FROM MyTable OFFSET 10 ROWS FETCH NEXT 10 ROWS ONLY` |
| 7 | 4 | `expected keyword 'SELECT' (near 'PARTITION')` | `PartitionableSinkTest.xml`: `INSERT INTO sink PARTITION (b=1) SELECT a, c FROM MyTable` |
| 8 | 3 | `expected valid interval literal in Windowing TVF (near ')')` | `WindowTableFunctionTest.xml`: `SELECT * FROM TABLE( CUMULATE( TABLE MyTable, DESCRIPTOR(rowtime), INTERVAL '1' MINUTE, INTERVAL '15' MINUTE, ` |
| 9 | 1 | `near 'VALUES': expected keyword 'SELECT'` | `LegacyTableFactoryTest.xml`: `INSERT INTO T VALUES (1)` |
| 10 | 1 | `expected ')' (near 'TO')` | `RelTimeIndicatorConverterTest.xml`: `SELECT rowtime FROM (SELECT FLOOR(rowtime TO DAY) AS rowtime, long FROM MyTable WHERE long > 0) t` |
| 11 | 1 | `expected keyword 'SELECT' (near 'AS')` | `ValuesTest.xml`: `SELECT * FROM (VALUES (1, 2, 3)) AS T(a, b, c)` |
| 12 | 1 | `expected ')' (near '(')` | `ValuesTest.xml`: `SELECT * FROM (VALUES CAST(NULL AS INT))` |
| 13 | 1 | `expected ')' (near 'FROM')` | `agg/GroupingSetsTest.xml`: `SELECT deptno / 2 + 1 AS half1, COUNT(*) AS c FROM emp GROUP BY ROLLUP(deptno / 2, gender), ROLLUP(substring(e` |

### 3b. Apache Spark `v3.5.8` (`SELECT`/`DDL`/`DML` → `flink`)

| Rank | Count | Error Signature | Example File & Snippet |
|---:|---:|---|---|
| 1 | 760 | `near 'VALUES': expected keyword 'SELECT'` | `ansi/decimalArithmeticOperations.sql`: `insert into decimals_test values(1, 100.0, 999.0), (2, 12345.123, 12345.123), (3, 0.1234567891011, 1234.1), (4` |
| 2 | 262 | `expected ')' (near ',')` | `array.sql`: `create temporary view data as select * from values ("one", array(11, 12, 13), array(array(111, 112, 113), arra` |
| 3 | 164 | `unexpected symbol '>' in expression (near '>')` | `join-lateral.sql`: `SELECT * FROM t1 JOIN LATERAL (SELECT sum(c1) FROM (SELECT * FROM t2 WHERE t2.c1 <= t1.c1) lhs LEFT SEMI JOIN ` |
| 4 | 58 | `expected ')' (near 'L')` | `bitwise.sql`: `select bit_count(1L)` |
| 5 | 56 | `near 'PIVOT': expected keyword 'SELECT'` | `pivot.sql`: `SELECT * FROM ( SELECT year, course, earnings FROM courseSales ) PIVOT ( sum(earnings) FOR course IN ('dotNET'` |
| 6 | 49 | `expected ')' (near 'S')` | `bitwise.sql`: `select bit_count(1S)` |
| 7 | 47 | `near 'NATURAL': expected keyword 'SELECT'` | `join-lateral.sql`: `SELECT * FROM t1 NATURAL JOIN LATERAL (SELECT c1 + c2 AS c2)` |
| 8 | 45 | `expected '=' (near '.')` | `array.sql`: `set spark.sql.legacy.negativeIndexInArrayInsert=true` |
| 9 | 41 | `expected identifier (near '1')` | `count.sql`: `CREATE OR REPLACE TEMPORARY VIEW testData AS SELECT * FROM VALUES (1, 1), (1, 2), (2, 1), (1, 1), (null, 2), (` |
| 10 | 40 | `expected keyword 'SELECT' (near 'DISTINCT')` | `except-all.sql`: `SELECT * FROM tab4 EXCEPT ALL SELECT * FROM tab3 INTERSECT DISTINCT SELECT * FROM tab4` |
| 11 | 40 | `expected keyword 'BY' (near '(')` | `percentiles.sql`: `SELECT percentile_cont(0.25) WITHIN GROUP (ORDER BY v), percentile_cont(0.25) WITHIN GROUP (ORDER BY v) FILTER` |
| 12 | 29 | `expected interval literal (near '-')` | `cast.sql`: `select cast(interval -'10.123456' second as tinyint)` |
| 13 | 28 | `near 'GROUPING': expected keyword 'SELECT'` | `group-analytics.sql`: `SELECT course, year, SUM(earnings) FROM courseSales GROUP BY course, year GROUPING SETS(course, year)` |
| 14 | 28 | `expected keyword 'SELECT' (near 'sets')` | `group-by-ordinal.sql`: `select a, b, count(1) from data group by grouping sets((1), (2), (1, 2))` |
| 15 | 27 | `expected keyword 'SELECT' (near 'SETS')` | `group-analytics.sql`: `SELECT course, year, SUM(earnings) FROM courseSales GROUP BY CUBE(course, year), ROLLUP(course, year), GROUPIN` |
| 16 | 26 | `expected identifier (near '2')` | `columnresolution.sql`: `CREATE TABLE t4 USING parquet AS SELECT * FROM VALUES (4,1), (2,1) AS t4(c2, c3)` |
| 17 | 26 | `expected ')' (near 'YEAR')` | `extract.sql`: `select extract(YEAR from interval '2-1' YEAR TO MONTH)` |
| 18 | 23 | `near 'USING': expected keyword 'SELECT'` | `transform.sql`: `SELECT TRANSFORM(a) USING 'cat' AS (a) FROM t` |
| 19 | 21 | `expected keyword 'SELECT' (near '/')` | `ansi/decimalArithmeticOperations.sql`: `select 1e35BD / 0.1` |
| 20 | 20 | `expected keyword 'SELECT' (near '001F')` | `typeCoercion/native/binaryComparison.sql`: `SELECT ' ' > X'001F' FROM t` |

## 4. Built-in Function Inventory

| Metric | Count |
|---|---:|
| Flink `BuiltInFunctionDefinitions` (`release-1.20.6`) | 206 |
| Spark `FunctionRegistry` (`v3.5.8`) | 415 |
| Exact name overlap (Flink ∩ Spark) | 108 |
| Flink-only built-ins | 98 |
| Spark-only built-ins | 307 |
| Explicitly rewritten in `Transform.lean` | 26 |

**Sample Flink-only functions needing dialect mapping or passthrough review (first 40 of 98):**

`$hashcode$1`, `$replicate_rows$1`, `$unnest_rows$1`, `agg_decimal_minus`, `agg_decimal_plus`, `array_concat`, `array_reverse`, `array_slice`, `as`, `asc`, `at`, `between`, `charlength`, `collect`, `converttz`, `current_watermark`, `currentdatabase`, `currentdate`, `currentrowtimestamp`, `currenttime`, `currenttimestamp`, `dateformat`, `desc`, `distinct`, `divide`, `element`, `end`, `equals`, `frombase64`, `fromunixtime`, `greaterthan`, `greaterthanorequal`, `hive_agg_decimal_plus`, `ifthenelse`, `is_json`, `isfalse`, `isnotfalse`, `isnottrue`, `istrue`, `json_array`

**Sample Spark-only functions needing dialect mapping or passthrough review (first 40 of 307):**

`!`, `%`, `&`, `*`, `+`, `-`, `/`, `<`, `<=`, `<=>`, `=`, `==`, `>`, `>=`, `^`, `acosh`, `add_months`, `aes_decrypt`, `aes_encrypt`, `aggregate`, `any`, `any_value`, `approx_count_distinct`, `approx_percentile`, `array_compact`, `array_insert`, `array_repeat`, `array_size`, `arrays_overlap`, `arrays_zip`, `asinh`, `assert_true`, `atanh`, `base64`, `bit_and`, `bit_count`, `bit_get`, `bit_length`, `bit_or`, `bit_xor`

## 5. Streaming Operator, Proof & Engine Conformance Matrix

| Feature / Operator | Parsed | De-streamed (Spark) | De-streamed (PG) | Spark→Flink | Lean Proof | Live Engine Verified |
|---|---|---|---|---|---|---|
| `TUMBLE` Windowing TVF | Yes | Yes (`window(...)`) | Yes (epoch floor) | Yes (from `window()`) | Proved (`deStream_tumble_*`) | No |
| `HOP` Windowing TVF | Yes | Yes (`explode(sequence)`) | Yes (`generate_series`) | Yes (from `window()`) | Proved (`deStream_hop_*`) | No |
| `CUMULATE` Windowing TVF | Yes | Yes (`explode(sequence)`) | Yes (`generate_series`) | No | Proved (`deStream_cumulate_*`) | No |
| `SESSION` Windowing TVF | Yes | Yes (`LAG` + `SUM`) | Yes (`LAG` + `SUM`) | No | Gap step proved | No |
| Legacy `GROUP BY TUMBLE/HOP/...` | Yes | Yes | Yes | N/A | Via `tumble` proof | No |
| Event-time `FOR SYSTEM_TIME AS OF` | Yes | Partial (needs probe row ID & qualifier rewrite) | Partial (same) | No | Model proved (`deStream_temporalJoin_equiv`) | No |
| Processing-time Lookup Join | Yes | Yes (regular `JOIN`) | Yes (regular `JOIN`) | N/A | Trivial | No |
| Interval Join | Yes | Yes (batch `JOIN`) | Yes (batch `JOIN`) | Yes | Identity | No |
| Deduplication (`ROW_NUMBER() = 1`) | Yes | Yes (subquery or `QUALIFY`) | Yes (subquery) | Yes (`QUALIFY`→subquery) | Proved (`qualify_subquery_equiv`) | No |
| Top-N (`ROW_NUMBER() <= k`) | Yes | Yes | Yes | Yes | Via `qualify_subquery_equiv` | No |
| `MATCH_RECOGNIZE` (fixed seq) | Yes | Yes (`LEAD`) | Yes (`LEAD`) | No | No | No |
| `MATCH_RECOGNIZE` (quantified/NFA) | Yes | Heuristic only | Heuristic only | No | No | No |
| `UNNEST` ↔ `LATERAL VIEW explode` | Yes | Yes | Yes (`LATERAL unnest`) | Yes | No | No |
| DDL (`WATERMARK`, Kafka `WITH`, `PROCTIME`) | Yes | Yes (`USING parquet`) | Yes (`PRIMARY KEY`) | Yes (watermark inject) | No | No |
| Streaming Hints (`STATE_TTL`, `LOOKUP`, `BROADCAST`) | Yes | Yes (strips Flink-only) | Yes (strips all) | Preserved | No | No |
