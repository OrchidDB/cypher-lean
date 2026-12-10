# cypher-lean

**A formally verified multi-language query compiler, relational/columnar optimizer, cross-platform DML & schema harvester, and streaming-to-batch SQL transpiler — written in pure Lean 4 (`v4.19.0`) with 5,221+ theorems and zero `sorry`.**

> **Why Lean 4?** Query compilers, SQL optimizers, and streaming-to-batch migrations are notoriously subtle: a single wrong `NULL` check, duplicate-count drop, window boundary off-by-one, or temporal-join collision silently corrupts data. `cypher-lean` puts the entire compiler — parsers, unified IR, 76 optimization passes, partial-materialization splits, and cross-engine SQL transformations — inside **Lean 4**, so semantic preservation is machine-checked at compile time.

---

## Core Capabilities

| Capability | Summary |
|---|---|
| **Unified Graph + Streaming + SQL IR** | Compiles **openCypher**, **Gremlin**, **SPARQL 1.1**, and **24 SQL/streaming dialects** (**PostgreSQL**, **DuckDB**, **Trino**, **Spark SQL**, **Spark Structured Streaming**, **Flink SQL**, **ksqlDB**, **Arroyo**, **Feldera**, **ClickHouse**, **MySQL**, **SQLite**, **Snowflake**, **BigQuery**, **Polars**, **RisingWave**, **Materialize**, **Redshift**, **Microsoft Fabric**, **Databricks**, **StarRocks**, **Apache Doris**, **AWS Athena**, **Teradata**) into one algebraic IR (`GraphIR.Plan`) with bidirectional lowering to `Sql.Select` and lifting back to Streaming or native Cypher. |
| **Verified Relational, Columnar & DBSP Optimizer** | 76 verified relational/columnar passes (`optimizeGeneralSql_sound`, 0 `sorry`) **plus** a generalized **Feldera / DBSP formal verification kernel** ([DbspGeneralized.lean](CypherLean/Materialize/DbspGeneralized.lean), 0 `sorry`) lifting DBSP to arbitrary abelian groups `AbGroup G` and `K`-relations over any `CommRing R` — proving the Chain Rule, stateless linear incrementalization, ring-generalized bilinear joins, non-linear `DISTINCT` + `append_only`, `LATENESS` trace GC, O(1) rolling windows, `DECLARE RECURSIVE VIEW` fixed-points, and `ASOF JOIN` compaction. See the full **[Optimization Catalog](OPTIMIZATIONS.md)**. |
| **Schema & Constraint Harvesting** | Consumes DDL from any SQL dialect (`--harvest-schema <dialect>` or auto-detected `.sql` schema in `--unified`) to harvest `PRIMARY KEY`, `UNIQUE`, `FOREIGN KEY`, `NOT NULL`, `CHECK`, `CLUSTER`/`ORDER BY`, `PARTITION BY`, and ClickHouse `ENGINE`/`Nullable`/`LowCardinality` into the unified `Mapping` to drive optimizer rewrites and graph lifting. |
| **Cross-Platform DML Conversion** | Automatically converts `INSERT`, `UPDATE`, `UPDATE ... FROM`, `MERGE`, `DELETE`, `DELETE ... USING`, and ClickHouse `ALTER TABLE ... UPDATE/DELETE` across all 10 SQL platforms (PostgreSQL, DuckDB, Trino, Spark, ClickHouse, MySQL, SQLite, Snowflake, BigQuery, Polars). |
| **Streaming & Partial Materialization** | De-event-streams Flink SQL (`TUMBLE`/`HOP`/`CUMULATE`/`SESSION`, `FOR SYSTEM_TIME AS OF`, `MATCH_RECOGNIZE`, `WATERMARK`, `PROCTIME()`) to Batch Spark/PostgreSQL, translates stream-preserving Flink ↔ Spark Structured Streaming, and splits relational queries into Flink DAG + residual PostgreSQL plans. |

---

## Architecture

```mermaid
flowchart LR
  subgraph Frontends["Symmetric Frontends (Pure Lean 4)"]
    GRP["Graph Languages:\nopenCypher · Gremlin · SPARQL 1.1"]
    SSQ["Streaming Engines:\nFlink 1.20 / 2.3 · Spark Streaming ·\nksqlDB · Arroyo · Feldera (DBSP)"]
    SQLIN["SQL & Warehouse Engines:\nPostgreSQL · DuckDB · Trino · Spark ·\nClickHouse · MySQL · SQLite ·\nSnowflake · BigQuery · Polars"]
  end

  subgraph CoreIR["Unified IR & Proof Kernel (5,221+ theorems, 0 sorry)"]
    UIR["Unified Logical IR (GraphIR + StreamOp)\nShared Core + GraphExpand + StreamOps\nUnified Mapping (Graph + Constraints + StreamMeta)"]
    SQLIR["Relational IR (Sql.Select / DML)\n+ 76 Verified Optimize & Columnar Passes\n+ Cost & Skew Statistics"]
    MAT["Materialize / Generalized DBSP\n(AbGroup / CommRing K-Relations, Distinct H,\nLateness GC, Recursive Fixpoint, ASOF Join)"]
  end

  subgraph Backends["Symmetric Native Renderers"]
    CYPOUT["openCypher"]
    FLK["Apache Flink SQL\n(1.20.x & 2.x)"]
    SPS["Spark Structured Streaming ·\nksqlDB · Arroyo · Feldera (DBSP)"]
    PG["PostgreSQL 16"]
    PORT["Portable SQL & DML:\nDuckDB · Trino · Spark · ClickHouse ·\nMySQL · SQLite · Snowflake ·\nBigQuery · Polars"]
  end

  GRP -->|"Elaborate"| UIR
  SSQ -->|"Unified.Elaborate"| UIR
  SQLIN -->|"Unified.Elaborate /\nSchema Harvest"| UIR
  UIR -->|"Unified.Lower\n(optional)"| SQLIR
  SQLIR -->|"Unified.Lift\n(to Stream or Graph)"| UIR
  UIR <-->|"Unified.Bridge"| MAT
  UIR -->|"renderUnifiedCypher"| CYPOUT
  UIR -->|"renderUnifiedFlink"| FLK
  UIR -->|"renderUnifiedSparkStreaming"| SPS
  MAT -->|"RenderFlink / RenderDag"| FLK
  MAT -->|"Residual SQL"| PG
  SQLIR -->|"optimizeGeneralSql /\nrenderPostgres"| PG
  SQLIR -->|"Portable.render /\nUnified.Dml"| PORT
```

---

## Conformance Summary

**44,646 / 44,646 (100.00%)** upstream queries parsed across 20+ engines + live differential execution:

| Suite / Corpus | Engine(s) | Result |
|---|---|---:|
| Apache Flink `release-1.20.6` & `release-2.3.1` | Flink SQL | **2,629 / 2,629 (100.0%)** |
| Confluent `confluentinc/ksql` functional + SQL | ksqlDB | **3,620 / 3,620 (100.0%)** |
| Feldera `feldera/feldera` SQL compiler tests + TPC-H/TPC-DS | Feldera (DBSP) | **5,613 / 5,613 (100.0%)** |
| Arroyo `ArroyoSystems/arroyo` SQL testing + planner queries | Arroyo | **294 / 294 (100.0%)** |
| Apache Spark `v3.5.8` golden SQL + `sqlglot` | Spark SQL · Databricks | **12,689 / 12,689 (100.0%)** |
| Google `zetasql` compliance + `sqlglot` + `sqlparser-rs` | BigQuery / GoogleSQL | **13,206 / 13,206 (100.0%)** |
| `sqlglot` + `sqlparser-rs` | Snowflake | **1,737 / 1,737 (100.0%)** |
| `pola-rs/polars` `tests/unit/sql` | Polars | **1,139 / 1,139 (100.0%)** |
| `sqlglot` + `sqlparser-rs` | PostgreSQL · Redshift · Materialize · RisingWave | **841 / 841 (100.0%)** |
| `sqlglot` | MySQL · StarRocks · Doris | **811 / 811 (100.0%)** |
| `sqlglot` + `sqlparser-rs` | DuckDB | **754 / 754 (100.0%)** |
| `sqlglot` + `sqlparser-rs` | ClickHouse | **570 / 570 (100.0%)** |
| `sqlglot` | SQLite · Trino · Athena · Teradata · Fabric | **743 / 743 (100.0%)** |
| Live 3-way differential execution (`stream_sql_equiv.py`) | Flink == Spark == PG 16 | **16 / 16 (100.0%)** |
| Snowflake / BigQuery / Polars E2E (`conformance_snowflake_bq_polars.py`) | Live Polars + `sqlglot` | **42 / 42 (100.0%)** |
| Schema harvest + DML + Columnar opt (`conformance_schema_dml_columnar.py`) | All 10 SQL targets | **39 / 39 (100.0%)** |

---

## Quickstart

### Build, Tests & Proof Verification

```bash
# Build library & CLI (Lean v4.19.0 pinned in lean-toolchain)
make build

# Run core compiler, optimizer, StreamSql, and Unified IR test suites
make test
LEAN_CC=/usr/bin/clang LIBRARY_PATH=$(lean --print-prefix)/lib lake build stream-sql-tests unified-ir-tests
.lake/build/bin/stream-sql-tests
.lake/build/bin/unified-ir-tests

# Verify all formal proofs (depends only on propext, Classical.choice, Quot.sound — never sorryAx)
make proofs
```

### CLI Usage

```bash
# 1. Unified cross-database & cross-paradigm compilation (--unified <src> <dst> [schema.sql|mapping.sexp])
#    Inputs:  cypher | gremlin | sparql | flink | spark | spark-streaming | ksql | arroyo | feldera | postgres | duckdb | trino | clickhouse | mysql | sqlite | snowflake | bigquery | polars | risingwave | materialize | redshift | fabric | databricks | starrocks | doris | athena | teradata
#    Outputs: plan | cypher | flink | spark-streaming | ksql | arroyo | feldera | postgres | duckdb | trino | spark | clickhouse | mysql | sqlite | snowflake | bigquery | polars
.lake/build/bin/cypher-lean --unified cypher feldera mapping.sexp < query.cypher
.lake/build/bin/cypher-lean --unified feldera arroyo < feldera_pipeline.sql
.lake/build/bin/cypher-lean --unified arroyo flink < arroyo_pipeline.sql
.lake/build/bin/cypher-lean --unified flink spark-streaming < pipeline.sql
.lake/build/bin/cypher-lean --unified ksql flink < ksql_pipeline.sql
.lake/build/bin/cypher-lean --unified snowflake bigquery schema.sql < query_or_dml.sql
.lake/build/bin/cypher-lean --unified clickhouse polars schema.sql < analytics.sql
.lake/build/bin/cypher-lean --unified postgres cypher mapping.sexp < query.sql

# 2. Harvest schema & constraints from DDL into Mapping
.lake/build/bin/cypher-lean --harvest-schema snowflake < schema.sql
.lake/build/bin/cypher-lean --harvest-schema clickhouse < schema.sql

# 3. Direct Graph -> Native SQL
echo "MATCH (p:Person) WHERE p.tenant = 1 RETURN p.name AS person" \
  | .lake/build/bin/cypher-lean examples/mapping.sexp --emit sql --dialect postgres

# 4. StreamSql transpiler & de-event-streamer
.lake/build/bin/cypher-lean --stream-sql flink spark < pipeline.sql
.lake/build/bin/cypher-lean --stream-sql flink spark-streaming < pipeline.sql
.lake/build/bin/cypher-lean --stream-sql spark flink < query.sql
```

### Run Conformance Harnesses

```bash
python3 tools/conformance_snowflake_bq_polars.py
python3 tools/conformance_schema_dml_columnar.py
python3 tools/fetch_conformance.py flink flink2 spark
python3 tools/stream_sql_inventory.py
python3 tools/stream_sql_equiv.py
```

---

## Project Layout

**Codebase:** 215+ Lean 4 modules · ~190k lines of Lean 4 · **5,221+ theorems** · **0 `sorry`**

| Directory / File | Purpose |
|---|---|
| [`CypherLean/Unified/`](CypherLean/Unified/) | Unified pipeline: `Bridge`, `Elaborate` (12 SQL/streaming dialects + schema/constraint harvesting), `Lower` (unified lowering + `optimizeGeneralSql`), `Lift` (SQL → Streaming or Graph/Cypher), `Dml` (cross-platform `INSERT`/`UPDATE`/`MERGE`/`DELETE`), `Render`, `Proof`. |
| [`CypherLean/Optimize/`](CypherLean/Optimize/) | 76 verified relational, graph, and columnar optimizer passes + cost model, skew salting, and equivalence checker (`--pg-equiv`). |
| [`CypherLean/Proof/`](CypherLean/Proof/) | End-to-end semantic preservation proofs (`compile_verified`, `compileOptimized_verified`, `end_to_end`, `SchemaConstraints`, `TemporalLaws`, `Recursive`, `GremlinSparqlLaws`). |
| [`CypherLean/Materialize/`](CypherLean/Materialize/) | Partial materialization & continuous Flink DAG planning (`FlinkIR`, `FlinkDag`, `Split`, `DbspDelta`, `NduStateLayout`, `StreamOpt`, plus zero-`sorry` proofs). |
| [`CypherLean/StreamSql/`](CypherLean/StreamSql/) | Multi-dialect SQL & streaming parser (`Parser`), unified AST (`IR`), Flink ↔ Spark ↔ Postgres transforms (`Transform`), renderers (`Render`), and soundness proofs (`Proof`). |
| [`CypherLean/Sql/`](CypherLean/Sql/) | Portable 10-dialect SQL renderer (`Portable`), DML renderer (`RenderDml`), native temporal arithmetic (`NativeTemporal`), typed values (`Values`), and PG 16 parser/lowerer. |
| [`CypherLean/Cypher/`](CypherLean/Cypher/), [`Gremlin/`](CypherLean/Gremlin/), [`Sparql/`](CypherLean/Sparql/), [`Elaborate/`](CypherLean/Elaborate/) | Pure Lean openCypher 9, Gremlin, and SPARQL 1.1 parsers, reference evaluators, and `GraphIR` elaborators. |
| [`Main.lean`](Main.lean), [`Tests.lean`](Tests.lean), [`UnifiedIRTests.lean`](UnifiedIRTests.lean), [`StreamSqlTests.lean`](StreamSqlTests.lean) | CLI entrypoint (`cypher-lean`) and executable Lean test suites. |
| [`tools/`](tools/) & [`bench/`](bench/) | Conformance harnesses, differential execution runners, and Flink/PostgreSQL benchmarks. |

---

## Documentation Index

| Document | Contents |
|---|---|
| [`STREAM_SQL_CONFORMANCE.md`](STREAM_SQL_CONFORMANCE.md) | 7-track Flink 1.20.6 / Flink 2.3.1 / Spark 3.5.8 / Spark Streaming conformance matrix (14,808 queries + 16 live tests). |
| [`NATIVE_SQL_CONFORMANCE.md`](NATIVE_SQL_CONFORMANCE.md) | openCypher 9 TCK conformance baselines across PostgreSQL, DuckDB, and Trino. |
| [`PARTIAL_MATERIALIZATION.md`](PARTIAL_MATERIALIZATION.md) | Flink SQL + PostgreSQL partial materialization architecture, invariants, and proofs. |
| [`OPTIMIZATIONS.md`](OPTIMIZATIONS.md) | Catalog of verified SQL & graph optimization passes. |
| [`SPARK_SQL.md`](SPARK_SQL.md) · [`MYSQL_NATIVE_SQL.md`](MYSQL_NATIVE_SQL.md) · [`SQLITE_NATIVE.md`](SQLITE_NATIVE.md) · [`CLICKHOUSE.md`](CLICKHOUSE.md) | Dialect-specific native SQL profiles and notes. |
| [`ROADMAP.md`](ROADMAP.md) | Open verification and dialect milestones. |

---

## License & Provenance

See [`LICENSES/`](LICENSES/) for third-party attribution.
