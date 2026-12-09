# cypher-lean

**A formally verified multi-language query compiler, relational optimizer, partial-materialization planner, and streaming-to-batch SQL transpiler — written in pure Lean 4 (`v4.19.0`) with 5,221 theorems and zero `sorry`.**

> **The Pitch:** Query compilers, SQL optimizers, and streaming-to-batch migration tools are notoriously subtle: a single wrong NULL check, duplicate-count drop, window boundary off-by-one, or temporal-join collision silently corrupts production data. `cypher-lean` puts the entire compiler — parsers, IRs, 76 optimization passes, streaming materialization splits, and Flink ↔ Spark ↔ PostgreSQL SQL transformations — inside **Lean 4**, so semantic preservation is machine-checked at compile time rather than hoped for in unit tests.

---

## What `cypher-lean` Does

1. **Unified Graph + Streaming + Relational IR (`UnifiedIR`)**: Compiles **openCypher**, **Apache TinkerPop Gremlin**, **W3C SPARQL 1.1**, and **all 9 SQL/streaming dialects** (**PostgreSQL**, **DuckDB**, **Trino**, **Apache Spark SQL**, **Spark Structured Streaming**, **Apache Flink SQL**, **ClickHouse**, **MySQL**, **SQLite**) into **one unified algebraic IR** (`GraphIR.Plan` with shared core, graph, and streaming operators + unified `Mapping` carrying both graph topology and `StreamMeta`).
   - **Optional Relational Lowering**: Lowers any graph, streaming, or SQL plan into `Sql.Select` to reuse all 76 verified relational optimization passes before rendering to any batch SQL target.
   - **Bidirectional Lifting**: Lifts `Sql.Select` **back** into the unified IR as either a **streaming plan** (`streamTemporalJoin`, `streamWindowAgg`, `streamDedup`, `streamTopN` → Flink SQL / Spark Structured Streaming) or a **graph plan** (`graphNodeScan`, `graphExpand`, `OPTIONAL MATCH`, `EXISTS`, `UNWIND`, triangles → native Cypher).
2. **Formally Verified SQL Optimizer (76 passes)**: Cost-guided and rule-based relational rewrites — join elimination, outer-to-inner, subquery decorrelation, magic sets, recursive CTE pushdown, window/top-N rewrites, two-phase aggregation, data-skew salting, and equivalence checking (`--pg-equiv`) — proved to preserve exact bag semantics, NULLs, and ordering.
3. **Partial Materialization & Flink Streaming Planner**: Splits relational queries into a continuous **Apache Flink SQL** pipeline (tracking `ROWTIME`, watermarks, changelog modes, NDU state layout, DBSP deltas, and skew salting) plus a residual **PostgreSQL** query, with formal eventual-equivalence proofs.
4. **Flink SQL ↔ Spark SQL ↔ PostgreSQL Transpiler & De-Event-Streamer (`StreamSql`)**:
   - **De-event-stream Flink SQL** (Windowing TVFs `TUMBLE`/`HOP`/`CUMULATE`/`SESSION`, legacy group windows, `FOR SYSTEM_TIME AS OF` temporal joins, `MATCH_RECOGNIZE`, `WATERMARK`, `PROCTIME()`, Kafka DDLs, streaming hints) into **Batch Spark SQL** or **PostgreSQL**.
   - **Stream-preserving Flink SQL ↔ Spark Structured Streaming SQL** (`WATERMARK col DELAY OF INTERVAL ...`, `USING kafka OPTIONS (...)`, native `window(...)`, `session_window(...)`).
   - **Spark SQL → Flink SQL** (lifting `window()` / `session_window()` to Windowing TVFs, lowering `QUALIFY` to subqueries, `LATERAL VIEW OUTER explode` → `UNNEST`, DDL & function normalization).
   - **100.0% parse+transform conformance** across **Apache Flink 1.20.6 (1,207/1,207)**, **Apache Flink 2.3.1 (1,422/1,422)**, and **Apache Spark 3.5.8 valid golden queries (12,179/12,179)**, plus **16/16 live differential execution passes** (`Apache Flink == Spark Batch == Spark Streaming == PostgreSQL 16`).

---

## Architecture

```mermaid
flowchart LR
  subgraph Frontends["Symmetric Query Frontends (Pure Lean 4)"]
    GRP["Graph Languages:\nopenCypher · Gremlin · SPARQL 1.1"]
    SSQ["Streaming Engines:\nFlink 1.20 / 2.3 · Spark Streaming"]
    SQLIN["SQL Databases:\nPostgreSQL · DuckDB · Trino · Spark ·\nClickHouse · MySQL · SQLite"]
  end

  subgraph CoreIR["Unified IR & Proof Kernel (5,229+ theorems, 0 sorry)"]
    UIR["Unified Logical IR (GraphIR + StreamOp)\nShared Core + GraphExpand + StreamOps\nUnified Mapping (Graph + StreamMeta)"]
    SQLIR["Relational IR (Sql.Select / Statement)\n+ 76 Verified Optimize Passes\n+ Cost & Skew Statistics"]
    MAT["Materialize / FlinkDag\n(Watermark, ROWTIME, Changelog,\nDBSP Delta, Multi-Way CSE)"]
  end

  subgraph Backends["Symmetric Native Renderers"]
    CYPOUT["openCypher"]
    FLK["Apache Flink SQL\n(1.20.x & 2.x)"]
    SPS["Spark Structured\nStreaming SQL"]
    PG["PostgreSQL 16"]
    PORT["Portable SQL:\nDuckDB · Trino · Spark ·\nClickHouse · MySQL · SQLite"]
  end

  GRP -->|"Elaborate"| UIR
  SSQ -->|"Unified.Elaborate"| UIR
  SQLIN -->|"Unified.Elaborate /\nPgLower"| UIR
  UIR -->|"Unified.Lower\n(optional)"| SQLIR
  SQLIR -->|"Unified.Lift\n(to Stream or Graph)"| UIR
  UIR <-->|"Unified.Bridge"| MAT
  UIR -->|"renderUnifiedCypher"| CYPOUT
  UIR -->|"renderUnifiedFlink"| FLK
  UIR -->|"renderUnifiedSparkStreaming"| SPS
  MAT -->|"RenderFlink / RenderDag"| FLK
  MAT -->|"Residual SQL"| PG
  SQLIR -->|"optimizeUnchecked /\nrenderPostgres"| PG
  SQLIR -->|"Portable.render"| PORT
```

---

## Full Project Inventory

**Codebase totals:** 214 Lean 4 modules · ~189,400 lines of Lean 4 · **5,221 theorems** · **0 `sorry`**

### 1. Lean 4 Library (`CypherLean/`)

| Directory | Files | Purpose |
|---|---:|---|
| [`CypherLean/Optimize/`](CypherLean/Optimize/) | 76 | Verified relational & graph optimizer passes: join elimination, outer-to-inner, left-join pushdown/elim, subquery decorrelation (`Decorrelate`, `CountDecorrelate`, `SubqueryDecorrelate`, `PullupDecorrelate`, `ExistsSemijoin`, `SubqSemiAntiMark`), magic sets, recursive CTE pushdown & trail reduction, shortest path, two-phase & eager aggregation, window/top-N rewrites, CTE optimization, data-skew rewrites & stream skew salting (`SkewRewrite`, `StreamSkewSalting`), query equivalence (`QueryEquiv`), cost model (`Cost`, `InterestingOrders`, `PlanProperties`, `CandidateKeys`), and pipeline orchestration (`Pipeline`). |
| [`CypherLean/Proof/`](CypherLean/Proof/) | 47 | Formal semantic-preservation proofs: `compile_verified`, `compileOptimized_verified`, `compileChosen_verified`, `compileChosen_observable`, `end_to_end`, `WellFormed` (`ValidDb`, `RefIntegrity`), `Completeness`, `CompletenessWide`, `SchemaConstraints`, `TemporalLaws`, `ValueLaws`, `ScalarLawInstances`, `Recursive`, `SplitTrail`, `GremlinSparqlLaws`. |
| [`CypherLean/Materialize/`](CypherLean/Materialize/) | 21 | Partial materialization & continuous Flink SQL planning: `FlinkIR`, `FlinkDag`, `Split`, `MultiWay`, `RenderFlink`, `RenderDag`, `RenderPlainPg`, `Analyze`, `DbspDelta`, `NduStateLayout`, `StreamTraits`, `StreamOpt`, `StreamStateOpt`, `StreamStatOpt`, `StreamWorkloadOpt`, `StreamWindowAndAntiOpt`, `MvRewrite`, plus zero-`sorry` proofs in `Proof.lean`, `DagProof.lean`, and `MatProofs.lean`. |
| [`CypherLean/`](CypherLean/) (root) | 18 | Core types & drivers: `Basic`, `GraphIR` (unified Graph + Streaming algebraic IR), `UnifiedIR`, `Mapping`, `Statistics`, `GraphSemantics`, `Sql`, `Lower`, `Compile`, `Frontend`, `Render`, `Output`, `SExpr`, `WireValue`, `MappedResults`, `TemporalResults`, `ExactTemporalSql`. |
| [`CypherLean/Unified/`](CypherLean/Unified/) | 6 | Unified Graph + Streaming + Relational pipeline: `Bridge` (`FlinkPlan ↔ GraphIR.Node` + trait inference), `Elaborate` (all 9 SQL/streaming dialects + multi-statement scripts → `GraphIR.Plan`), `Lower` (unified lowering + `HOP`/`CUMULATE` expansion + `optimizeGeneralSql`), `Lift` (`Sql.Select` → Streaming or Graph `GraphIR.Plan` including `OPTIONAL MATCH`, `EXISTS`, `UNWIND`, triangles), `Render` (plan tree, Cypher, Flink, Spark Streaming, batch SQL), and `Proof` (zero-`sorry` bridge & optimizer soundness proofs). |
| [`CypherLean/Elaborate/`](CypherLean/Elaborate/) | 12 | Frontends lowering parsed queries to `GraphIR`: Cypher (`Query`, `Clauses`, `MoreClauses`, `Expr`, `Hop`, `Trail`, `Existence`, `Order`, `Embed`, `Frontend`), `Gremlin`, `Sparql`. |
| [`CypherLean/Cypher/`](CypherLean/Cypher/) | 11 | Pure Lean openCypher 9 parser, syntax AST, static checker (`Check`), reference evaluator (`Semantics`, `Run`, `Graph`, `Value`, `Functions`, `Temporal`), snapshot executor (`Snapshot`), and wire codec (`Wire`). |
| [`CypherLean/Sparql/`](CypherLean/Sparql/) | 10 | Pure Lean W3C SPARQL 1.1 parser, algebra, IRI/RDF term model, regex, hashing, functions, and reference evaluator (`Eval`). |
| [`CypherLean/Sql/`](CypherLean/Sql/) | 8 | Portable multi-dialect SQL renderer (`Portable`: DuckDB, Trino, Spark, MySQL, SQLite, ClickHouse, Postgres), PostgreSQL 16 SQL parser & lowerer (`PgParser`, `PgLower`), native temporal arithmetic (`NativeTemporal`), typed value carriers (`Values`), DML AST & renderer (`Dml`, `RenderDml`), and IR traversals (`Traverse`). |
| [`CypherLean/Gremlin/`](CypherLean/Gremlin/) | 7 | Pure Lean Apache TinkerPop Gremlin parser, AST, traversal semantics, and reference evaluator. |
| [`CypherLean/StreamSql/`](CypherLean/StreamSql/) | 5 | Unified streaming/batch SQL IR (`IR`), Flink 1.20/2.3 & Spark 3.5/Streaming parser (`Parser`), de-event-streaming + stream-preserving Flink ↔ Spark Streaming + Spark → Flink transforms (`Transform`), Flink/Spark/Spark-Streaming/Postgres renderers (`Render`), and model + AST soundness proofs (`Proof`). |

### 2. Executables (`lakefile.toml`)

| Executable | Root | Purpose |
|---|---|---|
| `cypher-lean` / `cypher-lower` | [`Main.lean`](Main.lean) | Main CLI: graph compilation (`--lang cypher\|gremlin\|sparql`), `--dialect`, `--skew-rewrite`, `--pg-opt`, `--pg-equiv`, `--flink-skew-plan`, `--stream-sql <src> <dst>`, `--unified <src> <dst> [MAPPING.sexp]` (symmetric across all 9 SQL/streaming DBs + Cypher/Gremlin/SPARQL), `--spec-server`, `--compile-request`, `--execute-snapshot`. |
| `cypher-tests` | [`Tests.lean`](Tests.lean) | Core compiler, optimizer, portable dialect, and proof regression suite. |
| `unified-ir-tests` | [`UnifiedIRTests.lean`](UnifiedIRTests.lean) | 8 cross-paradigm & all-database permutation tests (Flink ↔ Spark Streaming ↔ Postgres/DuckDB/Trino/ClickHouse/MySQL/SQLite ↔ Cypher, `HOP` lowering, `OPTIONAL MATCH` lift, round-trip optimization). |
| `stream-sql-tests` | [`StreamSqlTests.lean`](StreamSqlTests.lean) | 27 end-to-end Flink ↔ Spark Batch ↔ Spark Streaming ↔ Postgres unit & round-trip tests. |
| `gremlin-spec` / `gremlin-tests` | [`GremlinSpec.lean`](GremlinSpec.lean) / [`GremlinTests.lean`](GremlinTests.lean) | Gremlin reference evaluator and test suite. |
| `sparql-spec` | [`SparqlSpec.lean`](SparqlSpec.lean) | SPARQL 1.1 W3C reference evaluator. |
| `flink-workload` | [`FlinkWorkload.lean`](FlinkWorkload.lean) | Flink partial-materialization workload generator and benchmark driver. |

### 3. Conformance, Differential Testing & Benchmarking (`tools/` & `bench/`)

- **Upstream corpus fetcher**: [`tools/fetch_conformance.py`](tools/fetch_conformance.py) — pinned shallow checkouts of Apache TinkerPop 3.7.4, W3C RDF/SPARQL 1.1, Apache Flink `release-1.20.6`, Apache Flink `release-2.3.1`, and Apache Spark `v3.5.8`.
- **StreamSql conformance & live 3-way execution**:
  - [`tools/stream_sql_inventory.py`](tools/stream_sql_inventory.py) → generates [`STREAM_SQL_CONFORMANCE.md`](STREAM_SQL_CONFORMANCE.md) (14,808 upstream queries across 7 tracks).
  - [`tools/stream_sql_equiv.py`](tools/stream_sql_equiv.py) → 16/16 live differential execution tests across **Apache Flink**, **Apache Spark 3.5.8** (both Batch & Structured Streaming), and **PostgreSQL 16**.
- **Native SQL & Graph TCK harnesses**: [`tools/spark_native_smoke.py`](tools/spark_native_smoke.py), [`tools/sqlite_native_test.py`](tools/sqlite_native_test.py), [`tools/lean_native_tck.py`](tools/lean_native_tck.py), [`tools/pg16_equiv_check.py`](tools/pg16_equiv_check.py), [`tools/gremlin_spec.py`](tools/gremlin_spec.py), [`tools/sparql_spec.py`](tools/sparql_spec.py).
- **Flink streaming & PG benchmarks**: [`bench/flink/docker-compose.yml`](bench/flink/docker-compose.yml), [`tools/bench_flink_wave2.py`](tools/bench_flink_wave2.py)–`wave5.py`, [`tools/bench_flink_skew.py`](tools/bench_flink_skew.py), [`tools/bench_flink_salted.py`](tools/bench_flink_salted.py), [`tools/pg_full_workload_bench.py`](tools/pg_full_workload_bench.py).

---

## Quickstart

### Build & Run Tests

```bash
# Build the library and CLI (uses Lean v4.19.0 pinned in lean-toolchain)
make build

# Run core compiler & optimizer tests
make test

# Run StreamSql tests (Flink <-> Spark Batch <-> Spark Streaming <-> Postgres)
LEAN_CC=/usr/bin/clang LIBRARY_PATH=$(lean --print-prefix)/lib lake build stream-sql-tests
.lake/build/bin/stream-sql-tests

# Run Unified IR tests (Cypher <-> Flink <-> Spark Streaming <-> all 7 batch SQL DBs)
LEAN_CC=/usr/bin/clang LIBRARY_PATH=$(lean --print-prefix)/lib lake build unified-ir-tests
.lake/build/bin/unified-ir-tests
```

### Verify Formal Proofs & Axioms

```bash
make proofs
lake env lean --stdin <<'LEAN'
import CypherLean
#print axioms CypherLean.compile_verified
#print axioms CypherLean.compileOptimized_verified
#print axioms CypherLean.end_to_end
#print axioms CypherLean.StreamSql.Proof.deStream_ast_tumble_sound
#print axioms CypherLean.StreamSql.Proof.deStream_ast_hop_sound
#print axioms CypherLean.StreamSql.Proof.deStream_ast_cumulate_sound
#print axioms CypherLean.StreamSql.Proof.deStream_ast_leftTemporalJoin_sound
LEAN
```

Every theorem depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — never `sorryAx`.

### Compile Cypher / Gremlin / SPARQL to Native SQL

```bash
# Cypher -> PostgreSQL (or --dialect duckdb|trino|spark|mysql|sqlite|clickhouse)
echo "MATCH (p:Person) WHERE p.tenant = 1 RETURN p.name AS person" \
  | .lake/build/bin/cypher-lean examples/mapping.sexp --emit sql --dialect postgres
```

### Unified Cross-Database & Cross-Paradigm Compilation (`--unified`)

```bash
# Any supported input -> any supported output (or 'plan' to inspect the unified IR tree):
# Inputs:  cypher | gremlin | sparql | flink | spark | spark-streaming | postgres | duckdb | trino | clickhouse | mysql | sqlite
# Outputs: plan | cypher | flink | spark-streaming | postgres | duckdb | trino | spark | clickhouse | mysql | sqlite

# Cypher -> Flink SQL (lifts mapped graph hops into temporal joins)
.lake/build/bin/cypher-lean --unified cypher flink mapping.sexp < query.cypher

# Flink SQL -> Spark Structured Streaming SQL (direct from Unified IR)
.lake/build/bin/cypher-lean --unified flink spark-streaming < pipeline.sql

# Postgres / DuckDB / ClickHouse / MySQL / SQLite -> Cypher or any other SQL dialect
.lake/build/bin/cypher-lean --unified postgres cypher mapping.sexp < query.sql
.lake/build/bin/cypher-lean --unified clickhouse duckdb mapping.sexp < analytics.sql
```

### Transpile & De-Event-Stream Flink SQL ↔ Spark SQL ↔ PostgreSQL

```bash
# De-event-stream Flink SQL -> Batch Spark SQL
.lake/build/bin/cypher-lean --stream-sql flink spark < pipeline.sql

# Stream-preserving Flink SQL -> Spark Structured Streaming SQL
.lake/build/bin/cypher-lean --stream-sql flink spark-streaming < pipeline.sql

# De-event-stream Flink SQL -> PostgreSQL
.lake/build/bin/cypher-lean --stream-sql flink postgres < pipeline.sql

# Spark SQL / Spark Structured Streaming -> Flink SQL
.lake/build/bin/cypher-lean --stream-sql spark flink < query.sql
.lake/build/bin/cypher-lean --stream-sql spark-streaming flink < streaming.sql
```

### Run Conformance Audits & Live Differential Execution

```bash
# Fetch pinned upstream corpora (Flink 1.20.6, Flink 2.3.1, Spark 3.5.8)
python3 tools/fetch_conformance.py flink flink2 spark

# Regenerate the 7-track 100% StreamSql conformance report
python3 tools/stream_sql_inventory.py

# Run 16 live differential execution tests (Apache Flink == Spark 3.5.8 == PostgreSQL 16)
python3 tools/stream_sql_equiv.py
```

---

## Documentation Index

| Document | Contents |
|---|---|
| [`STREAM_SQL_CONFORMANCE.md`](STREAM_SQL_CONFORMANCE.md) | 7-track Flink 1.20.6 / Flink 2.3.1 / Spark 3.5.8 / Spark Streaming conformance matrix (14,808 upstream queries + 16 live engine tests). |
| [`NATIVE_SQL_CONFORMANCE.md`](NATIVE_SQL_CONFORMANCE.md) | openCypher 9 TCK conformance baselines across PostgreSQL, DuckDB, and Trino. |
| [`PARTIAL_MATERIALIZATION.md`](PARTIAL_MATERIALIZATION.md) | Flink SQL + PostgreSQL partial materialization architecture, invariants, and proofs. |
| [`OPTIMIZATIONS.md`](OPTIMIZATIONS.md) | Catalog of verified SQL & graph optimization passes. |
| [`SPARK_SQL.md`](SPARK_SQL.md) | Native Spark SQL 3.5+ portable dialect profile and validation guide. |
| [`MYSQL_NATIVE_SQL.md`](MYSQL_NATIVE_SQL.md) · [`SQLITE_NATIVE.md`](SQLITE_NATIVE.md) · [`CLICKHOUSE.md`](CLICKHOUSE.md) | Dialect-specific native SQL profiles and limitations. |
| [`ROADMAP.md`](ROADMAP.md) | Open verification and dialect milestones. |

---

## License & Provenance

See [`LICENSES/`](LICENSES/) for third-party attribution.
