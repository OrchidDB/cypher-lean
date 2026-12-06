# Partial Materialization (Flink SQL + PostgreSQL / Iceberg / Kafka)

This subsystem splits relational query plans (`Sql.Select`)—individually or as multi-query workloads—into:

1. **A continuous Flink SQL DAG** (`CypherLean.Materialize.FlinkDag`) + sink DDLs (`SinkSpec`) writing enriched rows into PostgreSQL (JDBC), Apache Iceberg v2 (for DuckDB or Trino), or Kafka / Upsert-Kafka (for ksqlDB), and
2. **Residual queries** (`Sql.Select`) rendered for the chosen `MaterializeTarget`:
   - `.postgres` → PostgreSQL (`Sql.renderPostgres`)
   - `.icebergDuckdb` → DuckDB Iceberg connector (`iceberg_scan` + `Sql.renderPortable .duckdb`)
   - `.icebergTrino` → Trino Iceberg catalog (`Sql.renderPortable .trino`)
   - `.kafkaKsql` → ksqlDB (`CREATE STREAM` / `CREATE TABLE` + `renderKsqlSelect`)

## Architecture & Modules

| Module | Role |
|---|---|
| `CypherLean/Mapping.lean` | Extends `Table` with optional `stream : Option StreamMeta := none` (`TableKind`: `static`, `appendStream`, `versionedTable`; `primaryKey`; `WatermarkSpec`). Backward-compatible with all existing mappings and fixtures. |
| `CypherLean/Materialize/FlinkIR.lean` | Flink SQL IR (`scan`, `filter`, `project`, `dedup`, `temporalJoin`, `temporalJoinView`, `intervalJoin`, `streamJoin`, `tumbleAgg`, `windowAgg` for `TUMBLE`/`HOP`/`CUMULATE`, `upsertAgg`, `topN`), `ChangelogMode`, `EventTimeAttr`, static validator `FlinkPlan.inferMeta`, and watermark-gated operational semantics `evalFlinkAt` / `evalSplitAt`. |
| `CypherLean/Materialize/Split.lean` | Splits `Sql.Select` into Flink SQL + residual query (`splitSelect`), synthesizing extra sink metadata columns (PKs, event time, residual join keys), auto-promoting `DISTINCT` stream subqueries to deduplicated versioned views, detecting bounded `intervalJoin`s, and decomposing `GROUP BY` aggregates (`COUNT`, `SUM`, `MIN`, `MAX`, `AVG`). |
| `CypherLean/Materialize/RenderFlink.lean` | Renders Flink source/sink `CREATE TABLE` DDLs and residual queries for `MaterializeTarget` (PostgreSQL JDBC, Apache Iceberg v2 + DuckDB/Trino, Kafka/Upsert-Kafka + ksqlDB). |
| `CypherLean/Materialize/Proof.lean` | Zero-`sorry` Lean 4 proofs of Flink static invariants, watermark-gated tumbling-window eventual equivalence, temporal-join equivalence, metadata-enriched partial materialization equivalence, and tumble-window rollup soundness. |
| `CypherLean/Materialize/FlinkDag.lean` | Multi-query Flink DAG IR (`FlinkDag`, `DagOp`, `MultiSplitPlan`), hash-consing CSE (`FlinkDag.insertPlan`), column-union sink coalescing, disjunctive filter merging (`P1 OR P2`), tumble-window aggregate merging, and single-pass DAG semantics (`evalDagAt` / `evalMultiSplitAt`). |
| `CypherLean/Materialize/RenderDag.lean` | Renders a unified Flink SQL job with deduplicated source/sink DDLs, `CREATE TEMPORARY VIEW`s for shared fan-out ≥ 2 nodes and versioned views, a single `BEGIN STATEMENT SET; ... END;` block, and all residual target-engine queries (`renderMultiSplitPlanFor`). |
| `CypherLean/Materialize/DagProof.lean` | Zero-`sorry` Lean 4 proofs of single-pass shared DAG / CSE equivalence across all 12 `DagOp` constructors (`evalDagAt_toPlan_eq`), disjunctive filter merging soundness (`evalFlink_filter_or_left`/`right`), column-union sink merging (`rowOfPairs_append_left`/`right`), tumble-window aggregate merging, and static invariants for `dedup`, `intervalJoin`, `streamJoin`, `windowAgg`, and `topN`. |
| `CypherLean/Materialize/Analyze.lean` | Plan tradeoff analyzer (`analyzeDistinctStream`, `compileWithTradeoffs`) choosing between stateful Flink deduplication (`flinkDedupTemporal`) and stateless Flink pass-through into a PK-keyed upsert table (`postgresUpsertSink`), plus the zero-`sorry` equivalence proof `postgresUpsert_eq_flinkDedup_of_ordered`. |

## Flink SQL Nuances Modeled

- **Event-time (`ROWTIME`) propagation**:
  - `scan` of an `appendStream`/`versionedTable` with `WatermarkSpec` introduces `EventTimeAttr.rowtime col`.
  - `filter` preserves `ROWTIME`, `ChangelogMode`, and `primaryKey`.
  - `project` preserves `ROWTIME` only when the active time column is projected unmodified (expressions/casts drop the time attribute).
  - `temporalJoin` preserves the probe stream's `ROWTIME` and `ChangelogMode`.
  - `tumbleAgg` consumes `ROWTIME` and produces `windowTime` (`window_start`, `window_end`, `window_time = window_end - 1ms`) in **append-only** mode with primary key `(window_start, window_end, groupKeys...)`.
  - Unwindowed `upsertAgg` drops `ROWTIME` (`EventTimeAttr.absent`) and switches to `ChangelogMode.upsert pk`.
- **Event-time Temporal Joins (`FOR SYSTEM_TIME AS OF`)**:
  - When a driving `appendStream` joins a `versionedTable` (distinct/PK-keyed table with a `WATERMARK`) on its complete `PRIMARY KEY`, `splitSelect` compiles the join to `JOIN <dim> FOR SYSTEM_TIME AS OF <p>.<rowtime>`.
  - `FlinkPlan.inferMeta` statically rejects temporal joins whose probe lacks `ROWTIME`, whose build is not a `versionedTable`, or whose `ON` clause does not equate the build table's complete `PRIMARY KEY`.
- **Avoiding Stream-to-Stream Joins**:
  - `FlinkPlan` has no unbounded stream-to-stream join operator. If a query joins two `appendStream` tables (or a stream with a `static` Postgres table, a non-PK join, or `recTrail`/`reach`/`lateral`), only the driving stream (plus its filters and eligible temporal joins) is materialized in Flink, and the remaining join is pushed to PostgreSQL.
- **Metadata Enrichment & Upsert Sink PKs**:
  - Even if a user only selects a subset of columns, `splitSelect` automatically carries the driving stream's `primaryKey` columns, active `event_time`, and any residual join keys into the materialized sink table so Flink JDBC sinks have valid `PRIMARY KEY (...) NOT ENFORCED` declarations and PostgreSQL can execute residual joins.
  - Global unwindowed `upsertAgg` synthesizes a constant `__pk = 1` column so JDBC upsert sinks always have a non-empty `PRIMARY KEY`.
- **Eventual (Over-Time) Equivalence**:
  - `evalFlinkAt` gates `tumbleAgg` emission on `windowClosed watermark window_end` (`we ≤ w`). Before watermark `w` reaches `we`, the window is buffered in Flink state and not yet materialized in PostgreSQL (`tumble_not_emitted_before_windowEnd`). Once `w` passes all window ends (or at quiescence `watermark = none`), Flink + PostgreSQL rollup equals batch SQL (`tumble_eq_quiescent_after_watermark`, `tumble_count_rollup_eq`, `tumble_int_sum_rollup_eq`).
  - `AVG(x)` is decomposed into `(SUM(x), COUNT(x))` in Flink and `SUM(__avg_sum) / SUM(__avg_cnt)` in PostgreSQL (with `NULL` when count is 0).

## Verified Theorems (`CypherLean/Materialize/Proof.lean`, zero `sorry`)

- `inferMeta_filter`, `inferMeta_temporalJoin_sound`, `inferMeta_tumbleAgg_sound`, `inferMeta_upsertAgg_pk_nonempty`
- `windowClosed_none`, `windowClosed_monotone`, `tumble_not_emitted_before_windowEnd`, `winStart_le_self_lt_winEnd`
- `tumble_eq_quiescent_after_watermark`
- `temporalLookup_eq_distinct`
- `rowOfPairs_lookup_of_nodup`, `partialMat_filter_join_eq`
- `groupBy_flatten_perm`, `tumble_count_rollup_eq`, `tumble_count_nonnull_rollup_eq`, `tumble_int_sum_rollup_eq`
