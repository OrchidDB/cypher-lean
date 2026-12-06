---
title: Source coverage and example checks
placement: end
---

Every row has a review outcome for each system and version. A **none** cell means the mechanism was not found in the surveyed planner and execution paths at that revision. Check the entry's definition before comparing two techniques that solve a similar problem. For instance, de-duplicating the inner input of a semi-join is broader than MySQL's LooseScan strategy, which can skip duplicate keys during index traversal.

The review includes Calcite's core rule programs and selected JDBC, Druid and Elasticsearch adapter rules, PostgreSQL's planner and executor plus its bundled PostgreSQL foreign-data wrapper, MySQL's classic and hypergraph optimizers, DuckDB's core passes and execution operators, Neo4j's community Cypher planner and FalkorDB's Rust planner, Sqlg's traversal strategies and SQL generator, LadybugDB's graph planner and factorized runtime, Apache AGE's Cypher lowering and traversal functions, and Flink's batch and streaming SQL programs and connector interfaces. Optional extension behavior is covered where a specific implementation is cited. The pinned revisions in [Systems](#systems) define the comparison, and the scripts below record selected runtime checks on available engine releases.

| Engine used for the check | Result | Script |
|---|---|---|
| PostgreSQL 15.19 and 16.15 | Six pairs matched as bags, including directed reachability on a cyclic graph with parallel edges. EXPLAIN confirmed unused unique LEFT JOIN removal. | [PostgreSQL SQL](examples/postgres.sql) |
| DuckDB 1.0.0 | ASOF LEFT JOIN returned the nearest eligible quote per trade and kept the unmatched trade. | [DuckDB SQL](examples/duckdb.sql) |
| Apache Flink 2.2.1 | EXPLAIN produced MiniBatchAssigner, LocalGroupAggregate and GlobalGroupAggregate for the configured group aggregate. | [Flink SQL](examples/flink.sql) |

Additional smoke checks used LadybugDB 0.23.1 and Apache AGE 1.8.0 on PostgreSQL 18.6. LadybugDB showed a primary-key lookup and two extends for a two-hop pattern, returned all six combinations for a three-by-two expansion, and used Top-K for an ordered limit. AGE used a GIN bitmap index scan for an inline property map, applied an edge filter during variable-length traversal, and preserved an unmatched outer row in OPTIONAL MATCH.

The remaining examples are query and plan illustrations explained by the cited code. Runtime plan selection can depend on schema constraints, statistics, configuration and available connectors.
