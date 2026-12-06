---
title: How to read this catalog
placement: top
---

PostgreSQL 15 and 16 have separate columns. Calcite is a framework whose rules depend on the program and adapter. MySQL findings identify the classic or hypergraph path where relevant, and Flink findings distinguish batch and streaming execution. The Sqlg column covers its Gremlin traversal strategies and SQL generation. The database hosting Sqlg plans the resulting SQL. The Apache AGE column follows the same principle for its PostgreSQL extension mechanisms. LadybugDB has its own Cypher planner and runtime.

Each row describes one optimization and gives an example. Examples are illustrative query rewrites or plan sketches. Implementation notes cite files and symbols at the revisions listed under [Systems](#systems). The [PostgreSQL 16 release notes](https://www.postgresql.org/docs/16/release-16.html#RELEASE-16-OPTIMIZER) also summarize differences such as wider use of incremental sort and presorted input for ordered or distinct aggregates.

| Mark | Meaning |
|---|---|
| ● full | The system implements the described mechanism broadly under its documented conditions. |
| ◐ partial | The system implements a narrower form or needs a particular configuration or adapter. |
| ○ none | No matching mechanism was identified in the reviewed source. |
| – n/a | The mechanism does not apply at that system's layer. |
| ? unknown | The mapping is unreviewed or the recorded evidence needs confirmation. |

The cypher-lean column covers its compiler and workload materializer. The SQL or Flink target still optimizes the generated plan. Proof labels refer to the modeled IR and assumptions stated in the implementation notes. The [comparison](#02-cypher-lean-gaps) uses these boundaries to explain which differences affect generated plans.

Use the search box to match optimization IDs, names, implementation notes, symbols and examples. The two cypher-lean filters show known gaps or supported entries. Each optimization has a stable link, such as [join.elim-fk](#join.elim-fk).
