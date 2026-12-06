---
title: What cypher-lean handles
placement: middle
---

**Join elimination.** The graph mapping gives the compiler facts the target database may never see, including endpoint keys and referential integrity. The proved rewrites can replace an endpoint-node key with the relationship's foreign key, remove a qualifying unused unique outer join, or merge scans of the same node table equated on the full primary key. These rules rely on the modeled database satisfying the mapping. PostgreSQL 15 and 16 can remove certain unused unique outer joins. Their rules for that case do not imply either general foreign-key join removal or primary-key self-join elimination.

[Endpoint joins](#join.elim-fk) · [Outer joins](#join.elim-outer-unique) · [Self-joins](#join.elim-self)

**Recursion.** A declared unchained edge relation reduces an unbounded trail to at most one hop. A declared acyclic relation can remove the visited-edge check. When a consumer observes only reachability, a supported rewrite can keep a deduplicated frontier instead of enumerating paths. Selective anchors can seed recursion, and supported bound reachability tests can traverse in reverse. These changes affect the SQL plan the engine receives. DuckDB's keyed state and invariant hash-build reuse address work inside recursive execution.

[Schema constraints](#rec.schema-shape-reduce) · [Reachability](#rec.reach) · [Magic sets](#rec.magic-sets) · [Keyed state](#rec.using-key) · [Invariant build](#rec.invariant-build-side)

**Decorrelation and relational rewrites.** The compiler handles supported EXISTS, scalar aggregates and LATERAL shapes, with guards for NULLs, duplicate counts and the modeled output order. General quantified-subquery and scalar decorrelation, broader predicate inference and some materialized CTE cases are areas where the matrix shows different coverage. Physical choices such as index probes, hash join, sorting, or worker distribution are made by the SQL target.

[LATERAL](#subq.lateral-decorrelate) · [Quantified subqueries](#subq.any-all) · [Join predicates](#pred.join-derive) · [CTE pushdown](#pred.pushdown-cte)

**Streaming and materialization.** cypher-lean chooses reusable Flink sinks and residual SQL for a workload. It can factor aggregates, coalesce sinks, and use declared column immutability or terminal-state filters when evaluating append-only eligibility. Flink then plans the streaming job, including its join state layout, changelog negotiation, asynchronous lookup and mini-batch execution. The cases that are useful to the compiler depend on whether they change the SQL or DAG it can express.

[Partial materialization](#mat.partial) · [Sink coalescing](#mat.sink-coalesce) · [Append-only promotion](#stream.append-only-promotion) · [Mini-batching](#stream.minibatch)
