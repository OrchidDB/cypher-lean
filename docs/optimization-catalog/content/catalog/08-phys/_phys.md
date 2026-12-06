---
id: "_phys"
title: "Physical join & operator selection"
---

Logical rewrites decide *what* to compute; physical planning decides *how*. This category covers
the choices that turn a logical join or aggregate into executable operators: which join algorithm
to use and which input to build on, how key lookups are batched or cached, how intra-query
parallelism and data distribution are arranged, and how much of this can be revised once true
cardinalities are known at run time.

None of these choices changes the bag of rows a query returns, but each has preconditions that
are easy to violate: algorithm-specific predicate requirements (equality for hashing, a total order
for merging), outer-join sides that must not be filtered or replicated, order properties that a
parent relies on, and determinism assumptions behind caching and re-execution. Most of them are
also cost-driven, so they are only as good as the cardinality estimates feeding them; adaptive
execution exists largely to limit the damage when those estimates are wrong.
