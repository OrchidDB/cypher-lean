---
id: "_rec"
title: "Recursive queries & transitive closure"
---

Recursive queries — SQL `WITH RECURSIVE`, Datalog rules, and Cypher variable-length patterns such as `-[:KNOWS*1..]->` — compute fixpoints: a base case seeds a working set, and a recursive step is applied to the newest rows until nothing new appears. Their cost is dominated by three things: how many iterations run, how many rows each iteration produces, and how wide those rows are. Small semantic details decide all three. `UNION` (set semantics: a row already seen is discarded, which guarantees termination on finite domains) versus `UNION ALL` (bag semantics: every derivation is kept, so cyclic data never terminates without a depth bound or a cycle check); and, for Cypher, *trail* semantics (no relationship repeated within one match), which a SQL lowering has to enforce explicitly with a path history.

The entries here either shrink the data the recursion touches (predicate pushdown, magic sets, direction choice, late materialization), change what the recursion keeps (reachability instead of path enumeration, deduplication, keyed/aggregated state), make each iteration cheaper (semi-naive evaluation, eliding cycle checks), or remove the recursion entirely (unrolling bounded depths). The recurring correctness question is whether the rewrite preserves multiplicities and per-path constraints, or only the set of endpoints — and whether the consumer can tell the difference.
