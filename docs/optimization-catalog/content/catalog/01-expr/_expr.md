---
id: "_expr"
title: "Expression & predicate simplification"
---

These rewrites operate on scalar expressions and predicates in isolation, before or between the
operator-level rewrites. They fold what can be computed once, normalize boolean structure, use
declared constraints (NOT NULL, CHECK) to settle tests early, and recast predicates into forms that
are *sargable*: a bare column compared against a constant or range, which an index, partition
pruner, zone map or storage connector can use. Most of them barely save CPU on their own. The real
payoff is that they enable later steps: a folded constant becomes a partition-pruning key, a merged
range becomes an index seek, and a detected contradiction removes a whole subtree.

The members depend on each other and usually run to a fixpoint. Constant folding exposes boolean
identities, transitive inference creates the redundant conjuncts that redundancy removal deletes,
and cast unwrapping and arithmetic rearrangement free a column so that range merging can build a
search argument. Three-valued logic governs almost every rule here. A predicate in a WHERE/ON/HAVING
filter treats UNKNOWN like FALSE, but in a SELECT list, CHECK constraint or under `NOT` it does not.
Many identities hold only in that *filter context*, so an implementation has to track where the
expression sits.
