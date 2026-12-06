---
id: "_cost"
title: "Cost model, statistics & framework"
---

The entries in this category are not rewrites themselves; they are the infrastructure every other rewrite depends on. A cost-based choice (join order, hash vs merge join, broadcast vs shuffle, inline vs materialize a CTE) is only as good as the **cardinality estimates** feeding it, and those come from statistics: per-column histograms, most-common-value lists and distinct-count sketches (`cost.histograms`), multi-column statistics that capture correlation (`cost.extended-stats`), and observed runtime cardinalities fed back into later planning (`cost.feedback`). Estimation errors compound multiplicatively through joins, which is why these matter more than the cost formulas themselves.

The other half is how rules are organized and justified. The **framework** (`cost.framework`) decides whether rewrites are applied as heuristic phases to a fixpoint or explored in a memo with cost-based search. **Derived metadata** (`cost.metadata`) — unique keys, functional dependencies, non-null columns, implied predicates, sort order — is the evidence that preconditions in the rest of this catalog hold ("inner side is unique on the join key", "input is already sorted"). And **machine-checked proofs** (`cost.proof`) address the remaining risk: that a rule's precondition or the rule itself is subtly wrong, under bag semantics and SQL's three-valued logic.
