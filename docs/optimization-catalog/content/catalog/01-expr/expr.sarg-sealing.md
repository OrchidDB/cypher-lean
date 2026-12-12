---
id: "expr.sarg-sealing"
title: "Large IN-list SARG sealing during optimization"
---

Many expression simplifiers normalize `IN` lists and range disjunctions into canonical search-argument (SARG) range sets so they can merge overlapping intervals and eliminate contradictions. When a query carries a very large literal list (thousands of keys from an application batch or ORM), every logical optimization rule that inspects or rebuilds the predicate repeats $O(N \log N)$ range-set construction and comparison work, causing planning time to explode even when the predicate never changes.

SARG sealing wraps oversized literal-membership SARGs in an opaque, immutable operator before the main rule-firing phase and unseals them right before physical planning and index matching. Logical rules treat the sealed predicate as an atomic filter—still pushing it through joins and projections—without paying to parse, normalize, or re-simplify its member set on every rule application.

#### Example

```text
-- before: every simplification/pushdown rule rebuilds a 50,000-element range set
Filter(SEARCH(o.customer_id, {1, 2, 3, ..., 50000}))
  -> Join(orders o, customers c)

-- after: sealed during logical optimization, unsealed before physical planning
Filter(SEALED_SARG(o.customer_id, handle=#42))
  -> Join(orders o, customers c)
-- unsealed before index/scan planning back into SEARCH / IN-list probe
```

#### When it is valid

- The sealed predicate is a pure, deterministic membership or range-set test over a single column (or fixed expression) and constant literals, with its referenced columns still exposed to the optimizer for pushdown and pruning.
- The sealed operator preserves the exact three-valued NULL semantics of the original `IN` / `SEARCH` predicate (including whether `NULL` is present in the list).
- Unsealing must run before physical planning, cost estimation, and index/partition pruning so downstream phases still see the individual values or bounds.
- Sealing is only worth enabling above a size threshold (e.g. hundreds of elements); small `IN` lists benefit from full simplification, contradiction detection, and range merging with sibling predicates.
