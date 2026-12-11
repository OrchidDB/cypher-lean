---
id: "order.companion-sets"
title: "Inner-join companion-set equivalence grouping"
---

Partitions the tables of a query into maximal subsets connected solely by inner joins (companion sets) and maintains per-set equi-join equivalence maps. Within a companion set, inner-join predicates can be freely reordered and transitive equalities (`A.x = B.x AND B.x = C.x ⇒ A.x = C.x`) hold unconditionally without violating outer-join, semi-join, or anti-join reordering constraints.

Grouping inner-join-connected tables into companion sets lets hypergraph join enumerators (such as DPhyp) handle join cycles, construct minimal conflict-free hyperedges, and derive valid alternative join paths cleanly. Without companion sets, transitive equality propagation risks crossing outer-join null-producing boundaries and producing wrong results.

#### Example

```sql
-- before: outer join mixes with a cycle of inner joins
SELECT *
FROM a
JOIN b ON a.k = b.k
JOIN c ON b.k = c.k
LEFT JOIN d ON c.k = d.k;

-- after: companion sets = { {a, b, c}, {d} }
--   within {a, b, c}: equality map {a.k, b.k, c.k} allows enumerating (a ⋈ c) ⋈ b
--   across {a, b, c} -> {d}: LEFT JOIN hyperedge preserves ordering barrier
```

#### When it is valid

- Only tables linked by inner joins with standard equi-join predicates belong to the same companion set; outer joins, semi-joins, and anti-joins form boundaries between distinct companion sets.
- Equi-join columns merged into an equivalence class must have compatible comparison semantics (data type, collation, and `NULL` behavior) so derived predicates produce identical matches.
- Non-equijoin predicates or predicates referencing multiple companion sets retain their full conflict-set dependencies during join enumeration.
