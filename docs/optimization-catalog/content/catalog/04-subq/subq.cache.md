---
id: "subq.cache"
title: "Memoize correlated subqueries per parameter value"
---

When a correlated subquery cannot be (or is not) decorrelated, the executor can at least avoid
recomputing it for repeated correlation values. It keeps a cache keyed on the parameter tuple
(the outer columns the subquery references) and returns the cached result on a hit. The win is
proportional to outer rows ÷ distinct parameter values: a subquery correlated on a
low-cardinality column (country, status, department) runs a handful of times instead of once per
row. If the outer input is already sorted or grouped on the parameter, a one-entry cache
(re-evaluate only when the value changes) gets the full benefit with constant memory.

#### Example
```sql
-- before: subquery evaluated once per employee
SELECT e.name FROM emp e
WHERE e.salary > (SELECT AVG(salary) FROM emp x WHERE x.dept = e.dept);
```
```text
-- after: evaluated once per distinct dept
Filter e.salary > SubPlan(dept = e.dept)
  SubPlan: Cache [key: e.dept, LRU] ← Aggregate AVG ← Scan emp x [x.dept = $dept]
  Scan emp e
```

#### When it is valid
- The subquery is deterministic and side-effect free, and reads only the same snapshot
  throughout the query.
- Its result depends only on the parameters in the cache key. Every outer reference must be
  part of the key, including ones in nested subqueries.
- Key equality must match how the subquery distinguishes values. NULL must be a valid key
  (NULL = NULL for the cache, even though `=` would say UNKNOWN). Values that compare equal but
  behave differently must not share an entry. Examples: case- or accent-insensitive collations,
  `1.0` vs `1.00` with display scale, `-0.0` vs `0.0`, trailing-space padding semantics. If the
  subquery could observe the difference, the key needs a stricter equality.

#### Pitfalls
- Unbounded caches can blow memory when parameters are nearly unique. In that case the cache
  only adds hashing and eviction overhead. Implementations need a cost estimate based on
  parameter NDV and a size limit with eviction.
- Decorrelation (join + group) is usually better when it applies. Caching is the fallback for
  shapes that resist unnesting, or a complement when the outer side is small.
