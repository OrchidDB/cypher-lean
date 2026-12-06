---
id: "phys.memoize"
title: "Parameterized inner-side result cache"
---

In a parameterized nested-loop join (or a correlated subquery / LATERAL evaluated per outer row),
the inner side is re-executed for each outer row. When outer rows repeat the same parameter
values, a **memoize** (result cache) node between the join and the inner side stores the inner
result keyed by those parameters, and serves repeated keys from the cache. With few distinct
keys and many outer rows, most inner executions disappear while the plan keeps the
pipelined, index-driven shape of a nested loop.

#### Example

```sql
SELECT o.id, (SELECT COUNT(*) FROM reviews r WHERE r.product_id = o.product_id)
FROM order_lines o;              -- 1M lines, 2k distinct products
```

```text
-- before
NestedLoop
  -> Scan order_lines
  -> Aggregate <- IndexScan reviews (product_id = o.product_id)   -- 1M executions
-- after
NestedLoop
  -> Scan order_lines
  -> Memoize (key: o.product_id, LRU)                              -- ~2k misses
       -> Aggregate <- IndexScan reviews (product_id = o.product_id)
```

#### When it is valid

- The inner side must depend only on the cache key: no volatile functions, no side effects, and a
  stable snapshot for the duration of the query.
- Cache-key equality must imply identical inner results. Values equal under the key's equality
  but distinguishable by the inner side break this: `0.0` vs `-0.0`, numerics of different scale,
  strings equal under a case-insensitive collation but used case-sensitively inside.
- NULL keys must be handled deliberately: either cached as a key value or bypassed.
- A cache entry that was evicted while partially filled must not be served as complete.

#### Pitfalls

Benefit hinges on the estimated number of distinct keys and on the cache fitting in memory; a low
hit ratio adds hashing and copying overhead to every row.

#### For a graph→SQL compiler

`OPTIONAL MATCH` and pattern comprehensions compiled to correlated `LEFT JOIN LATERAL` subqueries
often re-evaluate the same neighbourhood for repeated nodes; memoizing the lateral side keyed by
the node id removes the repetition without decorrelating.
