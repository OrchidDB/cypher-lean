---
id: "mat.result-cache"
title: "Query & sub-plan result caching"
---

Store the result of a query, or of a sub-plan, keyed by a fingerprint of its normalized text or plan plus parameter values, and return it on a later identical request without executing. Variants: whole-query result caches; per-operator caches inside a plan (memoizing an inner-side subtree of a nested loop or a correlated subquery by its correlation values, so repeated outer values hit the cache); and client- or middle-tier caches. The saving is the entire execution cost for hits, which is why dashboards with repeated queries benefit most.

#### Example

```sql
-- correlated subquery; many orders share few customer_ids
SELECT o.id,
       (SELECT c.tier FROM customers c WHERE c.id = o.customer_id) AS tier
FROM orders o;
```

```text
-- after: memoize the inner side by its parameter
NestedLoop(outer: Scan(orders))
  Memoize(key: o.customer_id, cache size N)
    IndexSeek(customers, id = o.customer_id)
```

#### When it is valid

- The cached computation must be deterministic in its key: no volatile functions, no `now()`/`current_user`/session settings that are not part of the key, no dependence on row order unless order is part of the result.
- Invalidation: any change to an underlying table (or a policy affecting it, e.g. row-level security, grants) must invalidate or version the entry. Under snapshot isolation, a hit is valid only if the cached result was computed at a snapshot equivalent to the reader's.
- Per-operator memoization needs equality semantics on the key that match the inner predicate: `0.0` vs `-0.0`, collation-equal strings, and NULL keys (an `=` lookup never matches NULL, so the cache entry is empty, not "unknown").

#### Pitfalls

- Hit rate is low when parameters have many distinct values; the cache costs memory and hashing on every miss. Size estimates rely on distinct-value statistics of the key.
- Row-level security and per-user functions make results user-dependent; the user/role must be in the key.
- Caching results across transactions in a read-your-writes session must see the session's own uncommitted changes.
