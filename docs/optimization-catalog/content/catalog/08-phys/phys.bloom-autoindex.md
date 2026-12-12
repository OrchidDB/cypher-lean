---
id: "phys.bloom-autoindex"
title: "Runtime Bloom filters on ephemeral indexes"
---

When an engine materializes an ephemeral (automatic) B-tree index or hash match set on the inner side of a join or outer-join probe, non-matching outer rows still pay an O(log N) B-tree search or hash-table lookup on every probe. Attaching a compact in-memory Bloom filter built alongside the ephemeral index lets probes reject definitely-absent keys in O(1) with a few cache-local bit tests before touching the B-tree.

#### Example

```sql
-- Query joining a large outer scan to an unindexed inner subquery
SELECT a.id, b.amount
FROM events a
JOIN (SELECT user_id, amount FROM active_users WHERE region = 'us') b
  ON a.user_id = b.user_id;

-- Plan:
--   Build ephemeral index + Bloom filter on b(user_id)
--   Scan events a -> BloomFilter.contains(a.user_id) -> Seek ephemeral index
```

#### When it is valid

- Join predicates must be equality comparisons whose hash normalization matches the engine's equality semantics (for example, integer `10` and float `10.0` must hash identically if the dialect treats them as equal, and collation rules must be respected).
- False positives are harmless (they fall through to the exact index probe); false negatives are forbidden.
- `NULL` join keys are skipped or handled consistently with SQL three-valued logic.
