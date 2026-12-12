---
id: "col.min-competitive-topn"
title: "Cross-Driver Min-Competitive Top-N Bound Pushback"
---

In a parallel Top-N query (`ORDER BY score DESC LIMIT K`), each scan driver or segment worker typically maintains its own local Top-$K$ heap and only merges them at the end. While a single driver can skip blocks or postings worse than its own local $K$-th value, slow drivers—or drivers scanning segments with lower values—keep processing rows that are already far worse than the global $K$-th best value discovered by faster drivers.

Cross-driver min-competitive Top-N bound pushback periodically (or atomically) aggregates the local $K$-th bounds across all parallel drivers into a shared global competitive threshold and pushes that tightened bound back into every driver's storage and segment readers. Readers use the shared bound with BKD trees, min/max block metadata, or block-max postings (e.g., WAND / Block-Max WAND) to skip entire segments, blocks, and documents that cannot beat the global threshold.

#### Example

```sql
-- orders(id BIGINT, amount DOUBLE, created_at TIMESTAMP)
SELECT id, amount FROM orders
ORDER BY amount DESC
LIMIT 20;
```

```text
-- before: each parallel driver only prunes against its own local 20th-best amount
Driver 1 (local 20th = 950.0) -> skips blocks with max < 950.0
Driver 2 (local 20th = 120.0) -> scans blocks with max in [120.0, 950.0) unnecessarily

-- after: global threshold = 950.0 pushed back to all drivers' segment readers
GlobalBound.update(local_kth) => shared_min_competitive = 950.0
Driver 2 reader receives 950.0 -> skips all blocks/BKD subtrees with max < 950.0
```

#### When it is valid

- The shared bound is updated monotonically (only tightened, never loosened) and equals at most the true global $K$-th best value seen so far (for example, computed from the $K$-th element of the merged local heaps, or safely bounded by the minimum across any driver's local $K$-th only once at least $K$ total rows have been observed across the query).
- When ties at the $K$-th value must be preserved or resolved by a secondary sort key, the pushed bound uses a non-strict comparison (`< bound` rather than `<= bound`) so tied candidates are not prematurely pruned.
- The storage reader's pruning metadata (block min/max, BKD bounds, block-max scores) is sound (never underestimates a block's maximum for `DESC` or overestimates its minimum for `ASC`).
