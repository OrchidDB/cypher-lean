---
id: "col.segment-topn-prune"
title: "Segment-level min/max Top-N pruning"
---

For `ORDER BY col LIMIT K` queries over multi-segment columnar tables, scanning every segment to find the global Top-K rows reads large amounts of data whose values cannot possibly enter the final result. Segment-level min/max Top-N pruning orders segments by their per-segment `min` (for `ASC`) or `max` (for `DESC`) metadata and skips entire segments once at least `K` qualifying rows are provably smaller (or larger) than a remaining segment's best possible value.

This pruning extends beyond unfiltered tables to queries with `WHERE` filters or row-level security predicates whenever the engine can establish a sound lower bound on how many rows in a segment satisfy the filter (for example, segments where zone maps prove the filter holds for every row, or after counting fast index hits). Once the cumulative lower bound of surviving rows in earlier segments reaches `K`, any segment whose `min` exceeds the `K`-th cutoff value is pruned without touching its data pages.

#### Example

```sql
SELECT event_id, created_at
FROM events
WHERE region = 'us-east'
ORDER BY created_at ASC
LIMIT 100;
```

```text
-- Segment metadata (all rows in seg1..seg3 match region = 'us-east'):
--   seg1: min=2025-01-01, max=2025-01-05, guaranteed_rows=5000
--   seg2: min=2025-01-04, max=2025-01-10, guaranteed_rows=4000
--   seg3: min=2025-01-06, max=2025-01-15, guaranteed_rows=6000

-- before: scan seg1, seg2, seg3 -> global TopN(100)
-- after:  seg1 alone guarantees >= 100 rows with created_at <= 2025-01-05;
--         seg3 (min 2025-01-06 > 2025-01-05) is pruned; scan only seg1 and seg2
```

#### When it is valid

- Per-segment `min`/`max` bounds on the leading `ORDER BY` key are exact or conservative (never tighter than the true values) and account for the query's `NULLS FIRST` / `NULLS LAST` ordering.
- The lower bound on matching rows per segment is provably sound after accounting for all `WHERE` predicates, row-level security filters, and deleted/uncommitted rows.
- Ties at the `K`-th cutoff must be handled conservatively: if secondary `ORDER BY` keys exist, a segment whose `min` equals the cutoff (`min == cutoff`) cannot be pruned.
