---
id: "col.candidate-list-algebra"
title: "Headless columnar candidate-list algebra"
---

In a classic operator-at-a-time columnar engine, evaluating a filter (`WHERE a > 10 AND b = 'x'`) by copying surviving values into new intermediate columns wastes memory bandwidth and breaks positional row alignment across columns of the same table. Even storing an explicit array of matching row IDs (OIDs) is wasteful when a filter keeps almost all rows or selects a contiguous range.

Candidate-list algebra replaces materialized filtered copies with a lightweight, polymorphic *candidate list* of active OIDs passed alongside every base column through all downstream operators (selects, projections, joins, and aggregations). The candidate list chooses the most compact representation for the active set: a dense `[lo, hi)` range (two integers, $O(1)$ space), a sorted array of matching OIDs for selective filters, a negative delete-exception list (`[lo, hi) \ deleted_oids`) when only a few rows are deleted, or a dense bitmask. Every operator reads only the candidate positions and emits a narrowed candidate list, deferring payload materialization until the final projection.

#### Example

```sql
SELECT SUM(amount)
FROM orders
WHERE region = 'US' AND status = 'PAID';
```

```text
-- before: copy orders.status and orders.amount for region='US', then copy again for status='PAID'

-- after (candidate-list algebra):
--   c0 = DenseRange(0, N) \ deleted_oids            -- O(deletes) representation
--   c1 = select(orders.region, c0, '= US')          -- sorted OID list or bitmask
--   c2 = select(orders.status, c1, '= PAID')        -- narrowed candidate list
--   out = sum(orders.amount, c2)                    -- reads only c2 positions, zero copies
```

#### When it is valid

- Base columns of a table share a common, aligned dense OID coordinate space (a "headless" columnar layout where row position serves as the implicit key).
- Candidate lists must maintain strictly increasing (sorted, duplicate-free) OID order so that operators can intersect, difference, and iterate them in a single cache-friendly forward pass.
- Negative exception lists and bitmasks must respect transaction visibility (MVCC) so deleted or uncommitted OIDs are excluded from the initial scan candidate list before any predicate runs.
