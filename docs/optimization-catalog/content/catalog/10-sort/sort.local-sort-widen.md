---
id: "sort.local-sort-widen"
title: "Local sort widening pushdown"
---

When a query requires a wider sort order `(a, b)` above an operator pipeline that already performs a narrower local sort on prefix `(a)`—for example, a window function partitioned by `a` and ordered by `b` stacked above a merge join or streaming aggregate on `a`—naive planning executes two separate sorts. Local sort widening pushes the wider sort key `(a, b)` down through order-preserving operators onto the lower sort so a single sort satisfies both the lower operator's `(a)` requirement and the upper operator's `(a, b)` requirement. The trade-off is slightly higher comparison cost in the single sort (and carrying column `b` through intermediate operators), which is almost always cheaper than sorting the dataset twice.

#### Example

```sql
-- before: two local sorts — Sort(cust_id) for merge/agg, then Sort(cust_id, ts) for window
SELECT cust_id, ts,
       SUM(amount) OVER (PARTITION BY cust_id ORDER BY ts) AS running_total
FROM (
  SELECT cust_id, ts, amount FROM orders WHERE status = 'paid'
) o;
-- plan before: Window(cust_id, ts) -> Sort(cust_id, ts) -> Filter -> Sort(cust_id) -> Scan orders

-- after: single widened local sort on (cust_id, ts) satisfies both requirements
-- plan after:  Window(cust_id, ts) -> Filter -> Sort(cust_id, ts) -> Scan orders
```

#### When it is valid

- Every intermediate operator between the upper and lower sorts preserves the widened ordering `(a, b)` (e.g., `Filter`, `Projection`, `Limit`, or order-preserving `Join`).
- The lower sort's key list `(a)` is a strict prefix of the widened sort's key list `(a, b)` with matching sort directions (`ASC`/`DESC`) and null ordering (`NULLS FIRST`/`NULLS LAST`).
- All columns in the suffix `(b)` are available at the lower sort's input (not computed by an intermediate operator above it).
