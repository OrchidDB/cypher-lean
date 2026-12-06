---
id: "stream.topn"
title: "Streaming Top-N strategies"
---

`ROW_NUMBER() OVER (PARTITION BY p ORDER BY s DESC)` filtered to `rn <= N` is planned as a streaming rank operator that keeps, per partition, enough rows to maintain the top N and emits changes as the ranking shifts. The output is always an update stream keyed by partition key plus rank (or partition key plus the input's unique key). The planner picks among strategies by the input changelog kind and key properties:

- **Append-fast:** input is insert-only. A new row either enters the top N (displacing the N-th) or is discarded, so state holds only N rows per partition.
- **Update-fast:** input is an update stream with an upsert key, and the sort key is known to change monotonically in the rank direction (e.g. `ORDER BY SUM(positive amount) DESC`). A row can only move up, so the operator still keeps a bounded buffer per partition.
- **Retract:** general update input. A row can fall out of the top N and a previously excluded row must replace it, so the operator keeps **all** rows of each partition in state.

A separate optimization omits the row number from the output when the user does not select it: then a new entrant only causes inserting it and deleting the one that fell out, instead of rewriting every row whose position shifted (up to N updates per input).

#### Example
```sql
-- top 3 products per category by running revenue (update-fast: SUM over positive amounts)
SELECT category, product, revenue FROM (
  SELECT *, ROW_NUMBER() OVER (PARTITION BY category ORDER BY revenue DESC) AS rn
  FROM (SELECT category, product, SUM(amount) AS revenue
        FROM sales GROUP BY category, product))
WHERE rn <= 3;   -- rn not projected: no-ranking-number output, fewer updates
```

#### When it is valid
- Update-fast relies on monotonicity proved by the planner (e.g. SUM of a column with a non-negative constraint or a COUNT); if a retraction can lower the value, it must fall back to retract mode.
- The no-rank-number form requires the sink key to be partition key plus a unique key of the row, not the rank.

#### Pitfalls
A Top-N over a non-windowed update stream holds state indefinitely; a windowed Top-N (over window TVF output) emits insert-only at window end and frees state.
