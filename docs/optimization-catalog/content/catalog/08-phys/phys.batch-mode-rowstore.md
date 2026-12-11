---
id: "phys.batch-mode-rowstore"
title: "Batch Mode on Rowstore (BMOR)"
---

Applies heuristic gating and cost-based selection to execute analytical operators—such as hash joins, hash aggregates, window functions, and sorts—in vectorized batch mode (processing blocks of ~900 rows at a time in columnar vectors) directly over standard B-tree or heap rowstore tables, without requiring a columnstore index. Processing rows in cache-friendly batches amortizes per-tuple virtual-call and expression-evaluation overhead across hundreds of rows, dramatically cutting CPU time on large scans and aggregations.

Because converting row-oriented pages into columnar batches adds setup overhead, the optimizer gates batch mode on estimated scan size and the presence of batch-eligible analytical operators, then compares row-mode and batch-mode plan costs so small OLTP point lookups stay in low-latency row mode.

#### Example

```sql
-- analytical aggregation over a large rowstore (B-tree/heap) table
SELECT region, SUM(amount)
FROM orders
WHERE order_date >= '2024-01-01'
GROUP BY region;

-- before (row mode):
--   Hash Aggregate (Row Mode) <- Index/Table Scan orders (Row Mode, 1 row/call)
-- after (batch mode on rowstore):
--   Hash Aggregate (Batch Mode) <- Rowstore Batch Adapter <- Index/Table Scan orders (~900 rows/batch)
```

#### When it is valid

- The query must contain batch-eligible analytical operators (e.g., hash join, hash aggregate, window aggregate, sort) over a rowstore input large enough to pass the heuristic cardinality threshold.
- Referenced column types must be supported by the vectorized batch engine (typically excluding certain LOB, XML, or sparse/in-memory-specific storage formats).
- Execution semantics—including null handling, collations, and spill behavior—must remain identical to row-mode execution.
