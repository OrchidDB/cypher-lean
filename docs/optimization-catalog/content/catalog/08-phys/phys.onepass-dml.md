---
id: "phys.onepass-dml"
title: "Single-pass in-place DELETE / UPDATE without rowid buffering"
---

To prevent the **Halloween problem**—where an `UPDATE` or `DELETE` modifies an index or table while scanning it and accidentally revisits or skips rows—engines conservatively run DML in two passes: first scan the table and buffer all matching row IDs (or primary keys) into an ephemeral table or `RowSet`, then loop over the buffered IDs to perform the mutations. **Single-pass in-place DML** eliminates that materialization step whenever the scan is provably immune to self-interference, such as when `WHERE` matches at most one row via a unique/primary key or when the scan iterates over a table/index whose key columns are not modified by the `UPDATE` (or in a `DELETE` that safely advances its cursor). This removes temp-space writes and halves B-tree traversal work for point and narrow-range mutations.

#### Example

```sql
-- Point UPDATE on primary key (at most one row matches)
UPDATE orders SET status = 'shipped' WHERE order_id = 9001;

-- before (two-pass): scan pk_orders -> collect rowid into RowSet -> seek rowid -> update
-- after  (one-pass): seek pk_orders(order_id = 9001) -> update row directly in place
```

#### When it is valid

- **Unique/point match**: the `WHERE` predicate constrains a unique or primary key to a single point (or `LIMIT 1` without a conflicting `ORDER BY`), so at most one row is visited and revisited rows are impossible.
- **In-place multi-row `DELETE` / `UPDATE`**: the storage cursor supports safe deletion/modification during iteration, no modified column belongs to the index being scanned, and no `BEFORE`/`AFTER` triggers, foreign-key cascades, or subqueries read the target table in a way that observes partial mutations.
- Must fall back to two-pass rowid buffering whenever an `UPDATE` alters a key of the driving index or when triggers/constraints could be affected by mid-scan mutations.
