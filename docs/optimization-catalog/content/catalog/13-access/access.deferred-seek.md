---
id: "access.deferred-seek"
title: "Deferred table seek on secondary index lookups"
---

When a secondary index scan retrieves a row identifier (`rowid` / TID) and the query also reads non-indexed columns, eagerly probing the base table for every index hit wastes random I/O if a subsequent filter (on an indexed column, another index, or a join condition) rejects the row. Deferred seek emits a lazy cursor-seek instruction that only probes the base table B-tree when an actual non-indexed column is read.

#### Example

```sql
-- Index on orders(status, total); payload is only in the base table
SELECT o.payload
FROM orders o
WHERE o.status = 'open' AND o.total > 1000;

-- Plan:
--   IndexSeek(orders_status_total, status='open' AND total>1000)
--   DeferredSeek(orders, rowid)   -- skipped if post-index filter rejects
--   Column(orders, payload)       -- triggers seek only for surviving rows
```

#### When it is valid

- The secondary index must store an exact row locator (`rowid` / primary key) into the base table, and the base table cursor must remain open for the lifetime of the loop.
- No write to the base table may invalidate the deferred cursor position between the index hit and the lazy column read.
- Equivalent to late materialization at the single-row B-tree cursor level.
