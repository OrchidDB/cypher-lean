---
id: "access.zigzag-join"
title: "Zigzag join over secondary or inverted indexes"
---

When a query filters on two selective equality predicates covered by two *different* secondary indexes—such as `WHERE city = 'NYC' AND category = 'books'` with indexes `ix_city(city, id)` and `ix_cat(category, id)`—a single-index scan must read all rows matching one predicate and filter the other from the heap, while a bitmap-AND scan must materialize full TID/PK bitmaps in memory. A *zigzag join* exploits the fact that once the leading prefix of each secondary index is fixed to a constant, both index cursors yield primary keys in sorted order.

Instead of reading both lists completely, the zigzag join *leapfrogs* between the two index cursors: it seeks index B to `>=` the current primary key of index A, then seeks index A to `>=` the current primary key of index B, emitting a match whenever both cursors land on the same primary key. Large non-matching gaps are skipped in `O(log N)` via B-tree seeks without materializing bitmaps, and the same technique applies to intersecting two constant paths in an inverted JSONB or array index.

#### Example

```sql
-- schema: orders(id PK, customer_id, status, total)
-- indexes: ix_cust(customer_id, id), ix_status(status, id)
SELECT id, total
FROM orders
WHERE customer_id = 42 AND status = 'disputed';
```

```text
-- before                                       -- after
Filter(status = 'disputed')                     IndexJoin(orders@PK)
  IndexScan(orders@ix_cust, customer_id = 42)     ZigzagJoin(
                                                    ix_cust[customer_id = 42],
                                                    ix_status[status = 'disputed']
                                                  ) -- leapfrogs on shared trailing PK `id`
```

#### When it is valid

- Each participating index (or inverted-index span) must have all of its leading key columns fixed to single constant equality values, so that the remaining trailing primary-key columns are strictly sorted in the exact same direction and collation across all inputs.
- Both index scans must read from the same transactional snapshot so primary-key entries are consistent.
- Because the zigzag join outputs only the intersecting primary keys (and any columns stored in the indexes), a subsequent primary-key lookup (`IndexJoin`) is needed if the query projects non-covered columns.
- Cost-based trade-off: zigzag join shines when *both* predicates are individually moderately selective (say 5–10% each) while their intersection is tiny (0.01%); if one predicate already matches only a handful of rows, a plain single-index scan is cheaper than coordinating two B-tree cursors.
