---
id: "phys.distributed-lookup-join"
title: "Batched distributed lookup join & index-join folding"
---

In distributed key-value backed SQL engines, a naive nested-loop index join issues one network RPC per outer row, and looking up via a secondary index adds a second round-trip per match to fetch non-indexed columns from the primary table (an index-join back-fetch). Planning a **batched lookup join** accumulates batches of outer join keys into a single multi-span KV request against the primary or secondary index (including virtual/computed columns and pushed right-side filters), and **index-join folding** folds the join directly below the back-fetch so only surviving joined rows incur primary-table point lookups. This cuts distributed RPC count and latency by orders of magnitude, at the cost of buffering one batch of outer rows in memory.

#### Example

```sql
-- Secondary index on orders(cust_id) stores (cust_id, order_id); amount lives in primary table
SELECT c.name, o.amount
FROM customers c JOIN orders o ON c.id = o.cust_id
WHERE c.region = 'EU';

-- before: per-row index lookup + eager back-fetch of all orders columns before filtering/joining
-- HashJoin(c.id = o.cust_id) -> [Scan customers(region='EU'), IndexJoin(primary) -> Scan idx_cust_id]

-- after: batched lookup into idx_cust_id, then back-fetch primary rows only for matched keys
-- IndexJoin(orders primary) -> BatchedLookupJoin(idx_cust_id, batch=1000) -> Scan customers(region='EU')
```

#### When it is valid

- The inner table has an index whose key prefix matches equality predicates against outer columns (including virtual/stored computed columns indexed on the inner side).
- The outer input is selective enough that batched point lookups cost less than scanning and shuffling the inner table for a hash or merge join.
- Folding a join below an index back-fetch is valid when the join condition and any pushed inner filters depend only on columns covered by the secondary index.
