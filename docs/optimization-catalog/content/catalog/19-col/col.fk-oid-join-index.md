---
id: "col.fk-oid-join-index"
title: "Pre-computed foreign-key OID join index"
---

Star-schema and normalized relational workloads repeatedly join fact tables to dimension tables along declared foreign-key to primary-key (FK–PK) relationships. Even with fast vectorized hash joins, rebuilding and probing a hash table on every query pays repeated CPU and memory costs for a relationship that is structurally fixed by schema constraints.

A pre-computed foreign-key OID join index materializes the FK–PK mapping as a hidden, persistent auxiliary column stored alongside the foreign-key table: for each row `i` in the child table, the join-index column stores the exact physical row ID (OID) of the matching row in the parent primary-key table (or `nil` if the FK is `NULL`). At query time, the optimizer rewrites an FK–PK equi-join directly into a positional OID fetch (projection) using the join-index column, completely eliminating hash-table construction, probing, and key comparisons.

#### Example

```sql
SELECT o.order_id, c.name
FROM orders o
JOIN customers c ON o.customer_id = c.customer_id;
```

```text
-- Schema has FOREIGN KEY (orders.customer_id) REFERENCES customers(customer_id)
-- Persistent join index: orders._fk_cust_oid[i] = physical OID of matching row in customers

-- before: HashJoin(o.customer_id = c.customer_id)

-- after (FK OID join index):
--   c_oids = select_not_null(orders._fk_cust_oid)
--   c.name = projection(c_oids, customers.name)   -- O(1) positional fetch, no hash join
```

#### When it is valid

- A declared and enforced foreign-key constraint guarantees that every non-null FK value matches at most one unique row in the referenced PK table.
- The join-index column must be kept transactionally consistent with inserts, updates, and deletes on both the child and parent tables (including row-ID stability or compaction updates in the parent table).
- For an inner join, `NULL` entries in the join-index column must be filtered out; for a `LEFT OUTER JOIN` with the child table on the outer side, `NULL` OIDs are preserved and project `NULL` for parent columns.
- Additional predicates on the parent table can be evaluated via positional lookup through the join-index OIDs before materializing other parent columns.

#### For a graph→SQL compiler

When compiling Cypher edge tables (`src_id`, `dst_id`) that reference node tables via foreign keys, FK OID join indexes turn multi-hop node-edge-node traversals into direct positional OID chases—effectively giving a relational columnar engine index-free adjacency.
