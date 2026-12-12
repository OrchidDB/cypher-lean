---
id: "col.global-dict"
title: "Global dictionary rewrite across operators"
---

Local per-page or per-segment dictionaries force an engine to decode values at segment boundaries and before joins, shuffles, or global aggregations. A global dictionary assigns a single consistent integer code to every distinct value of a low-cardinality column across all segments of a table (or across a join-key domain). The optimizer can then rewrite scans, filters, hash joins, shuffles, and multi-stage aggregations to pass and process integer codes all the way up the plan, decoding back to strings only in the final projection.

By keeping values encoded across operator boundaries, the query avoids repeated string serialization in network exchanges, shrinks hash-table keys and probe payloads from variable-length strings to 2- or 4-byte integers, and enables direct integer comparisons in joins and global `GROUP BY` without per-segment remapping.

#### Example

```sql
-- sales(store_code STRING [global dict], amount DOUBLE)
-- stores(store_code STRING [shared dict], region STRING)
SELECT s.store_code, sum(f.amount)
FROM sales f JOIN stores s ON f.store_code = s.store_code
WHERE f.store_code <> 'TEST'
GROUP BY s.store_code;
```

```text
-- before: decode at scan, join/shuffle/aggregate on strings
HashAgg(f.store_code:STRING)
  -> HashJoin(f.store_code = s.store_code : STRING)
       -> Filter(store_code <> 'TEST') -> DecodeScan(sales)
       -> DecodeScan(stores)

-- after: stay in global integer codes until final output
Project(dict_decode(store_id) AS store_code, total)
  -> HashAgg(f.store_id:INT32, sum(amount))
       -> HashJoin(f.store_id = s.store_id : INT32)
            -> Filter(store_id <> 412) -> CodeScan(sales)
            -> CodeScan(stores)
```

#### When it is valid

- Every segment participating in the scan uses the same immutable mapping (or translates local codes to the global dictionary at the scan leaf via a small per-segment remap array).
- For joins on encoded keys, both sides must share the same dictionary domain, or the smaller side's keys must be looked up in the larger side's global dictionary before probing (with unmatched keys handled according to inner vs outer join semantics).
- Any expression on the column that is pushed into the encoded region must be rewritten over codes—either by evaluating the expression once over the dictionary table or by verifying that the operator only depends on equality (e.g., `=`, `<>`, `GROUP BY`, `COUNT(DISTINCT)`).
- Ordering (`ORDER BY`, `<`, `>`) on global codes is valid only if the global dictionary is order-preserving under the query's collation.

#### Pitfalls

- Maintaining a mutable global dictionary across concurrent loads requires careful versioning or background compaction; new values must not invalidate codes already cached in running queries.
- High-cardinality columns blow up the global dictionary size, negating memory savings and slowing down dictionary lookups during ingestion.
