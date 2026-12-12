---
id: "col.dict-agg"
title: "Dictionary-encoded grouping and aggregation"
---

When a `GROUP BY` key is dictionary-encoded within a segment or row group, the engine can group directly on the dense integer dictionary codes instead of decoding strings and hashing them. Rather than probing a general-purpose hash table with variable-length keys, each dictionary code indexes straight into a flat array of aggregate states (`state[code]`), and the dictionary is decoded only once per surviving group at the end of the segment.

This eliminates per-row string materialization, string hashing, hash-table probing, and key equality comparisons. For low-to-moderate cardinality columns, random hash-table lookups turn into L1/L2-cache-resident array indexing, dramatically speeding up partial aggregation.

#### Example

```sql
-- orders(region STRING [dict-encoded, 32 distinct], amount DECIMAL)
SELECT region, sum(amount) FROM orders GROUP BY region;
```

```text
-- before: decode region per row, hash string, probe hash table
Scan(orders) -> Decode(region) -> HashAgg(key=region:STRING, sum(amount))

-- after: direct-indexed partial aggregation on integer codes, decode once per group
Scan(orders.region_codes, orders.amount)
  -> ArrayAgg(index=code[0..31], sum(amount))   -- no hashing, no string decode per row
  -> DecodeKeys(dict[code] -> region)           -- 32 lookups total
  -> FinalHashAgg(key=region, sum(partial_sum)) -- merge across segments
```

#### When it is valid

- Each distinct dictionary entry in the segment maps to a unique grouping value under the query's equality and collation semantics (no two distinct codes compare equal under a case-insensitive or accent-insensitive collation, unless normalized first).
- The aggregate function is decomposable into partial and final states (or the query reads a single segment with one dictionary) so per-segment code-indexed states can be merged after decoding.
- `NULL`s are tracked in a dedicated slot outside the dictionary code range so they group together per SQL `GROUP BY` rules.
- Multi-column `GROUP BY` can use direct array indexing only when the product of dictionary sizes fits a small budget; otherwise codes are packed into a fixed-width integer key for a compact hash table.

#### Pitfalls

- Different row groups or segments have independent local dictionaries, so partial aggregates must decode codes back to values (or remap them to a global dictionary) before merging across segments.
- If a segment falls back to plain encoding partway through, the operator must seamlessly switch or spill to a value-based hash table.
