---
id: "col.bit-sliced-range"
title: "Bit-Sliced Range Index (BSI)"
---

Standard inverted bitmap indexes answer equality predicates (`col = 42`) in $O(1)$ bitmap lookups, but evaluating a range predicate (`col BETWEEN 1000 AND 5000`) over a high-cardinality numeric column requires OR-ing thousands of distinct value bitmaps or falling back to a full forward-column scan.

A Bit-Sliced Index (BSI; O'Neil & Quass, SIGMOD 1997) decomposes each non-null $b$-bit integer (or order-preserving dictionary ID) vertically into $b$ bit slices, storing one compressed bitmap (typically a Roaring bitmap) per bit position plus an existence bitmap (`ebm`) for non-null rows. Evaluating any range predicate (`<`, `<=`, `>`, `>=`, `BETWEEN`) walks the bit slices from most-significant bit to least-significant bit, accumulating `GT`, `LT`, and `EQ` Roaring bitmaps using at most $O(b)$ bitwise operations—completely independent of value cardinality and without reading the forward column. The same bit-slice structure also supports exact `SUM` (summing `2^k * popcount(slice[k] & filter)`) and `TOP-K` selection via bitwise pruning.

#### Example

```sql
SELECT COUNT(*)
FROM transactions
WHERE amount >= 1000 AND amount <= 5000;
```

```text
-- before: scan forward column amount for every row (or OR 4001 inverted value bitmaps)

-- after (Bit-Sliced Range Index over 32-bit amount):
--   res_ge = bsi_ge(amount_bsi, 1000)      -- <= 32 Roaring bitwise ops (AND/OR/ANDNOT)
--   res_le = bsi_le(amount_bsi, 5000)      -- <= 32 Roaring bitwise ops
--   count  = popcount(res_ge & res_le)     -- zero forward-column reads
```

#### When it is valid

- Values must be mapped to a fixed-width unsigned integer representation that preserves the column's sort order (signed integers bias by flipping the sign bit; IEEE-754 floats map via order-preserving bit flips; dictionary-encoded columns require a sorted dictionary).
- `NULL` rows must be excluded from all bit slices and tracked via the existence bitmap (`ebm`) so range queries and `!=` predicates never match `NULL`s.
- For mutable tables, the BSI is maintained per immutable segment (with a small unindexed delta or per-segment rebuild on compaction).

#### Pitfalls

- When values span a wide range with few distinct values, storing bit slices over the raw numeric width uses more bitmaps than indexing the compact sorted dictionary IDs (which need only $\lceil \log_2(\text{NDV}) \rceil$ slices).
