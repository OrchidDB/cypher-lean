---
id: "col.for-const-fold"
title: "Frame-of-Reference (FOR) filter & constant folding"
---

Frame-of-Reference (FOR) compression encodes an integer column (or block) by subtracting a base reference value `min_val` from every element and bit-packing the resulting small unsigned deltas `d[i] = v[i] - min_val` into narrow integer widths (such as 8- or 16-bit integers). Naively evaluating filters or arithmetic over a FOR-compressed column requires widening and adding `min_val` back to every element first.

FOR filter and constant folding pushes both predicates and affine arithmetic directly into the compressed representation. A theta-select predicate `col < c` (or `=`, `<=`, `>`, `>=`, `BETWEEN`) is rewritten to compare the narrow deltas directly against the shifted constant `c - min_val`, keeping SIMD lanes wider and memory bandwidth lower—and short-circuiting the entire block in $O(1)$ if the shifted bound falls outside the delta range `[0, max_delta]`. Likewise, constant addition or subtraction (`col + k`, `col - k`) is folded directly into `min_val` in $O(1)$ metadata time without reading or modifying a single delta value.

#### Example

```sql
SELECT price + 100 AS adjusted_price
FROM items
WHERE price >= 1050 AND price <= 1100;
```

```text
-- FOR block metadata: min_val = 1000, deltas stored as uint8 in [0..255]

-- before: decompress every delta -> int64(delta + 1000), filter [1050..1100], add 100

-- after:
--   filter pushed onto uint8 deltas: delta >= 50 AND delta <= 100  (no decompression)
--   arithmetic folded in O(1):       new FOR view with min_val = 1100 (zero data copy)
```

#### When it is valid

- Integer arithmetic must be checked for overflow and underflow before shifting constants or updating `min_val`: if `c - min_val` underflows below `0` or exceeds the delta type's maximum, the predicate must resolve to an empty or full block match rather than wrapping around.
- Constant folding `col + k` into `min_val` is valid only when `min_val + k` and `max_val + k` stay within the logical column type's range (no signed/unsigned overflow).
- `NULL` sentinel values (if stored inline rather than in a separate null bitmap) must be excluded from both shifted comparisons and folded arithmetic so `NULL + k` remains `NULL`.
