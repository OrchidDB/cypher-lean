---
id: "col.bitpacked-simd"
title: "SIMD bit-packed and FOR predicate evaluation"
---

Columnar formats routinely store integer and dictionary-code columns using bit-packing or Frame-of-Reference (FOR) encoding, where values are shifted by a block minimum (`val - base`) and packed into `k`-bit widths (`k < 32` or `64`). Rather than unpacking a block into 32- or 64-bit integers in memory and then comparing each value in a scalar loop, SIMD bit-packed predicate evaluation shifts the comparison constant into the encoded domain (`c - base`) and evaluates predicates across multiple packed values simultaneously in wide SIMD registers (e.g., AVX2, AVX-512, NEON), emitting a dense bitmask or selection vector of matching row indices.

This eliminates both the memory traffic of writing unpacked vectors and branch mispredictions on selective filters. Because `k`-bit values pack densely, a single SIMD register can test 16 to 64 rows per instruction, keeping execution memory-bandwidth bound rather than CPU bound.

#### Example

```sql
-- orders(status_code INT [4-bit packed], order_day INT [FOR: base=19000, 10-bit packed])
SELECT count(*) FROM orders WHERE order_day >= 19500 AND order_day < 19600;
```

```text
-- before: unpack 10-bit FOR codes to INT32 array, then branch/compare per row
Scan(order_day) -> UnpackFOR(base=19000, width=10 -> INT32[4096]) -> ScalarFilter(19500 <= x < 19600)

-- after: translate bounds to encoded space [500, 600), compare in SIMD registers
ScanBitPacked(order_day, width=10)
  -> SIMDComparePacked(500 <= code < 600) -> Bitmask / SelectionVector
```

#### When it is valid

- The encoding is fixed-width bit-packing or order-preserving FOR (offset + bit-pack) over integers, dates, timestamps, or order-preserving dictionary codes.
- Bounds translated into the encoded domain (`c - base`) must handle out-of-range constants carefully: if `c - base < 0` or `c - base >= 2^k`, the predicate simplifies to always-true or always-false for the block without overflow or wrap-around.
- Signed vs unsigned comparison semantics must match the column type; FOR offsets convert signed ranges into unsigned `[0, 2^k - 1]` codes.
- `NULL` rows are masked out by intersecting the resulting bitmask with the column's validity bitmap (or checking validity before emitting selection-vector indices).

#### Pitfalls

- Delta-encoded blocks (where each value depends on the previous value) cannot be compared independently in parallel without prefix-sum decoding first.
- Very low selectivity filters followed by many downstream columns benefit from converting the bitmask into a compact selection vector of matching row offsets rather than passing sparse masks.
