---
id: "phys.vectorize"
title: "Vectorized and compiled execution"
---

Tuple-at-a-time interpretation spends most of its time on virtual calls and type dispatch. Two
remedies dominate: **vectorized** execution processes batches of values per operator call, with
tight per-type loops that the CPU can pipeline and SIMD-ize (MonetDB/X100, Boncz et al., CIDR
2005); **data-centric compilation** generates machine code for a whole pipeline so tuples stay in
registers between operators (Neumann, VLDB 2011). Many engines mix them, e.g. JIT-compiling only
expressions and tuple deforming.

The planner's choices: whether a query is worth compiling (compile time can exceed run time for
short queries), which expressions have vectorized or compiled implementations, and where to fall
back to the interpreter.

#### Example

```sql
SELECT SUM(price * (1 - discount)) FROM lineitem WHERE shipdate <= DATE '1998-09-01';
```

```text
-- before: interpreted, per row
Agg(sum) <- Filter(expr tree) <- Scan           -- ~10 virtual calls / row
-- after (vectorized): per 1024-row batch
Agg(sum_f64_batch) <- Filter(sel_le_date_batch) <- Scan(column batches)
-- after (compiled): one generated loop
for row in scan: if shipdate<=c: acc += price*(1-discount)
```

#### When it is valid

- Results must be bit-for-bit those of the interpreter: NULL propagation, overflow detection on
  integer and decimal arithmetic, and error behaviour.
- Short-circuit semantics: vectorized code often evaluates both branches of `AND`/`OR`/`CASE` on
  the whole batch. Expressions that can raise errors (division by zero, casts) must only be
  evaluated on rows where the original evaluation would have reached them, using selection
  vectors or by suppressing errors on inactive lanes.
- Floating-point reductions reordered for SIMD change rounding; exact types (DECIMAL, integers)
  must not be affected.

#### Pitfalls

Compilation cost should be gated on estimated work; plans with many rare code paths compile slowly.
