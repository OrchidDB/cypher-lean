---
id: "col.rle-exec"
title: "Run-length and constant-block execution"
---

Run-length encoding (RLE) stores repeated consecutive values as `(value, run_length)` pairs—common in sorted columns, low-cardinality attributes, and null/validity masks. Instead of expanding runs into flat arrays before running filters, projections, or aggregates, compressed execution operates directly on the runs: a predicate evaluates once per run, a constant-block expression computes a single output value for the whole run, and aggregates like `SUM` or `COUNT` fold an entire run in `O(1)` time (`value * run_length`).

Work disappears proportionally to the average run length. CPU instructions, memory bandwidth, and cache pressure drop from `O(rows)` to `O(runs)`, and downstream operators can keep the result in RLE or constant-vector form until an operator truly needs row-by-row alignment.

#### Example

```sql
-- metrics(region STRING [RLE], status INT [RLE], latency_ms DOUBLE)
SELECT region, count(*), sum(1) FROM metrics WHERE status = 200 GROUP BY region;
```

```text
-- before: expand RLE to flat vectors of 4,096 rows, filter and aggregate row by row
Scan(metrics) -> DecompressRLE -> FlatFilter(status = 200) -> FlatAgg(region, count(*))

-- after: evaluate predicate per run and accumulate counts by run length
ScanRLE(metrics.status, metrics.region)
  -> RLEFilter(status = 200)          -- tests 1 value per run, keeps matching run spans
  -> RLEAgg(region, count += run_len) -- adds run_len in O(1) per intersecting run
```

#### When it is valid

- The operator is pure and deterministic: a filter or scalar expression on a single RLE column produces identical output for every row in a run.
- For aggregates, the aggregate function must have a closed-form run update: `COUNT(*) += run_len`, `COUNT(col) += run_len` (when non-null), `SUM(col) += value * run_len`, `MIN`/`MAX` update once per run. Non-linear or order-sensitive aggregates require matching semantics.
- When combining two RLE columns (e.g., filtering `a` and aggregating `b`), run boundaries must be intersected (aligned by row-id intervals) so each aligned span has a constant value for both columns.
- `NULL` runs must be tracked explicitly so `COUNT(col)`, `SUM(col)`, and three-valued filter logic treat null runs identically to flat `NULL`s.

#### Pitfalls

- Short average run lengths (e.g., 1–2 rows) make run-intersection bookkeeping slower than vectorized flat execution; engines typically switch to flat vectors when run lengths fall below a threshold.
- Overflow in `value * run_len` for integer `SUM` must use the widened accumulator type, not the input column width.
