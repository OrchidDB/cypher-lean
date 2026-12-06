---
id: "access.sample"
title: "TABLESAMPLE & approximate execution"
---

When an exact answer is not required, the engine reads only a fraction of the data and scales or bounds the result. `TABLESAMPLE` lets the user request it explicitly: `SYSTEM` (block-level, cheap, clustered) or `BERNOULLI` (row-level, independent per row, but every block is still read). Approximate execution goes further: aggregates over a sample with error bounds, sketches (HyperLogLog for `COUNT(DISTINCT)`, t-digest/KLL for percentiles, Count-Min for heavy hitters) that replace exact state with small mergeable summaries, and pre-built stratified samples. The work saved is I/O (block sampling) or state (sketches replace hash tables of all distinct values).

Optimizers also use sampling internally to collect statistics and to estimate selectivity of complex predicates at plan time.

#### Example

```sql
-- before: exact, reads all of events and keeps every distinct user_id in memory
SELECT country, COUNT(DISTINCT user_id) FROM events GROUP BY country;
-- after: sketch-based, fixed state per group
SELECT country, APPROX_COUNT_DISTINCT(user_id) FROM events GROUP BY country;
-- or a 1% block sample, scaling the count
SELECT country, COUNT(*) * 100 AS est FROM events TABLESAMPLE SYSTEM (1) GROUP BY country;
```

#### When it is valid

- Only when the user opts in (sample clause, approximate function, or an explicit error/accuracy setting); never as a silent substitution for an exact query.
- Block sampling is unbiased only if values are not correlated with physical placement; for clustered data, prefer row-level or stratified samples.
- Scaling is valid for `COUNT`/`SUM` (linear); `COUNT(DISTINCT)`, `MIN`/`MAX` and quantiles do not scale from a sample and need sketches or are simply biased.
- `REPEATABLE (seed)` is required if the same sample must be seen twice (e.g. a self-join).

#### Pitfalls

- Sampling before a selective join or filter can leave too few rows for meaningful results; sample the fact table, not the result of an anti-join.
- Groups with few rows vanish from a uniform sample; stratified sampling exists for this reason.
- Sketches are mergeable, which makes them a natural fit for pre-aggregation and streaming state.
