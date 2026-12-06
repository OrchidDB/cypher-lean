---
id: "cost.histograms"
title: "Histograms, MCVs and NDV sketches"
---

Single-column statistics turn a predicate into a selectivity estimate. The base is the row count and the **number of distinct values (NDV)**; with only those, an equality predicate is estimated as 1/NDV under a uniformity assumption, and an equi-join as |R|·|S| / max(NDV(R.a), NDV(S.b)). Real data is skewed, so systems add:

- **Most-common-value (MCV) lists:** the top values with their frequencies. Equality on an MCV uses its exact frequency; other values share the remaining mass divided by the remaining NDV. MCV lists on both sides of a join also give better join estimates.
- **Histograms:** bucket boundaries over the non-MCV values, usually **equi-depth** (each bucket holds the same number of rows) because that bounds error for range predicates on skewed data better than equi-width. Ranges are estimated by summing whole buckets and interpolating inside partial ones.
- **NDV sketches:** exact distinct counts need a full pass with memory linear in NDV. HyperLogLog-style sketches give a few-percent error in kilobytes, and are mergeable, so per-partition sketches combine into table-level NDV and can be maintained incrementally.

Statistics are typically built from a **sample** (row- or block-level). Histograms and MCVs sample well; NDV does not, since rare values are mostly unseen — a reason to prefer sketches computed over all rows when affordable.

#### Example
```sql
-- orders(status): 'shipped' is 90% of rows; 20 other values share 10%
ANALYZE orders;   -- sample -> MCV list, equi-depth histogram, n_distinct per column
-- before (NDV only): WHERE status = 'shipped' estimated at 1/21 ≈ 5% of rows
-- after  (MCV):      'shipped' estimated at 90%; 'lost' at 10% / 20 = 0.5%
SELECT * FROM orders o JOIN customers c ON c.id = o.cust_id WHERE o.status = 'shipped';
-- a 5% estimate picks index nested loops; 90% picks hash join with a full scan
```

#### When it is valid
- Statistics describe the data at collection time; estimates drift with updates until re-analysis or incremental refresh.
- Per-column statistics say nothing about correlations between columns; combined predicates are multiplied under an independence assumption (see `cost.extended-stats`).
- Expressions (`lower(email) = …`, `ts::date = …`) need statistics on the expression, or the estimator falls back to default constants.

#### Pitfalls
Values beyond the histogram's last bound (e.g. today's timestamps in an append-heavy table) are estimated near zero until stats refresh, a classic cause of catastrophic nested-loop plans.
