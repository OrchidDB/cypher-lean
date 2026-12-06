---
id: "cost.extended-stats"
title: "Multi-column and correlated statistics"
---

Estimators combine predicates by multiplying selectivities, assuming the columns are independent. Real schemas are full of correlated columns — `city` determines `zip` almost entirely, `make` and `model` are dependent, `order_date` and `ship_date` move together — and independence underestimates conjunctions by orders of magnitude. Underestimates are the dangerous direction: they make the optimizer choose nested loops and skip parallelism on inputs that are actually large.

Multi-column statistics capture this explicitly:

- **Functional-dependency degrees:** the fraction of rows for which column A determines B. With a strong `zip → city` dependency, `zip = … AND city = …` is estimated as just the `zip` selectivity.
- **Multi-column NDV:** distinct counts of column groups, used for GROUP BY output size and for multi-column join estimates.
- **Multi-column MCV lists / histograms:** joint frequencies of value combinations, which handle partial or value-specific correlation that FD degrees cannot.

#### Example
```sql
CREATE STATISTICS addr_stats (dependencies, ndistinct, mcv) ON city, zip FROM addresses;
ANALYZE addresses;
-- before: sel(city='Springfield') * sel(zip='62704') = 0.01 * 0.0001 -> estimate 1 row
-- after:  zip -> city dependency degree ≈ 1  -> sel ≈ sel(zip) -> estimate 100 rows
SELECT * FROM addresses WHERE city = 'Springfield' AND zip = '62704';
-- ndistinct(city, zip) also fixes: SELECT city, zip, COUNT(*) ... GROUP BY city, zip
```

#### When it is valid
- Statistics must be declared (or auto-discovered) for the exact column groups; the number of possible groups is exponential, so systems rely on user declaration, workload-driven discovery, or declared keys.
- FD degrees apply to equality predicates; ranges and IN-lists use the multi-column MCV/histogram if present.
- Declared constraints (primary keys, unique keys) imply exact FDs and need no statistics.

#### Pitfalls
FD-based estimation assumes the predicates are consistent: `zip = '62704' AND city = 'Boston'` matches nothing but is estimated like `zip = '62704'` alone. Correlation across tables (join-crossing correlation) is not covered by single-table extended statistics at all.
