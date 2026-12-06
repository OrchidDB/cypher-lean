---
id: "subq.any-all"
title: "ANY/ALL → MIN/MAX or semi/anti-join"
---

Quantified comparisons `x op ANY (subq)` and `x op ALL (subq)` are rewritten into either an
aggregate comparison or a join. `= ANY` is IN, so it becomes a semi-join. `<> ALL` is NOT IN, so
it becomes a null-aware anti-join. For ordering comparisons, `x > ANY (S)` behaves like
`x > MIN(S)` and `x > ALL (S)` like `x > MAX(S)`, with `<` mirroring to MAX/MIN. The aggregate
form computes one value (once if uncorrelated, or one grouped pass), so a quantified loop becomes
a scalar comparison. The alternative maps `> ANY` to a semi-join with an inequality condition and
`> ALL` to an anti-join on `x <= s`.

#### Example
```sql
-- before
SELECT id FROM products WHERE price > ALL (SELECT price FROM rivals);
-- after (rivals.price NOT NULL)
SELECT p.id FROM products p,
     (SELECT MAX(price) AS m, COUNT(*) AS n FROM rivals) r
WHERE r.n = 0 OR p.price > r.m;
```

#### When it is valid
- **ANY → MIN/MAX** is valid in a WHERE/ON conjunct (where UNKNOWN ≡ FALSE). MIN/MAX ignore
  NULLs, and an empty S gives NULL, which matches ANY's FALSE there. In the SELECT list or under
  NOT, ANY's UNKNOWN (no true comparison, some NULL) must be preserved, so you need a count of
  NULLs as well.
- **ALL → MAX/MIN** needs two fixes. `x > ALL (∅)` is TRUE, even when x is NULL, but MAX(∅) is
  NULL. That is why the `COUNT(*) = 0` disjunct is there. A NULL in S makes ALL UNKNOWN (or
  FALSE) whenever no comparison is false, while MAX ignores it. So either S is provably non-NULL,
  or the rewrite must also require `COUNT(*) = COUNT(s)`.
- **ALL → anti-join on `x <= s`** is correct only when neither x nor s can be NULL.
- Correlated subqueries: group by the correlation key and use a LEFT JOIN, so outer rows with an
  empty S still see n = 0.

#### Pitfalls
- Treating `x > ALL (subq)` as `x > (SELECT MAX …)` without the emptiness check silently drops
  every row when the subquery is empty, the mirror image of the COUNT bug.
- `= ALL` and `<> ANY` have no MIN/MAX form. `= ALL` holds iff S is empty, or S has no NULLs and
  MIN = MAX = x.
