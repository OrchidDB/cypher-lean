---
id: "expr.redundant-pred"
title: "Redundant predicate removal"
---

This rewrite drops conjuncts that are duplicates of, or implied by, other conjuncts or facts the
optimizer knows. Examples are `status = 'paid' AND 'paid' = status`, `amount > 100 AND amount >= 0`,
a filter already guaranteed by the partition being scanned, or a predicate already enforced by an
index or join below. The per-row savings are small. The bigger gain is in **estimation**: an
estimator that multiplies selectivities as if conjuncts were independent counts a duplicate or
implied predicate twice and underestimates the row count, which skews join order and operator
choice. Removing redundancy also keeps expressions canonical, so later pattern-matching rules fire
more reliably.

#### Example
```sql
-- before
SELECT id FROM orders
WHERE amount >= 0 AND amount > 100 AND status = 'paid' AND 'paid' = status;
-- after
SELECT id FROM orders WHERE amount > 100 AND status = 'paid';
```

#### When it is valid
- `p` may be dropped when the remaining conjuncts imply `p` **in filter context**: every row they
  accept also makes `p` TRUE. `amount > 100` implies `amount >= 0`, including the NULL case,
  because a NULL row is already rejected.
- Duplicate detection needs semantic equality of expressions after normalization (commuted
  operands, folded constants), and both copies must be deterministic.
- Using an enforced constraint as the implying fact needs care with NULLs. `CHECK (amount >= 0)`
  accepts NULL amounts, but `WHERE amount >= 0` rejects them. The filter is redundant only if
  `amount` is also NOT NULL.
- The implying predicate must apply to the same rows. A predicate in the ON clause of an outer join
  does not imply anything about the WHERE clause above it, or the reverse.

#### Pitfalls
- Implication is done by pattern matching (same column, comparable constants, same type and
  collation). A general theorem prover is too expensive, so sound but incomplete is the norm.
- Transitive inference (`expr.transitive-pred`) adds derived predicates. Afterwards the original
  join predicate may look redundant (`a = 5 AND b = 5` implies `a = b`). Keep it as a join edge, or
  at least do not count its selectivity twice.
