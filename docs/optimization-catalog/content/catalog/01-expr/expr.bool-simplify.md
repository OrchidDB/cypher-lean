---
id: "expr.bool-simplify"
title: "Boolean simplification and normalization"
---

Boolean simplification applies algebraic identities to predicates. It removes neutral elements
(`x AND TRUE → x`, `x OR FALSE → x`), collapses dominating ones (`x AND FALSE → FALSE`,
`x OR TRUE → TRUE`), cancels double negation and pushes `NOT` inward with De Morgan's laws. It also
pushes `NOT` into comparisons (`NOT (a <> b) → a = b`), flattens nested AND/OR, and applies
absorption (`x OR (x AND y) → x`). Normalizing to conjunctive form matters most: each top-level
conjunct can then be pushed, reordered, used as a join key or turned into a search argument on its
own.

#### Example
```sql
-- before
SELECT id FROM orders
WHERE NOT (status <> 'paid' OR amount <= 100) AND (1 = 1);
-- after
SELECT id FROM orders
WHERE status = 'paid' AND amount > 100;
```

#### When it is valid
- SQL uses Kleene three-valued logic. These identities hold for TRUE/FALSE/UNKNOWN: the neutral and
  dominating element rules, double negation, De Morgan, commutativity, associativity,
  distributivity, absorption, and negating a comparison (`NOT (a < b) ≡ a >= b`, with UNKNOWN
  preserved).
- The **excluded middle does not hold**: `x OR NOT x` is UNKNOWN when `x` is NULL, and
  `x AND NOT x` is not FALSE either. Folding these to TRUE or FALSE is valid only in *filter
  context*, where UNKNOWN and FALSE both reject the row, and only for the FALSE case. `WHERE x OR
  NOT x` keeps exactly the rows where `x IS NOT NULL`.
- Idempotence (`x AND x → x`) needs `x` to be deterministic. `random() < 0.5 AND random() < 0.5` is
  not `random() < 0.5`.

#### Pitfalls
- Rules that treat NULL as FALSE must not fire under `NOT`, in a projection, in a CHECK constraint
  (UNKNOWN passes a CHECK), or in a join's ON clause when that changes which rows are
  null-extended.
- Converting to CNF or DNF can blow up exponentially. Optimizers cap the expansion or only factor
  out common conjuncts (see `pred.or-expansion`).
- Dropping or reordering a conjunct can change whether an expression that can fail is ever
  evaluated (`d <> 0 AND n/d > 1`). See `pred.reorder`.
