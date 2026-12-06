---
id: "expr.contradiction"
title: "Contradiction detection to empty relation"
---

If a filter can be proved unsatisfiable, the optimizer replaces the filter and its whole input
subtree with an empty relation. The proof can be a literal `FALSE`, conflicting equalities
(`x = 1 AND x = 2`), disjoint ranges (`x > 5 AND x < 3`), or a conflict between a query predicate
and a CHECK constraint or partition bound. The scan disappears, and the emptiness can then
propagate upward through joins, unions and limits (`join.empty-prune`). Contradictions often come
from composing views or from transitive inference rather than from what the user wrote, and in a
partitioned table the same machinery removes partitions whose bounds conflict with the predicate.

#### Example
```sql
-- CREATE VIEW paid_orders AS SELECT * FROM orders WHERE status = 'paid';
-- before
SELECT count(*) FROM paid_orders WHERE status = 'cancelled';
-- after: status = 'paid' AND status = 'cancelled' is unsatisfiable
SELECT count(*) FROM (SELECT * FROM orders WHERE FALSE) t;   -- returns 0, no scan
```

#### When it is valid
- **Filter context.** `x = 1 AND x = 2` evaluates to FALSE, or to UNKNOWN when `x` is NULL. Both
  reject the row, so the filter's output is empty. The same expression in a projection or a CHECK
  constraint is not equivalent to FALSE.
- Equality must be the comparison's own equality. Under a case- or accent-insensitive collation,
  `name = 'a' AND name = 'A'` is satisfiable. With mixed types, compare after coercion
  (`int_col = 1 AND int_col = 1.0` is satisfiable).
- Range reasoning must respect the domain. On an integer column, `x > 1 AND x < 2` is empty. On a
  numeric column it is not.
- CHECK constraints must be enforced. A CHECK passes when it evaluates to UNKNOWN, so it says
  nothing about NULL values.

#### Pitfalls
- **Empty is not "no output row" above a scalar aggregate.** `SELECT count(*) ... WHERE FALSE`
  returns one row containing 0. Emptiness propagates up to the aggregate but not through it unless
  the aggregate has GROUP BY keys.
- On the null-supplying side of a LEFT JOIN, an empty input still produces null-extended rows.
  A contradiction in the ON clause empties only the inner side.
- Do not replace a subtree that has side effects (a data-modifying CTE) with an empty relation.

#### For a graph→SQL compiler
When labels map to disjoint tables, a pattern that requires a node to carry two such labels
(`(n:Person:Company)`) or a relationship type with an incompatible endpoint label is unsatisfiable.
The compiler can drop that UNION branch before it generates any SQL.
