---
id: "expr.transitive-pred"
title: "Transitive predicates and equivalence classes"
---

The optimizer groups columns and constants that equality predicates connect into **equivalence
classes**. From `a = b AND b = 5` it knows `{a, b, 5}` are equal, so it can add `a = 5` and filter
each table on its own key before the join. The same classes let it pick any equivalent column for a
join key, sort order, grouping key or partitioning key. Ordering facts propagate too
(`a = b AND b > 10 ⇒ a > 10`). Many systems also derive `a = c` from `a = b AND b = c`, which gives
the join enumerator extra edges and avoids cross products.

#### Example
```sql
-- before
SELECT o.id, c.name
FROM orders o JOIN customers c ON o.customer_id = c.id
WHERE c.id = 42;
-- after: the constant is pushed to both scans (index lookup on orders.customer_id)
SELECT o.id, c.name
FROM orders o JOIN customers c ON o.customer_id = c.id
WHERE c.id = 42 AND o.customer_id = 42;
```

#### When it is valid
- The equality operator must be a real equivalence relation that agrees with the other operators
  being propagated. Mixing collations (case-insensitive `=` with a binary comparison) or mixing
  types (int vs float rounding, `1 = 1.0`, string/number coercion) can break transitivity.
  Equivalence classes are kept per comparison type and collation.
- The equalities must hold on the same rows. Conjuncts of a WHERE clause or of an inner join's ON
  clause qualify. An equality in the ON clause of `A LEFT JOIN B` constrains only matched rows. You
  may derive a filter for `B`'s input from a constant on `A`'s join column, but not the other way
  round, and nothing becomes a WHERE-level fact.
- `IS NOT DISTINCT FROM` treats NULLs as equal. It forms a separate kind of class and does not
  imply NOT NULL.

#### Pitfalls
- Derived predicates are not independent evidence. Multiplying their selectivities
  underestimates cardinality, so estimators must recognise derived conjuncts.
- Once both sides are filtered by the constant, `o.customer_id = c.id` is implied, and the join is
  effectively a cross product of two filtered inputs. Keeping the predicate is harmless, but its
  selectivity must not be applied a second time.

#### For a graph→SQL compiler
A path `(a)-[r1]->(b)-[r2]->(c)` compiles to a chain of `r1.dst = b.id = r2.src` equalities.
Equivalence classes let the compiler join `r1` straight to `r2` on `r1.dst = r2.src`. If `b`'s
properties are not needed, that is also what makes the node-table join removable.
