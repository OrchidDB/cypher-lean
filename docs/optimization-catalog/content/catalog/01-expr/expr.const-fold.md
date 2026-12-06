---
id: "expr.const-fold"
title: "Constant folding"
---

Constant folding evaluates, at optimization time, any subexpression whose inputs are all literals
and whose function is deterministic, then replaces it with the resulting literal. The executor no
longer recomputes `10 * 100` or `upper('paid')` for every row. More importantly, the folded literal
becomes visible to later rules: a comparison against a literal can drive index selection,
partition pruning, range merging and selectivity estimation, which a comparison against an opaque
expression cannot.

Folding works bottom-up and composes with boolean simplification (`1 = 1` becomes `TRUE`, and the
conjunct disappears) and with contradiction detection (`1 = 0` makes the whole filter `FALSE`).

#### Example
```sql
-- before
SELECT id FROM orders
WHERE amount > 10 * 100 AND status = upper('paid') AND 1 = 1;
-- after
SELECT id FROM orders
WHERE amount > 1000 AND status = 'PAID';
```

#### When it is valid
- The function is **immutable**: same inputs, same output, forever. It must not depend on session
  state such as time zone, locale/collation, `search_path` or date style, unless that state is
  fixed and recorded with the plan. Functions that are stable within a statement (`now()`) belong to
  `expr.param-fold`. Volatile functions (`random()`, `nextval()`) are never folded.
- Folding must use the same semantics as the runtime: result type, overflow behavior,
  floating-point rounding, decimal scale and string collation.
- `NULL` inputs to a strict function fold to a typed `NULL`.

#### Pitfalls
- **Errors at plan time.** Folding `1/0` or `CAST('x' AS INT)` raises an error. If the expression
  sits in a branch that never runs (`CASE WHEN false THEN 1/0 END`, or a filter over an empty
  table), raising it eagerly fails a query that would have succeeded. Either leave expressions that
  can fail unfolded, or fold them into a deferred "raise at runtime" node.
- Plans cached across sessions must not bake in values that depend on session settings.
- Folding can widen or narrow a literal's type in a way that changes how an enclosing comparison
  coerces. Keep the original type.
