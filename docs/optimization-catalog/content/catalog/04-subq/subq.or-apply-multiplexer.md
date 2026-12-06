---
id: "subq.or-apply-multiplexer"
title: "Or Apply Multiplexer"
---

OR of pattern predicates (and NOT pattern) evaluated by a short-circuit multiplexer of sub-plans.

#### Example

```cypher
MATCH (a) WHERE a.v = 1 OR (a)-[:R]->() RETURN a
-- Or Apply Multiplexer
--   All Node Scan | (a)
--   Filter / Argument
--   Conditional Traverse / Argument
```
