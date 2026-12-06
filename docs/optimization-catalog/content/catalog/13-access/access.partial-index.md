---
id: "access.partial-index"
title: "Partial index matching"
---

Use indexes with WHERE predicates when query restrictions imply the predicate (theorem prover), dropping redundant quals.

#### Example

```sql
CREATE INDEX ON orders (id) WHERE status = 'open';
SELECT * FROM orders WHERE status = 'open' AND id = 5;  -- uses partial index, no status filter
```
