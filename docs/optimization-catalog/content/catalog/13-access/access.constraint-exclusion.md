---
id: "access.constraint-exclusion"
title: "Constraint exclusion"
---

Prove via CHECK/NOT NULL constraints and a predicate theorem prover that a table/child cannot satisfy the WHERE clause, and skip it.

#### Example

```sql
CREATE TABLE t_2020 (CHECK (y = 2020)) INHERITS (t);
SELECT * FROM t WHERE y = 2021;  -- t_2020 not scanned
```
