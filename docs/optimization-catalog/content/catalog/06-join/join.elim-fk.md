---
id: "join.elim-fk"
title: "inner join elimination via foreign key + unused columns"
---

Remove an inner join that contributes exactly one match per surviving row and supplies no needed columns.

#### Example

```text
SELECT o.id FROM orders o JOIN customers c ON c.id=o.customer_id → SELECT id FROM orders
```

#### When it is valid

Requires a trusted FK, unique referenced key and non-null foreign key, or a retained null-rejection filter. Extra predicates or references can block elimination.
