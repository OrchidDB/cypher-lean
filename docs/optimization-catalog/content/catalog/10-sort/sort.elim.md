---
id: "sort.elim"
title: "remove sorts satisfied by input order (interesting orders, index order)"
---

Reuse a guaranteed input order to avoid an explicit sort.

#### Example

```text
ORDER BY customer_id → ordered index scan on customer_id
```

#### When it is valid

Direction, null placement, collation and the whole required prefix must match through intervening operators.
