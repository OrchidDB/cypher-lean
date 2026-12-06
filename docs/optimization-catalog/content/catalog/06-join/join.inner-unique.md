---
id: "join.inner-unique"
title: "Unique-inner join execution"
---

Use proof that the inner side has at most one match per outer row to stop probing after the first match and skip mark/restore.

#### Example

```text
Join outer orders to unique customers.id → stop looking after the first qualifying customer per order
```
