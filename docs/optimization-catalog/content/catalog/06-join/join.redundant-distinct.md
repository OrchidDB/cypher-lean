---
id: "join.redundant-distinct"
title: "DISTINCT/uniqueness reasoning to drop or add duplicate elimination around joins"
---

Remove deduplication when keys or operators establish uniqueness of the output.

#### Example

```text
SELECT DISTINCT o.id FROM orders o JOIN customers c ON c.id=o.customer_id → omit DISTINCT
```

#### When it is valid

The projected columns must identify rows after the join. One-to-many joins can destroy uniqueness of an input key.
