---
id: "sort.subquery-drop"
title: "drop ORDER BY in subqueries/derived tables where it has no effect"
---

Discard a subquery sort when its consumer has no observable reliance on order.

#### Example

```text
SELECT COUNT(*) FROM (SELECT id FROM orders ORDER BY ts) q → count directly
```

#### When it is valid

LIMIT, OFFSET, window functions and order-sensitive aggregates may depend on the order. Follow the dialect's ordering contract.
