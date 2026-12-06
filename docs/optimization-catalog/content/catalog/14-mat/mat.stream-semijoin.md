---
id: "mat.stream-semijoin"
title: "Streaming EXISTS / NOT EXISTS"
---

Compile correlated EXISTS / NOT EXISTS to stream joins against a keyed count aggregate.

#### Example

```text
Correlated EXISTS on child.customer_id → maintain one count group per customer and join to matching keys
```
