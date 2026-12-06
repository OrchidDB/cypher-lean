---
id: "stream.append-only-promotion"
title: "Append-only promotion from CDC"
---

Recognize when an updating CDC source contributes insert-only rows to a query, allowing the compiler to consider plans that would be expensive with retractions.

#### Example

```sql
SELECT max(final_price) FROM orders WHERE status = 'closed';
-- With no hard deletes and stable rows after closed, the materializer can use append-only eligibility.
```
