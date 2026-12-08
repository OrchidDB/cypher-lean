---
id: "stream.temporal-versioned-join"
title: "Versioned temporal join future-insert stability"
---

Converts stream-to-dimension joins into point-in-time versioned temporal joins (`FOR SYSTEM_TIME AS OF l.ts`), proving that lookups at `eventTs` are invariant to future dimension updates (`temporalVersion_stable_under_future`) and eliminate retroactive retraction storms.

#### Example

```sql
SELECT o.id, o.amount * r.rate FROM orders AS o
JOIN currency_rates FOR SYSTEM_TIME AS OF o.order_time AS r ON o.currency = r.currency;
```
