---
id: "agg.reuse"
title: "reuse/merge duplicate aggregate calls, remove unused aggregates"
---

Share identical aggregate states across consumers in one query.

#### Example

```text
SELECT SUM(amount), SUM(amount)+1 → compute one SUM(amount) state
```

#### When it is valid

Arguments, filters, DISTINCT and ordering must agree. Volatile argument evaluation may be observable.
