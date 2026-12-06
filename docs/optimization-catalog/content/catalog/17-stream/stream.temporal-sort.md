---
id: "stream.temporal-sort"
title: "Time-ordered sort"
---

ORDER BY ascending time attribute becomes a watermark-driven temporal sort.

#### Example

```sql
SELECT * FROM T ORDER BY rowtime, a
```
