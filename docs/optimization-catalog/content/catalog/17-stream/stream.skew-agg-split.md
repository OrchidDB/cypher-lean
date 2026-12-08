---
id: "stream.skew-agg-split"
title: "Data-skew hot/cold streaming aggregation splitting"
---

Split single- or multi-column `GROUP BY` on heavy-hitter keys into a hot-key aggregation branch (`k IN H`, ready for local-global / mini-batch / salting) `UNION ALL` a 3VL-safe cold-key branch (`k IS NULL OR NOT (k IN H)`), isolating cold-tail subtasks from hot-key stragglers and state blowup while preserving `NULL`-group semantics.

#### Example

```sql
-- Before (events.event_type has 75% 'page_view', 15% 'click', 1% NULL)
SELECT e.event_type, COUNT(*) AS cnt FROM events e GROUP BY e.event_type;

-- After (hot keys isolated; cold tail + NULLs balanced across subtasks)
SELECT e.event_type, COUNT(*) AS cnt FROM events e
WHERE (e.event_type = 'page_view' OR e.event_type = 'click')
GROUP BY e.event_type
UNION ALL
SELECT e.event_type, COUNT(*) AS cnt FROM events e
WHERE (e.event_type IS NULL OR NOT (e.event_type = 'page_view' OR e.event_type = 'click'))
GROUP BY e.event_type;
```
