---
id: "expr.date-extract-range"
title: "Date-part predicate to range"
---

EXTRACT/FLOOR/CEIL(date) = const (and conjunctions/IN of year/month/day) rewritten to a contiguous date/timestamp range.

#### Example

```text
-- before
WHERE EXTRACT(YEAR FROM the_date) = 1997 AND EXTRACT(MONTH FROM the_date) IN (4, 5, 6)
-- after
WHERE the_date >= DATE '1997-04-01' AND the_date < DATE '1997-07-01'
```
