---
id: "agg.distinct-to-groupby"
title: "DISTINCT ↔ GROUP BY conversion"
---

Express deduplication as grouping so aggregate and uniqueness rules can optimize it.

#### Example

```text
SELECT DISTINCT country,city FROM addresses → SELECT country,city FROM addresses GROUP BY country,city
```

#### When it is valid

Preserve NULL grouping and any observable order or DISTINCT ON row selection.
