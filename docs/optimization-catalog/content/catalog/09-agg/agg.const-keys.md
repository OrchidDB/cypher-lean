---
id: "agg.const-keys"
title: "remove constant grouping keys"
---

Remove group keys that a predicate proves constant, reducing key width.

#### Example

```text
WHERE country='US' GROUP BY country, city → group by city and project 'US'
```

#### When it is valid

Keep an empty-input guard if removing the last grouping key would turn zero rows into a global aggregate row.
