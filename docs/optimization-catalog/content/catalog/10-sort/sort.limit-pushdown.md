---
id: "sort.limit-pushdown"
title: "LIMIT/OFFSET pushdown through union/project/outer-join/source"
---

Cap branch work using the consumer's limit when that cap preserves the global answer.

#### Example

```text
Top 10 over ordered UNION ALL → Top 10 per branch with the same ordering → global Top 10
```

#### When it is valid

Include OFFSET and tie requirements in the bound. Duplicate elimination, filters, or order changes can block the rewrite.
