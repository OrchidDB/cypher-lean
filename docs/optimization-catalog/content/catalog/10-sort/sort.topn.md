---
id: "sort.topn"
title: "ORDER BY + LIMIT → Top-N operator / heap sort"
---

Keep only the best N rows while reading input, avoiding a full sort.

#### Example

```text
ORDER BY score DESC LIMIT 10 → bounded heap of the best ten rows
```

#### When it is valid

Match sort comparison, NULL placement and tie behavior. Include OFFSET in the capacity if present.
