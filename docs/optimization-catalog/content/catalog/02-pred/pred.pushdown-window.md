---
id: "pred.pushdown-window"
title: "filter on PARTITION BY keys pushed below window functions"
---

Remove entire partitions before computing window functions.

#### Example

```text
ROW_NUMBER() OVER (PARTITION BY region ORDER BY ts) with outer region='east' → filter region before the window
```

#### When it is valid

The filter must preserve all rows of each surviving partition for every affected window.
