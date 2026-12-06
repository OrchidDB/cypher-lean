---
id: "win.frame-optimize"
title: "Window frame simplification"
---

Rewrite a window frame to a cheaper equivalent (RANGE -> ROWS) when all functions over it are frame-insensitive.

#### Example

```text
ROW_NUMBER with an unnecessary peer-sensitive frame → choose an equivalent cheaper frame for the ranking function
```
