---
id: "win.join-pushdown"
title: "Join push-down below window"
---

Push a join referencing only window input columns below the window when partition keys determine the join key (Lindner et al., VLDB 2026 equivalences 9-12).

#### Example

```text
Join restricts entire window partitions without duplicating rows → perform the join before computing the window
```
