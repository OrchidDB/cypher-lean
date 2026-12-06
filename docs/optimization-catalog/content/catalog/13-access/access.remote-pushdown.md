---
id: "access.remote-pushdown"
title: "Remote catalog SQL pushdown"
---

Push whole statements/subtrees as SQL into attached remote catalogs before binding.

#### Example

```text
Filter(local remote-table scan, id=7) → dispatch eligible WHERE id=7 to the remote source
```
