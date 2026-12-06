---
id: "graph.eager"
title: "eagerness analysis (avoid read/write conflicts with minimal materialization)"
---

Insert a materialization barrier only where streaming rows across a read/write conflict can change results.

#### Example

```text
Scan matching Person rows → buffer them → CREATE more Person nodes
```

#### When it is valid

Analyze which parts read and write overlapping labels, properties or entities. The correct placement depends on the update and isolation semantics.
