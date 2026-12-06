---
id: "proj.cached-properties"
title: "Cached property reads"
---

Read each entity property at most once per row (or take it from an index) and reuse it via row-level cache slots.

#### Example

```cypher
MATCH (n:L) WHERE n.p > 1 RETURN n.p
-- Projection(cache[n.p]) <- Filter(cache[n.p] > 1) <- NodeByLabelScan
```
