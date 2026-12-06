---
id: "graph.split-trail"
title: "Split heterogeneous trail"
---

Lower a two-type unbounded trail whose first hop is functional (cross-label) as one join followed by a single-label recursion.

#### Example

```cypher
MATCH (e:Employee)-[:IN_DEPT|PARENT*1..]->(d:Dept) RETURN d.name
-- lowered: employee JOIN dept (IN_DEPT, functional) then WITH RECURSIVE over dept.parent_id only
```
