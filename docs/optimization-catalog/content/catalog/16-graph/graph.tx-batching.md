---
id: "graph.tx-batching"
title: "Transactional batching analysis"
---

For CALL {...} IN TRANSACTIONS, detect disjointness so batches can run concurrently (disjointBy) and remove eagerness proven unnecessary.

#### Example

```cypher
MATCH (n) CALL (n) { DETACH DELETE n } IN TRANSACTIONS
-- no Eager operators
```
