---
id: "graph.cypher-to-sql"
title: "graph pattern → relational join lowering choices"
---

Compile graph operators to relational SQL so a database can execute them over mapped tables.

#### Example

```cypher
MATCH (a)-[:KNOWS]->(b) RETURN a.id,b.id → select the endpoints from the mapped edge relation, with node joins as required
```

#### When it is valid

Mappings must preserve identity, types, bag semantics and property lookup. Variable-length trails need relationship uniqueness where Cypher requires it.
