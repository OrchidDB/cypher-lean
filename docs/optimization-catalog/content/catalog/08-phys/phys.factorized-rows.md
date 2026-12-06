---
id: "phys.factorized-rows"
title: "Factorized join output"
---

A join can group independent sets of matches under a shared binding. For a person with three friends and four interests, the plan can hold a list of three friends and a list of four interests under the person ID. A later operator can consume the lists without repeating the person or constructing all twelve friend–interest pairs.

Flattening expands a group into individual bindings. The planner can delay that work until an operator needs both groups in one tuple or the query returns the full set of combinations.

#### Example

```cypher
MATCH (p:Person)-[:KNOWS]->(f), (p)-[:LIKES]->(i)
RETURN p.id, f.id, i.id
// Flat intermediate: one row per person–friend–interest combination.
// Factorized intermediate: person ID → friend IDs × interest IDs.
// Expand both groups when emitting result rows.
```

#### When it is valid

The groups must be independent given their shared keys. The representation must preserve duplicates and their multiplicities. A filter that compares a friend to an interest must evaluate the relevant pairs or use an equivalent operator over the grouped data.
