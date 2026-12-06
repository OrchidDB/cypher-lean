---
id: "graph.optional-elim"
title: "OPTIONAL MATCH elimination / conversion"
---

Remove or narrow an optional graph pattern when its bindings and multiplicity cannot affect the result.

#### Example

```text
OPTIONAL MATCH (a)-[:KNOWS]->(b) followed by RETURN DISTINCT a → omit optional expansion if no other predicate reads it
```

#### When it is valid

Without a duplicate-insensitive consumer, a one-to-many optional expansion can multiply rows even if its bindings are unused.
