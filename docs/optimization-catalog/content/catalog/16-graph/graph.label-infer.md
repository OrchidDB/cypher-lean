---
id: "graph.label-infer"
title: "label / type inference from schema to tighten scans"
---

Infer node or relationship labels from proven pattern facts and remove impossible branches.

#### Example

```text
Relationship mapping KNOWS has Person endpoints → infer Person on an unlabeled KNOWS endpoint
```

#### When it is valid

Use trusted schema or logically implied labels. A sampled correlation cannot justify pruning.
