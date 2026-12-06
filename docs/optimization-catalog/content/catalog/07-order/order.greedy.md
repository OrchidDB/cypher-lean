---
id: "order.greedy"
title: "greedy / heuristic join ordering (incl. GOO, LOPT, MultiJoin)"
---

Build a join plan incrementally by selecting a locally favorable next step.

#### Example

```text
Start at filtered customers; choose orders next from currently legal extensions
```

#### When it is valid

A local winner can have costly later consequences. Check legality before applying the heuristic.
