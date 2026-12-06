---
id: "phys.deadlock-breakup"
title: "Pipeline deadlock breakup"
---

Detect and break data-flow deadlocks caused by blocking build sides in batch DAGs with reuse.

#### Example

```text
Pipelined inputs with conflicting consumption order → insert a blocking exchange on the selected branch
```
