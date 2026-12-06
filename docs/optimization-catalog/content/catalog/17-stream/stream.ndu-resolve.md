---
id: "stream.ndu-resolve"
title: "Non-deterministic update (NDU) resolution"
---

Detect non-deterministic columns in update pipelines without upsert keys and auto-materialize lookup joins.

#### Example

```text
A CDC update crosses a nondeterministic lookup → resolve or reject the plan where old and new values could fail to retract consistently
```
