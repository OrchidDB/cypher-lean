---
id: "rec.invariant-build-side"
title: "Loop-invariant build side & runtime reuse in recursion"
---

Keep hash-join builds on non-recursive inputs across iterations and reuse pipeline executors per iteration.

#### Example

```text
Recursive step joins a fixed edge relation → build its hash table once and reuse probes each round
```
