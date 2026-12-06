---
id: "subq.checked-output"
title: "Output-contract checked rewriting"
---

Each rewrite's result is re-validated by a proved checker and the pre-rewrite plan is kept on failure.

#### Example

```text
Candidate SQL IR rewrite → validate output columns and required order → accept candidate or retain input
```
