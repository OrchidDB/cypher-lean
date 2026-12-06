---
id: "agg.domain-restriction"
title: "Duplicate-eliminated domain restriction (costed)"
---

Restrict aggregate/existence inputs to the key domain actually demanded by consumers using costed SEMI joins against a distinct-key domain.

#### Example

```text
Only customer IDs in a filtered consumer are needed → semijoin those IDs into the aggregate input
```
