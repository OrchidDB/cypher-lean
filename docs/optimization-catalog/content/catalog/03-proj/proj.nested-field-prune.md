---
id: "proj.nested-field-prune"
title: "Nested-field projection pruning"
---

Push accessed leaves of ROW/struct columns below joins/filters and into sources.

#### Example

```text
SELECT payload.address.city FROM events → source projection of payload.address.city
```
