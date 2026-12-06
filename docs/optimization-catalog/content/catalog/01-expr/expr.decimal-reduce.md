---
id: "expr.decimal-reduce"
title: "DECIMAL arithmetic lowering"
---

Expand DECIMAL operations into primitive integer/double arithmetic on unscaled values; split expression programs by implementing engine.

#### Example

```text
DECIMAL(9,2) multiplication → integer operations on scaled representations, then rescale
```
