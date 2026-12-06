---
id: "cost.proof"
title: "machine-checked correctness of rewrites (proof assistant / formal verification)"
---

Use a machine-checked theorem to justify a rewrite under explicitly modeled assumptions.

#### Example

```text
Given ValidDb and rewrite(q)=q', prove eval(q') = eval(q) at the relevant IR boundary
```

#### When it is valid

State the exact equivalence and assumptions. A proof at one IR boundary does not automatically cover parsing, rendering, or downstream execution.
