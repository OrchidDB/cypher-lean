---
id: "sort.interesting-orders-fsm"
title: "Interesting-orders state machine"
---

Compile interesting orders/groupings and functional dependencies into a DFSM so order properties are tracked in O(1) per access path.

#### Example

```text
A join adds a key equivalence → update which required orderings are satisfied without enumerating every key sequence
```
