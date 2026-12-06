---
id: "rec.key-state-join"
title: "Direct hash-probe of USING KEY recursion state"
---

Join from the recursive step to the keyed recursion state by probing its hash table instead of building a new hash join each iteration.

#### Example

```text
Recurring rows probe previously reached keys → use the keyed recursive state's existing hash table
```
