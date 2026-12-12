---
id: "col.or-dfa-acceptor-fusion"
title: "Disjunctive multi-pattern DFA acceptor fusion"
---

When a query combines multiple pattern filters—such as regular expressions, wildcards, prefixes, or fuzzy (Levenshtein) predicates—with `OR` on the same indexed column, evaluating each predicate independently traverses the term dictionary (or finite-state transducer) once per branch and unions the resulting term lists. This repeats tree/FST traversals and duplicates work whenever patterns share common prefixes.

DFA acceptor fusion compiles all disjunctive pattern predicates on the same column into a single combined deterministic finite automaton (the union DFA) and intersects it with the term dictionary in one synchronized pass. Each dictionary prefix is visited at most once, and subtrees that cannot reach an accepting state in any branch are pruned immediately.

#### Example

```sql
SELECT doc_id
FROM logs
WHERE host LIKE 'web-us-%'
   OR host LIKE 'web-eu-%'
   OR regexp_like(host, '^api-[0-9]+$');
```

```text
-- before: 3 separate term-dictionary traversals + union
Union(
  FSTIntersect(host.dict, DFA("web-us-.*")),
  FSTIntersect(host.dict, DFA("web-eu-.*")),
  FSTIntersect(host.dict, DFA("api-[0-9]+"))
)

-- after: single fused DFA traversal over the term dictionary
FSTIntersect(host.dict, UnionDFA("web-us-.*" | "web-eu-.*" | "api-[0-9]+"))
```

#### When it is valid

- All fused predicates target the same column and the same term dictionary with identical tokenization and case-folding semantics.
- Every fused predicate is representable as a finite automaton (prefixes, wildcards, regular expressions without backreferences or lookarounds, or bounded edit-distance automata).
- The combined DFA stays within a state-count limit to avoid exponential state explosion on pathological regular expressions; if the budget is exceeded, the optimizer falls back to splitting the disjunction into smaller groups.
