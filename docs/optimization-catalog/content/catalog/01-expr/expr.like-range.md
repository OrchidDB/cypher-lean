---
id: "expr.like-range"
title: "LIKE prefix and string predicate to range"
---

A `LIKE` pattern that starts with a literal prefix can only match strings in a contiguous key
range. `name LIKE 'Smi%th'` matches only strings that start with `Smi`, and those lie in
`['Smi', 'Smj')`. Adding that range as an extra, implied predicate gives an index seek, a
partition/zone-map prune or a storage-level skip. The original `LIKE` stays as a residual unless the
pattern is a pure prefix (`'Smi%'`) and the range is exactly equivalent. Related simplifications:
`LIKE '%'` becomes `IS NOT NULL`, a regex anchored with `^` gets the same prefix range, and simple
regexes or `LIKE '%abc%'` can be lowered to fast substring search instead of a general matcher.

#### Example
```sql
-- before (binary / "C" collation on customers.name)
SELECT id FROM customers WHERE name LIKE 'Smi%th';
-- after: implied range for an index seek, LIKE kept as residual
SELECT id FROM customers
WHERE name >= 'Smi' AND name < 'Smj' AND name LIKE 'Smi%th';
```

#### When it is valid
- The range comparison's collation must order every string with that prefix inside the range.
  This holds for byte or code-point (binary) collations. Linguistic collations that ignore case,
  accents or punctuation, or that use contractions, can place matches outside `[p, succ(p))`. In
  that case use only an index built with a binary or "pattern" operator class.
- The prefix ends at the first unescaped `%` or `_`. The escape character must be honored.
- Building the upper bound means incrementing the last character. If it is already the maximum
  code point, or a multibyte sequence that cannot be incremented, drop that character and
  increment the previous one, or use only the lower bound.
- `ILIKE` and case-insensitive LIKE need a case-folded index or no range at all.

#### Pitfalls
- **LIKE without wildcards is not plain `=`.** Under PAD SPACE semantics (fixed-length `CHAR`, or
  some collations), `=` ignores trailing blanks and LIKE does not. `'ab ' = 'ab'` can be TRUE
  while `'ab ' LIKE 'ab'` is FALSE.
- For a pattern that is not a constant (a parameter or column), the rewrite has to happen at bind
  or run time.
- Estimating the range's selectivity from histograms beats a fixed "LIKE = 5%" guess. Keep the
  range and the residual from being counted twice.
