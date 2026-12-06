# Writing guide for catalog entries

Each optimization is one markdown file `content/catalog/NN-<category>/<id>.md`. The site
composes these with per-system research data (support matrix, source links, each system's own
example), so an entry's prose must be **system-neutral**: explain the optimization itself.
Do not claim which systems implement it (the research data does that), except in passing for
historical credit (e.g. "introduced by System R", "Neumann & Kemper, BTW 2015").

## Keep the frontmatter

```yaml
---
id: "join.elim-outer-unique"
title: "LEFT JOIN elimination on a unique inner side"   # may be improved; keep it short (≤ 7 words ideally)
---
```

Do not change `id`. Replace the `TODO:` line with the body.

## Body (in this order)

1. **Definition** — 1–3 short paragraphs: what the rewrite does and why it pays off
   (what work disappears: rows, joins, sorts, state, passes over data).
2. `#### Example` — a before/after pair in one fenced block, `sql` / `cypher` / `sql` (for Flink SQL),
   with `-- before` and `-- after` comments. Realistic tiny schema (orders, customers, Person/KNOWS…).
   ≤ 14 lines. Where a plan shape is clearer than SQL, show an indented plan tree in a `text` block
   after the SQL. Graph optimizations use Cypher plus a plan sketch. Streaming ones use Flink SQL
   and say what state/changelog changes.
3. `#### When it is valid` — the preconditions that make it correct (keys, NOT NULL, FK, determinism,
   null semantics, bag vs set semantics, order, changelog kind). Be precise; this is the part
   people get wrong. Bullets are fine.
4. `#### Pitfalls` (optional) — classic bugs (the COUNT bug, NOT IN with NULLs, non-deterministic
   functions, outer-join reordering limits…), interactions with other rewrites.
5. `#### For a graph→SQL compiler` (optional, only when there is something specific to say) —
   how the optimization shows up when compiling Cypher/graph patterns to SQL (e.g. node-table joins
   that FK elimination removes, recursive CTEs for variable-length paths, OPTIONAL MATCH → LEFT JOIN
   LATERAL). Keep it to 1–3 sentences. Generic; no customer schemas.

Length: 120–350 words of prose plus the example. Accuracy over breadth — if unsure of a detail, leave it out.

Category intro files (`_<category>.md`, id `_<category>`): 1–2 paragraphs framing the category and
how its members relate; no example needed.
