# Research brief (shared by every per-system research agent)

Goal: a source-grounded inventory of one system's query optimizations, mapped onto the
canonical taxonomy in `../taxonomy.md`. The results feed a cross-system comparison
catalog (Calcite, PostgreSQL 15/16, MySQL, DuckDB, Neo4j, FalkorDB, Sqlg, LadybugDB, Apache AGE, Flink, and our own
compiler cypher-lean).

## Updating the inventory

1. **Read the source.** Cite real files and symbols from the checkout you are given
   (paths relative to that checkout's root, e.g. `src/backend/optimizer/plan/analyzejoins.c:remove_useless_joins`).
   Grep / list rule registries (rule classes, pass lists, optimizer enums) to make
   sure you are exhaustive, then open the files to confirm behaviour. Do not cite
   from memory alone; if you mention something you could not find in the checkout,
   say so in `notes` and set `"verified": false`.
2. **Cover every active id.** Emit one entry for every id in `taxonomy.md` and every research addition shown in the matrix,
   with `support` = `full` | `partial` | `none` | `n/a` (n/a = concept does not apply,
   e.g. streaming rules in a batch-only engine). `none` entries need only a one-line summary.
3. **Add what is missing.** If the system has optimizations that do not fit any id,
   add entries with a new id `<category>.<kebab-name>` and also list them in `new_ids`.
   Be generous here — distinctive optimizations are the most valuable part.
4. **Give examples.** For every `full`/`partial` entry that is interesting, include a
   short `example`: a before/after query or plan fragment in the system's own language
   (SQL, Cypher, Gremlin, Flink SQL), ≤ 12 lines. Ideally taken or adapted from the system's own tests/comments.
5. When adding an ID, add its Markdown entry and review the same mechanism for the other systems. Run `npm run check` and `npm run build` before publishing the updated page.

## Output: `research/<system>.json`

```json
{
  "system": "postgres",
  "display": "PostgreSQL",
  "kind": ["relational"],             // relational | graph | streaming (one or more)
  "checkout": "~/orchiddb/db-sources/postgres-16",
  "revision": "REL_16_STABLE @ af15ae2b8b",
  "architecture": "Markdown, 2-5 paragraphs: optimizer framework (rule-based / Cascades / Volcano / phases / fixpoint), where rewrites live, how cost & statistics work, what is distinctive.",
  "entries": [
    {
      "id": "join.elim-outer-unique",
      "support": "full",               // or, for multi-version systems, {"15": "full", "16": "full"}
      "name": "Left join removal",     // the system's own name for it
      "where": ["src/backend/optimizer/plan/analyzejoins.c:remove_useless_joins"],
      "summary": "One or two sentences: what it does in this system.",
      "conditions": "When it fires / preconditions / limits.",
      "default": "always | cost-based | config: <flag> | off by default",
      "example": "-- before\nSELECT a.* FROM a LEFT JOIN b ON a.id = b.id;\n-- after\nSELECT a.* FROM a;",
      "notes": "",
      "verified": true
    }
  ],
  "new_ids": [
    {"id": "graph.some-new-thing", "category": "graph", "name": "…", "description": "…"}
  ]
}
```

The JSON must parse (`python3 -c 'import json,sys; json.load(open(sys.argv[1]))' file`). Validate before finishing.

Finish with a short report (≤ 15 lines): counts by support level, the 5–10 most
distinctive optimizations, and anything you could not verify.
