# Query optimization catalog

A source-grounded catalog of query optimizations across relational, graph and streaming engines
(Apache Calcite, PostgreSQL 15/16, MySQL, DuckDB, Neo4j, FalkorDB, Sqlg, LadybugDB, Apache AGE, Apache Flink) compared with
cypher-lean's own optimizer surface. Built as one static page with Eleventy.

## Layout (composable)

| Path | What |
|---|---|
| `taxonomy.md` | Canonical optimization ids, grouped by category. The spine of everything. |
| `research/<system>.json` | Per-system facts: support level, source locations (file:symbol @ pinned SHA), conditions, examples. `research/BRIEF.md` is the spec. |
| `_data/aliases.json` | Maps equivalent research IDs to canonical IDs. A `null` value excludes an item from the page, such as a correctness-only guard or cosmetic label ordering. |
| `_data/systems.js` | Matrix columns and pinned revisions (used for GitHub source links). |
| `content/catalog/NN-<category>/<id>.md` | One markdown file per optimization: explanation + canonical example. `_<category>.md` is the category intro. |
| `content/sections/*.md` | Free-standing prose sections (intro, methodology, cypher-lean gap analysis). `placement: top | middle | end`. |
| `index.njk`, `assets/` | The single-page template, CSS and filter script. |

## Build

```sh
npm ci
npm run check      # validate research JSON against the taxonomy, require a reviewed cell and documented example for every optimization
npm run scaffold   # create stubs for any id without a markdown file (never overwrites)
npm run build      # → _site/index.html
npm run serve      # live preview
```

The generated page opens directly at `_site/index.html`. The build uses the checked-in research snapshots and does not require the upstream source clones. The source revisions are pinned in `_data/systems.js`.

## Runnable examples

- `psql -X -f examples/postgres.sql` checks join elimination and recursive rewrites with bag equality. It also checks the plan for unused unique LEFT JOIN removal. The tables and helper function are temporary and the script rolls back.
- `duckdb < examples/duckdb.sql` checks ASOF matching with an unmatched input row.
- `sql-client.sh -f examples/flink.sql` explains a local/global aggregation over a generated source. The expected plan includes `MiniBatchAssigner`, `LocalGroupAggregate`, and `GlobalGroupAggregate`.

The catalog compares the pinned planner and optimizer surfaces. Its **Source coverage and example checks** section describes the limits of a `none` rating and the engine versions used for the runtime checks.
