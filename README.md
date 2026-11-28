# cypher-lean

A Lean 4 compiler and proof suite for translating read-only openCypher 9 queries over mapped relational tables into SQL IR. It compiles to a static library (`libCypherLean`) linked into the `cypher-lean` Rust CLI and used by [OrchidDB](https://github.com/OrchidDB).

Lean 4.19.0, zero external Lean dependencies, no `sorry`, no custom `axiom`.

## What it does

Given a relational schema mapping (`examples/mapping.json`) that maps node labels and relationship types to tables and composite keys, and a Cypher query (`examples/optional.cypher`):

```cypher
MATCH (p:Person)
OPTIONAL MATCH (p)-[:KNOWS]->(e:Employee)
RETURN p.name AS person, e.name AS employee
```

```bash
./target/debug/cypher-lean examples/mapping.json < examples/optional.cypher
```

Lean validates the plan against the mapping, lowers it to a positional SQL IR (here: `people LEFT JOIN (links, employees)` on the composite `(tenant, id)` keys, projecting `display_name` from FROM positions `0` and `2`), runs the certified filter simplifier, and rejects queries that cannot be safely lowered (ambiguous column types, unsafe numeric coercions, division by zero, invalid PostgreSQL output identifiers, missing mappings).

## What is proved

### 1. Graph IR → SQL IR lowering (`CypherLean/Proof/Output.lean`, `CypherLean/Proof/Plan.lean`)

Every accepted Graph IR plan lowers to a SQL query whose evaluation over any database `db` satisfying the mapping's key discipline (`ValidDb m db`) matches the Graph IR evaluator over the mapped property graph (`graphOf m db`) — row for row, with identical multiplicities and order — and satisfies a static `ResultContract`:

```lean
theorem compile_verified {req : Request} {q : Query} (h : compile req = .ok q) :
    ResultContract req.mapping q ∧ req.plan.root.resultNames = some q.outputNames ∧
      ∀ {α} [Scalar α] [DecidableEq α] (db : Tables α), ValidDb req.mapping db →
        run (graphOf req.mapping db) req.plan = some ((evalQuery db q).map outS)
```

The lowering proofs (`lower_sim` in `CypherLean/Proof/Main.lean`) cover:
- node scans, `WHERE` filters (three-valued logic), scope projections
- single-hop, multi-hop, and bounded variable-length trail expansions
- `OPTIONAL MATCH` (`LEFT JOIN` with null padding)
- `EXISTS` subqueries, list and array quantifiers (`ALL`/`ANY`/`NONE`/`SINGLE`)
- `UNWIND` (`LATERAL`/`UNNEST`), `GROUP BY` and aggregates, computed/ranked subplans, scalar `APPLY`
- `DISTINCT`, stable ordinal `ORDER BY`, `SKIP`/`LIMIT`, `UNION` and `UNION ALL`
- static PostgreSQL output contracts (valid identifier names, 63-byte UTF-8 limit, column type inference, `UNION` type compatibility)
- rewrite and completeness witnesses (`ColumnScan`, `HopWitness`, `OptionalWitness`, `FilterSwap`)

Unbounded variable-length trails (`*`, `*min..`) and `WITH RECURSIVE` semi-naive fixpoint semantics are modeled in `CypherLean/Proof/Recursive.lean` (`evalRecQuery_fixpoint`, `walksFrom_nil_of_gt_edges`, `expandUnbounded_complete`).

### 2. Certified SQL optimization (`CypherLean/Optimize/Rewrite.lean`)

`RewritesTo` is an inductive equivalence relation on `Sql.Select`. The optimizer returns a query paired with its soundness derivation (`optimize : (q : Select) → { q' : Select // RewritesTo q q' }`), preserving both evaluation and `ResultContract`:

```lean
theorem optimization_correct {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (q : Query) :
    evalQuery db (optimizeSql q) = evalQuery db q
```

### 3. OpenCypher 9 specification, elaboration, and composition (`CypherLean/Cypher/`, `CypherLean/Elaborate/`, `CypherLean/Proof/EndToEnd.lean`)

`CypherLean/Cypher/` defines an executable, structurally recursive semantics for read-only openCypher 9 (AST, 64-bit overflow-checked integers, exact IEEE-754 float bits, three-valued logic, `ORDER BY` total order, `DISTINCT`/grouping equivalence, temporal types, scalar/aggregate functions, and static checker).

`CypherLean/Elaborate/` elaborates `Cypher.Query → GraphIR.Plan` and proves `elabExpr_correct`, `elaboration_correct_match_where_return`, `elaboration_correct_return`, and `elaboration_correct_unionAll`. `CypherLean/Proof/EndToEnd.lean` composes elaboration, lowering, and optimization:

```lean
theorem end_to_end
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db)
    (params : List (String × Cypher.Value)) (procs : Cypher.Procs)
    (q : Cypher.Query) {plan : GraphIR.Plan} {sql' : Sql.Query}
    (helab : Elaborate.elaborate q = .ok plan)
    (hcomp : compileCypher m q = .ok sql')
    {rows : List Cypher.Row}
    (helabCorrect :
      Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩ q = .ok rows →
      ∃ grows, CypherLean.run (graphOf m db) plan = some grows ∧
        Forall2 (OutRowRel (graphOf m db)) rows grows)
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩ q = .ok rows) :
    ResultContract m sql' ∧
    Forall2 (OutRowRel (graphOf m db)) rows ((evalQuery db sql').map outS)
```

Concrete instantiations (`end_to_end_match_where_return`, `end_to_end_return`) discharge `helabCorrect` directly. Full clause-by-clause coverage of `elaboration_correct` and `elaboration_complete` is ongoing (see [ROADMAP.md](ROADMAP.md)).

## openCypher TCK Conformance

Running `tools/tck_spec.py` against `cypher-lean --spec-server` on the pinned openCypher 9 TCK (**3,515** deterministic read-only scenarios executed; 318 updating scenarios and 64 nondeterministic `rand()` scenarios skipped):

| Scope | Pass | Total | Rate |
|---|---:|---:|---:|
| **All deterministic read-only TCK scenarios** | **3,515** | **3,515** | **100.0%** |
| `clauses/*` | 962 | 962 | 100.0% |
| `expressions/*` | 2,523 | 2,523 | 100.0% |
| `useCases/*` | 30 | 30 | 100.0% |

<details>
<summary>Per-feature-group breakdown (32 groups)</summary>

| Feature Group | Pass | Total | Rate |
|---|---:|---:|---:|
| `clauses/call` | 52 | 52 | 100.0% |
| `clauses/match` | 380 | 380 | 100.0% |
| `clauses/match-where` | 34 | 34 | 100.0% |
| `clauses/return` | 59 | 59 | 100.0% |
| `clauses/return-orderby` | 35 | 35 | 100.0% |
| `clauses/return-skip-limit` | 30 | 30 | 100.0% |
| `clauses/union` | 12 | 12 | 100.0% |
| `clauses/unwind` | 12 | 12 | 100.0% |
| `clauses/with` | 28 | 28 | 100.0% |
| `clauses/with-orderBy` | 292 | 292 | 100.0% |
| `clauses/with-skip-limit` | 9 | 9 | 100.0% |
| `clauses/with-where` | 19 | 19 | 100.0% |
| `expressions/aggregation` | 35 | 35 | 100.0% |
| `expressions/boolean` | 150 | 150 | 100.0% |
| `expressions/comparison` | 72 | 72 | 100.0% |
| `expressions/conditional` | 13 | 13 | 100.0% |
| `expressions/existentialSubqueries` | 9 | 9 | 100.0% |
| `expressions/graph` | 55 | 55 | 100.0% |
| `expressions/list` | 181 | 181 | 100.0% |
| `expressions/literals` | 131 | 131 | 100.0% |
| `expressions/map` | 44 | 44 | 100.0% |
| `expressions/mathematical` | 6 | 6 | 100.0% |
| `expressions/null` | 44 | 44 | 100.0% |
| `expressions/path` | 7 | 7 | 100.0% |
| `expressions/pattern` | 49 | 49 | 100.0% |
| `expressions/precedence` | 121 | 121 | 100.0% |
| `expressions/quantifier` | 541 | 541 | 100.0% |
| `expressions/string` | 32 | 32 | 100.0% |
| `expressions/temporal` | 986 | 986 | 100.0% |
| `expressions/typeConversion` | 47 | 47 | 100.0% |
| `useCases/countingSubgraphMatches` | 11 | 11 | 100.0% |
| `useCases/triadicSelection` | 19 | 19 | 100.0% |

</details>

Skipped scenarios (382 of 3,897 total):
- 318 updating queries (`CREATE`/`MERGE`/`SET`/`DELETE`/`REMOVE`) — outside the read-only specification
- 64 `rand()` queries — nondeterministic, not modeled in a pure deterministic semantics (compile-time error checks on `rand()`, such as `RETURN count(rand())`, are still executed and pass)

## Building

Verify all Lean proofs standalone (requires Lean `v4.19.0` via `elan`):

```bash
make proofs
```

Build `libCypherLean` and run the Rust CLI + integration tests (requires the sibling `../orchiddb` checkout):

```bash
make test
```

Run the TCK harness (requires Python 3 with `lark` and `json5`):

```bash
python3 tools/tck_spec.py
```

## Trust boundary

Not proved in Lean:
- OrchidDB's ANTLR parser and parse-tree-to-AST frontend (`src/cypherast.rs`, `src/graphir.rs`)
- C FFI marshaling (`native/bridge.c`) and SQL text rendering
- PostgreSQL's runtime agreement with the `Scalar` typeclass operations and `ValidDb` key constraints
