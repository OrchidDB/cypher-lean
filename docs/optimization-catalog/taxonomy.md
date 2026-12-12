# Optimization taxonomy (canonical IDs)

Stable IDs used by every research file and every catalog entry. Format: `id` — name — scope.
If a system implements something that does not fit, research files may introduce a new id
prefixed with the category key (e.g. `graph.new-thing`) and mark it `NEW` — the merge step
will fold it into this list.

## expr — Expression & predicate simplification
- `expr.const-fold` — constant folding / evaluation of deterministic constant expressions
- `expr.bool-simplify` — boolean algebra (`x AND TRUE`, double negation, De Morgan, absorption, CNF/DNF normalization)
- `expr.null-simplify` — null propagation / `IS NULL` folding using NOT NULL constraints
- `expr.distinct-from-simplify` — `IS [NOT] DISTINCT FROM NULL` → `IS [NOT] NULL` and `IS [NOT] DISTINCT FROM` → `=`/`<>` on non-nullable inputs
- `expr.is-bool-simplify` — `IS [NOT] TRUE/FALSE/UNKNOWN` → plain boolean expression on non-nullable inputs
- `expr.coalesce-nonnull` — `COALESCE()` / `ROW(...) IS [NOT] NULL` short-circuiting via non-nullable inputs
- `expr.or-to-saop` — `OR`-of-equalities on same column → `= ANY(ARRAY[...])` / `IN (...)` for index/scan efficiency
- `expr.in-values-to-any` — `IN (VALUES ...)` → `= ANY(ARRAY[...])` for statistics and index scans
- `expr.contradiction` — detect unsatisfiable predicates (`x=1 AND x=2`, `WHERE FALSE`) → empty relation
- `expr.redundant-pred` — remove duplicate / implied conjuncts
- `expr.transitive-pred` — transitive closure / equivalence classes (`a=b AND b=5 ⇒ a=5`)
- `expr.in-list` — IN-list rewrites (to OR, to `= ANY(array)`, to hash lookup, to VALUES join)
- `expr.like-range` — LIKE prefix / string predicates → range, regex simplification
- `expr.range-merge` — merge range predicates (`x>1 AND x>3`), OR-of-equalities to IN, SARG building
- `expr.case-simplify` — CASE / COALESCE / NULLIF simplification and lifting
- `expr.cast-simplify` — cast removal / unwrap-cast-in-comparison
- `expr.cse` — common sub-expression elimination within an operator
- `expr.arith-simplify` — arithmetic identities, comparison rearrangement (`x+1>5 ⇒ x>4`), date-arith simplification
- `expr.monotonic` — monotonic-function / order-preserving expression reasoning
- `expr.param-fold` — plan-time folding of parameters / stable functions (`now()`), prepared-statement custom vs generic plans

## pred — Predicate movement
- `pred.pushdown-project` — filter push through projection / derived table
- `pred.pushdown-join` — filter push into join inputs / join condition (incl. outer-join–aware rules)
- `pred.pushdown-agg` — filter on grouping keys pushed below aggregation (HAVING → WHERE)
- `pred.having-grouping-sets` — push eligible `HAVING` clauses below `GROUPING SETS` into `WHERE`
- `pred.pushdown-setop` — filter push into UNION / INTERSECT / EXCEPT branches
- `pred.pushdown-window` — filter on PARTITION BY keys pushed below window functions
- `pred.pushdown-scan` — filter pushed into table scan / storage / connector (source abilities)
- `pred.pushdown-cte` — predicate push into (non-recursive) CTE / view
- `pred.pullup` — filter pull-up (to enable other rewrites, e.g. through correlation)
- `pred.join-derive` — derive join conditions / infer filters across joins (incl. IS NOT NULL inference on join keys)
- `pred.reorder` — reorder conjuncts by selectivity/cost (incl. adaptive filter reordering at runtime)
- `pred.or-expansion` — OR expansion to UNION ALL / OR factoring (`(a AND b) OR (a AND c) ⇒ a AND (b OR c)`)

## proj — Projection & column handling
- `proj.prune` — column pruning / projection pushdown
- `proj.merge` — merge adjacent projections, remove identity projections
- `proj.late-mat` — late materialization (fetch wide columns after filter/limit/join)
- `proj.unused-cte` — drop unused CTEs / subquery outputs
- `proj.expr-pushdown` — push computed expressions to source / compute once below join

## subq — Subqueries & decorrelation
- `subq.exists-semijoin` — EXISTS / IN → semi-join
- `subq.corr-in-lateral` — correlated `IN` (`ANY`) subquery pull-up to `LATERAL` semi-join
- `subq.notexists-antijoin` — NOT EXISTS → anti-join
- `subq.notin-antijoin` — `NOT IN (SELECT ...)` → anti-join (under non-nullability or null-aware anti-join)
- `subq.scalar-decorrelate` — correlated scalar / aggregate subquery → join + group (count-bug aware)
- `subq.lateral-decorrelate` — LATERAL / APPLY decorrelation (incl. generic dependent-join flattening)
- `subq.uncorrelated-once` — evaluate uncorrelated subquery once / init-plan / constant subquery
- `subq.cache` — memoize correlated subquery results per parameter value
- `subq.magic-decorrelate` — magic-set style decorrelation (push distinct outer keys into subquery)
- `subq.any-all` — ANY/ALL/quantified comparison → MIN/MAX or semi-join rewrites
- `subq.exists-limit` — strip ORDER BY/DISTINCT/LIMIT inside EXISTS, stop at first match
- `subq.count-gt-zero-to-exists` — COUNT(*) > 0 subquery → EXISTS semi-join

## merge — View / derived-table / CTE merging
- `merge.view` — view / derived-table merging (subquery flattening)
- `merge.cte-inline` — CTE inlining vs materialization decision
- `merge.setop-flatten` — flatten nested UNION / set-op trees
- `merge.cte-reuse` — share one materialized CTE among multiple references

## join — Join elimination & simplification
- `join.elim-fk` — inner join elimination via foreign key + unused columns
- `join.elim-outer-unique` — LEFT JOIN elimination when inner side is unique on join key & unused
- `join.elim-self` — self-join elimination on unique key
- `join.outer-to-inner` — outer join simplification via null-rejecting predicates
- `join.full-to-left` — FULL OUTER → LEFT/RIGHT/INNER
- `join.semi-reduce` — semi-join reduction / join → semi-join when only existence is needed
- `join.empty-prune` — empty-relation propagation (joins/unions with provably empty inputs)
- `join.cross-to-inner` — cartesian product → inner join by finding join predicates
- `join.redundant-distinct` — DISTINCT/uniqueness reasoning to drop or add duplicate elimination around joins

## order — Join ordering & enumeration
- `order.dp` — dynamic programming enumeration (DPsize / DPccp / DPhyp, hypergraph)
- `order.greedy` — greedy / heuristic join ordering (incl. GOO, LOPT, MultiJoin)
- `order.genetic` — randomized / genetic search (GEQO) for large join counts
- `order.outer-reorder` — reordering across outer/semi/anti joins (associativity rules)
- `order.bushy` — bushy tree exploration
- `order.cardinality` — cardinality estimation drives ordering (histograms, NDV, FK-aware estimates)
- `order.hints` — user hints / fixed join order controls

## phys — Physical join & operator selection
- `phys.join-algo` — choose hash / merge / nested-loop / index-nested-loop join
- `phys.build-side` — choose hash join build side / swap inputs
- `phys.right-semi-join` — Right Semi Join (hash outer side, probe with inner side)
- `phys.runtime-filter` — runtime filters (bloom / min-max / dynamic filter / sideways information passing)
- `phys.partitionwise` — partition-wise join / aggregate
- `phys.bka-mrr` — batched key access / multi-range read / block nested loop
- `phys.memoize` — parameterized inner-side result cache (Memoize)
- `phys.memoize-antijoin` — Memoize caching for anti-joins with unique inner sides
- `phys.parallel` — parallel plans (gather, exchange, morsel-driven)
- `phys.adaptive` — adaptive / runtime re-optimization (adaptive joins, re-planning, adaptive skew handling)
- `phys.vectorize` — vectorized / compiled (JIT, code-gen) execution choices
- `phys.factorized-rows` — preserve factorized join outputs and flatten on demand
- `phys.distribution` — distribution / exchange placement & elimination (shuffle avoidance, broadcast vs hash)

## agg — Aggregation
- `agg.eager` — aggregate pushdown below join (eager / partial pre-aggregation)
- `agg.pullup` — aggregate pull-up above join
- `agg.two-phase` — local/global (partial/final) aggregation
- `agg.distinct-split` — split DISTINCT aggregates (expand distinct agg, partial-final split for skew)
- `agg.groupby-reduce` — remove redundant GROUP BY keys via functional dependencies / keys
- `agg.groupby-elim` — remove GROUP BY / DISTINCT entirely when input is already unique
- `agg.minmax-index` — MIN/MAX via index / ordered scan; COUNT(*) from metadata
- `agg.reuse` — reuse/merge duplicate aggregate calls, remove unused aggregates
- `agg.distinct-to-groupby` — DISTINCT ↔ GROUP BY conversion
- `agg.grouping-sets` — grouping sets / rollup / cube expansion & optimization
- `agg.filter-extract` — aggregate FILTER clause rewrites / conditional aggregation
- `agg.streaming` — sorted/streaming (ordered) aggregation exploiting input order
- `agg.groupby-reorder` — reorder `GROUP BY` keys to match `ORDER BY` or input sort order
- `agg.distinct-reorder` — reorder `SELECT DISTINCT` keys to avoid extra sorting
- `agg.const-keys` — remove constant grouping keys

## sort — Sort, limit & Top-N
- `sort.elim` — remove sorts satisfied by input order (interesting orders, index order)
- `sort.limit-pushdown` — LIMIT/OFFSET pushdown through union/project/outer-join/source
- `sort.topn` — ORDER BY + LIMIT → Top-N operator / heap sort
- `sort.incremental` — incremental / partial sort on presorted prefix
- `sort.subquery-drop` — drop ORDER BY in subqueries/derived tables where it has no effect
- `sort.key-reduce` — remove redundant sort keys (constants, FD-implied keys)

## setop — Set operations
- `setop.union-distinct` — UNION → UNION ALL when branches are disjoint / unique
- `setop.intersect-except-join` — INTERSECT/EXCEPT → semi/anti-join or aggregate rewrite
- `setop.merge` — merge adjacent set operations; pull common filters/projections out of branches
- `setop.agg-pushdown` — push aggregate/limit/projection into union branches

## win — Window functions
- `win.merge` — merge windows with compatible partition/order specs; share sorts
- `win.topn` — ROW_NUMBER/RANK filter → Top-N / ranking operator (dedup)
- `win.to-agg` — window → aggregate+join rewrites or vice versa
- `win.prune` — remove unused window computations

## access — Access paths & storage pruning
- `access.index-scan` — index scan / seek choice
- `access.index-only` — covering / index-only scan
- `access.bitmap` — bitmap AND/OR, index merge
- `access.skip-scan` — skip / loose index scan
- `access.icp` — index condition pushdown / storage predicate evaluation
- `access.partition-prune` — static & dynamic partition pruning
- `access.zonemap` — min/max zone-map / row-group / stats pruning
- `access.sample` — tablesample / approximate execution

## mat — Materialization, reuse & caching
- `mat.mv-rewrite` — materialized view / summary table query rewriting (lattices)
- `mat.subplan-reuse` — common sub-plan / sub-tree reuse (incl. multi-query CSE)
- `mat.result-cache` — query / plan result caching
- `mat.plan-cache` — prepared plan caching (generic vs custom plans)
- `mat.partial` — partial materialization (split a plan between a continuous engine and a residual query)

## rec — Recursive queries & transitive closure
- `rec.semi-naive` — semi-naive (delta) evaluation of recursion
- `rec.pred-pushdown` — push predicates into the base case and recursive step
- `rec.magic-sets` — magic sets / seeded recursion from bound arguments
- `rec.reach` — reachability rewrite (dedup key closure instead of path enumeration)
- `rec.direction` — choose forward vs backward (or bidirectional) recursion
- `rec.unroll` — recursion elimination / unrolling (bounded depth → joins/unions, empty)
- `rec.cycle-elide` — drop cycle detection / visited history when provably unnecessary
- `rec.using-key` — keyed / aggregated recursion (e.g. `USING KEY`, min-path) to bound state
- `rec.late-mat` — late materialization out of recursive CTEs (carry keys only)
- `rec.distinct` — deduplicate recursion when only distinct endpoints are observed

## graph — Graph-pattern optimizations
- `graph.anchor` — choose starting point of a pattern (label scan vs index seek vs id seek)
- `graph.expand-order` — order of expansions / traversal direction choice
- `graph.expand-into` — Expand(Into) / closing a cycle with a check instead of a join
- `graph.varlength-prune` — pruning var-length expand (distinct endpoints, BFS instead of DFS)
- `graph.shortest-path` — shortest-path planning (bidirectional BFS, filter-aware)
- `graph.label-infer` — label / type inference from schema to tighten scans
- `graph.rel-uniqueness` — relationship-isomorphism (trail) check elimination / reduction
- `graph.count-store` — counts from statistics store (node/rel counts by label/type)
- `graph.optional-elim` — OPTIONAL MATCH elimination / conversion
- `graph.eager` — eagerness analysis (avoid read/write conflicts with minimal materialization)
- `graph.triadic` — triadic selection / closure-aware expansion
- `graph.filter-into-expand` — push predicates into expansions / traversals
- `graph.matrix-traverse` — algebraic / sparse-matrix traversal reordering (GraphBLAS)
- `graph.or-leaf` — OR of label/predicates → union of seeks
- `graph.cartesian-to-join` — cartesian products → value hash join / nested index join
- `graph.ordered` — order-preserving planning (ordered aggregation / provided order)
- `graph.cypher-to-sql` — graph pattern → relational join lowering choices

## stream — Streaming / continuous query optimizations
- `stream.changelog-infer` — changelog-mode / update-kind inference (append, upsert, retract)
- `stream.upsert-key` — upsert-key derivation; drop ChangelogNormalize / sink materializer when keys line up
- `stream.minibatch` — mini-batch processing of aggregates / joins
- `stream.local-global` — local-global (two-stage) streaming aggregation
- `stream.split-distinct` — partial-final split for skewed COUNT DISTINCT
- `stream.window-agg` — window TVF aggregation (tumble/hop/cumulate/session), slicing / pane sharing
- `stream.window-join` — window join / interval join conversion from regular join
- `stream.temporal-join` — temporal (versioned) join / lookup join instead of regular stream join
- `stream.dedup` — deduplication / ROW_NUMBER → keep-first/keep-last operator
- `stream.topn` — streaming Top-N / rank with append-fast/update-fast strategies
- `stream.watermark-pushdown` — watermark / time-attribute push-down to sources
- `stream.state-ttl` — state retention / TTL / state-size reduction choices
- `stream.multi-join` — multi-way streaming join (single operator) / delta join
- `stream.subplan-reuse` — source/sub-plan reuse across multiple sinks (statement sets)
- `stream.async-lookup` — async/cached lookup joins
- `stream.incremental` — incremental view maintenance / delta rules

## cost — Cost model, statistics & framework
- `cost.histograms` — histograms, MCV lists, NDV sketches (HLL), sampling
- `cost.extended-stats` — multi-column / correlated statistics, functional dependencies
- `cost.feedback` — cardinality feedback / runtime statistics reuse
- `cost.framework` — optimizer framework (Volcano/Cascades memo, rule-based heuristic phases, fixpoint passes)
- `cost.metadata` — derived plan properties (uniqueness, FDs, row-count, predicates, collation) used by rules
- `cost.proof` — machine-checked correctness of rewrites (proof assistant / formal verification)

## col — Columnar & search storage optimizations
- `col.dict-filter` — dictionary-encoded predicate evaluation directly on dictionary entries / codes
- `col.dict-agg` — dictionary-encoded grouping and aggregation on integer codes before decoding
- `col.global-dict` — global / low-cardinality dictionary rewrite across scans, filters, joins, and aggregations
- `col.rle-exec` — RLE / constant-block compressed execution without expanding to flat vectors
- `col.bitpacked-simd` — SIMD bit-packed / FOR / selection-vector predicate evaluation
- `col.late-decode` — lazy / deferred column decoding and materialization after filter evaluation
- `col.prewhere-stage` — staged multi-column filter ordering (PREWHERE) by I/O cost and selectivity
- `col.bloom-skip` — Bloom / split-block / token-bloom filter block and granule skipping
- `col.bitmap-index` — Roaring / compressed bitmap index evaluation and boolean intersection
- `col.inverted-skip` — inverted / posting-list index filtering for equality, IN, and full-text predicates
- `col.bkd-range-skip` — BKD / kd-tree / range-encoded index block pruning for numeric, date, and geo ranges
- `col.fst-prefix-skip` — FST / trie / N-gram index acceleration for prefix, wildcard LIKE, and regex predicates
- `col.page-index-prune` — column page, granule, or micro-partition pruning via min/max, null-count, or sparse mark indexes
- `col.shard-segment-prune` — coordinator/broker-level shard, time-chunk, and segment metadata pruning
- `col.delete-vector-push` — delete-bitmap / live-docs tombstone pushdown into columnar and index scans
- `col.sort-key-prefix` — physical sorting/clustering-key range narrowing and order-preserving scan/aggregation
- `col.rollup-rewrite` — transparent routing of aggregate queries to ingestion/storage rollups or pre-aggregated projections
- `col.star-tree` — Star-Tree / multi-dimensional pre-aggregation tree traversal for filtered aggregations
- `col.metadata-agg` — segment/block metadata-only `COUNT(*)`, `MIN`, `MAX`, and cardinality evaluation
- `col.topn-early-term` — Top-K / Block-Max WAND and dynamic threshold pruning of blocks and posting lists
- `col.index-sort-early-term` — index-sorted segment early termination when physical sort order matches `ORDER BY … LIMIT`
- `col.subcolumn-prune` — semi-structured / JSON / variant typed subcolumn extraction and pruning
- `col.adaptive-cracking` — adaptive indexing, database cracking, and lightweight column imprints built on demand
- `col.colocated-shard` — colocated / bucket-aligned shard join and local aggregation without network shuffle
- `col.vector-ann-filter` — cost/selectivity-based pre-, in-graph, or post-filtering for hybrid ANN vector + columnar search
- `col.synthetic-source` — columnar doc-values reconstruction (`_source` elision) to avoid row-blob decompression
- `col.short-circuit-agg` — inverted-index / BKD point-count shortcutting for date histograms, terms, and match-all counts
- `col.io-coalesce` — columnar I/O range coalescing and async row-group/stripe prefetching
