import CypherLean.Statistics
import CypherLean.Optimize.Pipeline

/-!
# Estimates that fill in a plan choice

`Statistics.planChoice s m` turns a statistics document into a `Sql.PlanChoice`.
Nothing here is proved, and nothing needs to be: `Sql.optimizeWith_correct`
holds for every `PlanChoice`, so these estimates can only make a plan faster or
slower. Wherever the document does not say enough, the choice falls back to the
plan used without statistics.

The estimates:

- **Selectivity** of a `WHERE` conjunct over base tables. An equality with a
  literal uses the value's `frequent` count, or spreads the remaining rows over
  the remaining `distinct` values. A range comparison with a literal uses the
  `histogram`. An equality between two columns divides by the larger `distinct`
  count. `IS NOT NULL` uses `nulls`.
- **Seed counts** for magic seeding: the rows of the `FROM` prefix before a
  recursive trail, and the distinct source keys among them. Seeding pays for
  the prefix twice and then runs the recursion once per distinct key; per-row
  recursion runs it once per prefix row, but can stop early under a `LIMIT`.
- **Start degree** for a reachability `EXISTS`: relationships leaving the start
  node. A literal key uses the `frequent` count of that value in the
  relationship's key column, a literal range uses both histograms, and otherwise
  the average. A walk direction without an index on the columns it looks up
  scans the relationship table once more per probe.
-/

namespace CypherLean

open Sql

namespace Cost

/-- A cost-model constant: the work of starting one `LATERAL` recursive
subquery, in relationship lookups. -/
def lateralStartup : Float := 4

/-- Selectivity of a predicate the model does not understand. -/
def unknownSelectivity : Float := 0.5

def statOfLit : GraphIR.Lit → Option StatValue
  | .int i => some (.num (Float.ofInt i))
  | .string s => some (.text s)
  | .bool b => some (.bool b)
  | _ => none

/-- Rows whose column equals `v`. -/
def eqRows (c : ColumnStats) (rows : Float) (v : StatValue) : Float :=
  match c.frequent.find? (fun (x, _) => (x.eq? v).getD false) with
  | some (_, n) => n.toFloat
  | none =>
    let nonNull := rows - (c.nulls.getD 0).toFloat
    let frequentRows := (c.frequent.foldl (fun acc (p : StatValue × Nat) => acc + p.2) 0).toFloat
    match c.distinct with
    | some d =>
      let rest := d - c.frequent.length
      if rest == 0 then 0 else max 0 (nonNull - frequentRows) / rest.toFloat
    | none => rows * 0.1

private def interpolate (lo hi v : StatValue) : Float :=
  match lo, hi, v with
  | .num a, .num b, .num x => if b > a then min 1 (max 0 ((x - a) / (b - a))) else 0.5
  | _, _, _ => 0.5

/-- Fraction of non-`NULL` values below `v`, from equi-depth bucket bounds. -/
def histogramBelow (h : List StatValue) (v : StatValue) : Option Float :=
  if h.length < 2 then none else
  let buckets := (h.length - 1).toFloat
  let rec go (i : Nat) : List StatValue → Float
    | lo :: hi :: rest =>
      if (v.lt? lo).getD false then i.toFloat / buckets
      else if !(hi.lt? v).getD true then (i.toFloat + interpolate lo hi v) / buckets
      else go (i + 1) (hi :: rest)
    | _ => 1
  some (go 0 h)

/-- Tables at each `FROM` position, `none` for anything but a base table. -/
def fromTables : List From → List (Option String)
  | [] => []
  | .item (.table n) :: rest => some n :: fromTables rest
  | .item _ :: rest => none :: fromTables rest
  | .leftJoin is _ :: rest =>
    is.map (fun | .table n => some n | _ => none) ++ fromTables rest

/-- Column references at level `lvl`, or `none` when the expression may read
columns the model cannot see (subqueries, function arguments). -/
def colRefs (lvl : Nat) : Expr → Option (List (Nat × String))
  | .col l p c => some (if l == lvl then [(p, c)] else [])
  | .lit _ | .countStar => some []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    return (← colRefs lvl a) ++ (← colRefs lvl b)
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => colRefs lvl a
  | _ => none

/-- What the model knows about the `FROM` of one `SELECT` at level `lvl`. -/
structure Scope where
  stats : Statistics
  lvl : Nat
  tables : List (Option String)

def Scope.table? (sc : Scope) (pos : Nat) : Option TableStats :=
  (sc.tables[pos]?).join.bind sc.stats.table?

def Scope.rows? (sc : Scope) (pos : Nat) : Option Float :=
  (sc.table? pos).bind fun t => t.rows.map (·.toFloat)

/-- Rows and statistics of column `c` at position `pos`. -/
def Scope.column? (sc : Scope) (pos : Nat) (c : String) : Option (Float × ColumnStats) := do
  let t ← sc.table? pos
  pure ((← t.rows).toFloat, ← t.column? c)

def flip : CmpOp → CmpOp
  | .lt => .gt | .le => .ge | .gt => .lt | .ge => .le | op => op

/-- Selectivity of `col op v`. -/
def Scope.compareSel (sc : Scope) (pos : Nat) (c : String) (op : CmpOp) (v : GraphIR.Lit) : Float :=
  match sc.column? pos c, statOfLit v with
  | some (rows, cs), some v =>
    if rows == 0 then 0 else
    let nonNull := 1 - (cs.nulls.getD 0).toFloat / rows
    match op with
    | .eq => eqRows cs rows v / rows
    | .ne => nonNull - eqRows cs rows v / rows
    | .lt | .le => match histogramBelow cs.histogram v with
      | some f => nonNull * f
      | none => 1 / 3
    | .gt | .ge => match histogramBelow cs.histogram v with
      | some f => nonNull * (1 - f)
      | none => 1 / 3
  | _, _ => if op == .eq then 0.1 else 1 / 3

def Scope.distinct? (sc : Scope) (pos : Nat) (c : String) : Option Float :=
  (sc.column? pos c).bind fun (_, cs) => cs.distinct.map (·.toFloat)

/-- Selectivity of one predicate. -/
def Scope.selectivity (sc : Scope) : Expr → Float
  | .cmp op (.col l p c) (.lit v) => if l == sc.lvl then sc.compareSel p c op v else unknownSelectivity
  | .cmp op (.lit v) (.col l p c) => if l == sc.lvl then sc.compareSel p c (flip op) v else unknownSelectivity
  | .cmp .eq (.col l₁ p₁ c₁) (.col l₂ p₂ c₂) =>
    if l₁ == sc.lvl && l₂ == sc.lvl then
      match sc.distinct? p₁ c₁, sc.distinct? p₂ c₂, sc.rows? p₁, sc.rows? p₂ with
      | some d₁, some d₂, _, _ => 1 / max 1 (max d₁ d₂)
      | some d, none, _, _ | none, some d, _, _ => 1 / max 1 d
      | none, none, some r₁, some r₂ => 1 / max 1 (max r₁ r₂)
      | _, _, _, _ => 0.1
    else unknownSelectivity
  | .isNull (.col l p c) =>
    match sc.column? p c with
    | some (rows, cs) => if l == sc.lvl && rows > 0 then cs.nullFraction rows else 0.05
    | none => 0.05
  | .isNotNull (.col l p c) =>
    match sc.column? p c with
    | some (rows, cs) => if l == sc.lvl && rows > 0 then 1 - (cs.nulls.getD 0).toFloat / rows else 1
    | none => 1
  | .cmp .eq (.col l p c) (.fn "__pg_param" _) | .cmp .eq (.fn "__pg_param" _) (.col l p c) =>
    if l == sc.lvl then
      match sc.column? p c with
      | some (rows, cs) => cs.selectivityEq rows none
      | none => 0.1
    else unknownSelectivity
  | .fn "__pg_quant" [.col l p c, _, .lit (.string "= ANY")] =>
    if l == sc.lvl then
      let batchSz : Float :=
        match (sc.tables[p]?).join with
        | some tbl => (sc.stats.expectedBatchSize tbl c none 10).toFloat
        | none => 10.0
      match sc.column? p c with
      | some (rows, cs) => min 1.0 (cs.selectivityEq rows none * batchSz)
      | none => min 1.0 (0.05 * batchSz)
    else unknownSelectivity
  | .and a b => sc.selectivity a * sc.selectivity b
  | .or a b => let x := sc.selectivity a; let y := sc.selectivity b; x + y - x * y
  | .not a => 1 - sc.selectivity a
  | .lit (.bool true) => 1
  | _ => unknownSelectivity

/-- Rows of the first `n` `FROM` positions after the conjuncts that read only them. -/
def Scope.prefixRows? (sc : Scope) (n : Nat) (filter : List Expr) : Option Float := do
  let rows ← (List.range n).mapM sc.rows?
  let own := (filter.flatMap flattenAnd).filter fun e =>
    match colRefs sc.lvl e with
    | some refs => refs.all (·.1 < n)
    | none => false
  pure (rows.foldl (· * ·) 1 * (own.map sc.selectivity).foldl (· * ·) 1)

/-- Distinct values of `keys` (columns at level `lvl`) among rows of the
first `n` positions that pass `filter`. -/
def Scope.distinctKeys? (sc : Scope) (m : Mapping) (n : Nat) (filter : List Expr)
    (keys : List Expr) : Option Float := do
  let total ← sc.prefixRows? n filter
  let cols : List (Nat × String) ← keys.mapM fun
    | .col l p c => if l == sc.lvl then some (p, c) else none
    | _ => none
  let pos ← cols.head?.map (·.1)
  unless cols.all (·.1 == pos) do none
  let table ← (sc.tables[pos]?).join
  let rows ← sc.rows? pos
  let own := (filter.flatMap flattenAnd).filter fun e =>
    match colRefs sc.lvl e with
    | some refs => !refs.isEmpty && refs.all (·.1 == pos)
    | none => false
  let ownRows := rows * (own.map sc.selectivity).foldl (· * ·) 1
  let isKey := m.nodes.any fun nm => nm.table == table && nm.key.all (cols.map (·.2)).contains
  let byColumns : Option Float :=
    (cols.mapM fun (p : Nat × String) => sc.distinct? pos p.2).map fun ds => ds.foldl (· * ·) 1
  let distinct := if isKey then ownRows else min ownRows (byColumns.getD ownRows)
  pure (min total distinct)

/-- Relationships of edge table `et` per distinct value of `fromCols`, after
dropping relationships whose `fromCols` are `NULL`. -/
def degree? (s : Statistics) (m : Mapping) (et : String) (fromCols : List String) : Option Float := do
  let em ← m.edges.find? fun em =>
    em.table == et && (em.sourceKey == fromCols || em.targetKey == fromCols)
  let rel := s.relationships.find? (·.relationship == em.relationship)
  let table := s.table? et
  let columns := fromCols.filterMap fun c => table.bind (·.column? c)
  let nulls := (columns.filterMap (·.nulls)).max?.getD 0
  let edges ← ((rel.bind (·.edges)).orElse fun _ => table.bind (·.rows)).map (· - nulls)
  let fromSource := em.sourceKey == fromCols
  let keys ← (rel.bind fun r => if fromSource then r.sources else r.targets).orElse fun _ =>
    (columns.filterMap (·.distinct)).max?
  if keys == 0 then none else some (edges.toFloat / keys.toFloat)

/-- Relationship rows of edge table `et`. -/
def edgeRows? (s : Statistics) (m : Mapping) (et : String) : Option Float :=
  let rel := (m.edges.find? (·.table == et)).bind fun em =>
    s.relationships.find? (·.relationship == em.relationship)
  ((rel.bind (·.edges)).orElse fun _ => (s.table? et).bind (·.rows)).map (·.toFloat)

/-- Can an index look up rows by `cols`? Its leading columns within `cols` must
include one outside `shared`, the columns both walk directions use (such as a
tenant column). With no indexes listed for the table, assume so. -/
def indexed (s : Statistics) (table : String) (cols shared : List String) : Bool :=
  match s.table? table with
  | some t => t.indexes.isEmpty || t.indexes.any fun ix =>
      (ix.takeWhile cols.contains).any fun c => !shared.contains c
  | none => true

/-- Expected nodes a deduplicated walk visits from a start with `first`
relationships, when later nodes have `degree` each, capped at `nodes`. -/
def walkWork (first degree nodes : Float) : Float :=
  let growth := if degree >= 1 then nodes else 1 / (1 - degree)
  min nodes (first * growth)

/-- Expected relationships per trail origin of an edge-distinct trail
enumeration (`UNION ALL`), capped at `cap`. -/
def trailWork (degree cap : Float) : Float :=
  if degree >= 1 then cap else min cap (degree / (1 - degree))

/-- Binary join tree produced by bushy DP join-order enumeration (`order.bushy`). -/
inductive JoinTree where
  | leaf (idx : Nat)
  | node (left right : JoinTree)
  deriving Repr, DecidableEq, Inhabited

/-- Leaf indices of a `JoinTree` in left-to-right order. -/
def JoinTree.leaves : JoinTree → List Nat
  | .leaf i => [i]
  | .node l r => l.leaves ++ r.leaves

/-- Left-deep identity join tree `(((0 1) 2) ... (n-1))` over `n` tables. -/
def leftDeepJoinTree : Nat → JoinTree
  | 0 | 1 => .leaf 0
  | k + 2 =>
    (List.range (k + 1)).foldl (fun acc i => .node acc (.leaf (i + 1))) (.leaf 0)

end Cost

namespace Statistics

open Cost

/-- Relationships leaving one start node: from a literal key value, a literal
range, or the table average. `startKey` are the start node's key expressions
read at the site's outer level, `keyCols` the node key columns, and `fromCols`
the matching relationship columns. -/
def startDegree (s : Statistics) (m : Mapping) (site : ReachSite) (startKey : List Expr)
    (keyCols fromCols : List String) : Option Float := do
  let average ← degree? s m site.edgeTable fromCols
  let sc : Scope := ⟨s, site.outerLevel, fromTables site.outerFroms⟩
  let conjuncts := site.outerFilter.flatMap flattenAnd
  let edgeTable := s.table? site.edgeTable
  let edgeRows := edgeRows? s m site.edgeTable
  let perKey := ((startKey.zip (keyCols.zip fromCols)).filterMap fun (e, kc, fc) =>
    match e with
    | .col l p c =>
      if l != site.outerLevel || c != kc then none else
      let edgeCol := edgeTable.bind (·.column? fc)
      conjuncts.findSome? fun
        | .cmp .eq (.col l' p' c') (.lit v) | .cmp .eq (.lit v) (.col l' p' c') =>
          if l' == l && p' == p && c' == c then
            do pure (eqRows (← edgeCol) (← edgeRows) (← statOfLit v))
          else none
        | .cmp op (.col l' p' c') (.lit v) =>
          if l' == l && p' == p && c' == c && op != .eq && op != .ne then do
            let below := op == .lt || op == .le
            let v ← statOfLit v
            let ef ← histogramBelow (← edgeCol).histogram v
            let nf ← histogramBelow (← sc.column? p c).2.histogram v
            let nodes ← sc.rows? p
            let (ef, nf) := if below then (ef, nf) else (1 - ef, 1 - nf)
            if nf * nodes < 1 then none else some (ef * (← edgeRows) / (nf * nodes))
          else none
        | _ => none
    | _ => none)
  pure (match perKey with
    | [] => average
    | d :: ds => ds.foldl min d)

/-- Estimated cost of answering one reachability probe from `startKey`,
walking from `fromCols` to `toCols`: one index probe per visited node plus the
relationships those probes return. A walk visits only nodes that some
relationship reaches, the distinct `toCols` keys. -/
def reachCost (s : Statistics) (m : Mapping) (site : ReachSite) (startKey : List Expr)
    (fromCols toCols : List String) : Option Float := do
  let first ← s.startDegree m site startKey site.targetKey fromCols
  let degree ← degree? s m site.edgeTable fromCols
  let edges ← edgeRows? s m site.edgeTable
  let reached := match degree? s m site.edgeTable toCols with
    | some d => if d > 0 then edges / d else edges
    | none => edges
  let nodes := match (s.table? site.targetTable).bind (·.rows) with
    | some n => min n.toFloat reached
    | none => reached
  let visited := walkWork first degree nodes
  let shared := fromCols.filter toCols.contains
  let scan := if indexed s site.edgeTable fromCols shared then 0 else edges
  pure (visited + min edges (visited * degree) + scan)

/-- Run reachability backward when it is estimated cheaper. -/
def reachChoice (s : Statistics) (m : Mapping) (site : ReachSite) : Bool :=
  match s.reachCost m site site.source site.near site.far,
      s.reachCost m site site.target site.far site.near with
  | some forward, some backward => backward < forward
  | _, _ => false

/-- Seed a trail set-at-a-time unless running it once per prefix row is
estimated cheaper. -/
def magicChoice (s : Statistics) (m : Mapping) (site : MagicSite) : Bool :=
  match site.trail with
  | .recTrail et near far _ _ _ _ _ sk _ _ _ =>
    let sc : Scope := ⟨s, 0, fromTables site.pre⟩
    let n := sc.tables.length
    let estimate : Option (Float × Float) := do
      let rows ← sc.prefixRows? n site.filter
      let seeds ← sc.distinctKeys? m n site.filter sk
      let degree ← degree? s m et near
      let edges ← edgeRows? s m et
      let work := trailWork degree edges
      let scan := if indexed s et near (near.filter far.contains) then 0 else edges
      let magic := 2 * rows + seeds * work + scan
      let needed := match site.limit with
        | some k => if site.blocking then rows else min rows (k.toFloat / max 1 work + 1)
        | none => rows
      let lateral := needed * (work + lateralStartup + scan)
      pure (magic, lateral)
    match estimate with
    | some (magic, lateral) => magic <= lateral
    | none => true
  | _ => true

/-- Dynamic-programming (bitmask) join-order enumeration (`order.dp`) for `n ≤ 10`
base tables, minimizing cumulative intermediate cardinality `∑ card(prefix)`.
Falls back to greedy selection when `n > 10` or when any table lacks row counts. -/
def dpJoinOrder (n : Nat) (rows : List Float) (conjuncts : List (List Nat × Float)) : List Nat :=
  let totalMasks := 1 <<< n
  let inf : Float := 1.0e300
  -- Each entry stores `(bestCumCost, card, revOrder)` for subset `mask`.
  let init : Array (Float × Float × List Nat) := Array.replicate totalMasks (inf, 1.0, [])
  let maskContains (mask t : Nat) : Bool := (mask &&& (1 <<< t)) != 0
  let singleCard (t : Nat) : Float :=
    let base := rows.getD t 1.0
    let applies := conjuncts.filter fun (ps, _) => !ps.isEmpty && ps.all (· == t)
    base * (applies.map (·.2)).foldl (· * ·) 1.0
  let init1 := (List.range n).foldl (fun dp t =>
    let c := singleCard t
    dp.set! (1 <<< t) (c, c, [t])) init
  let finalDp := (List.range totalMasks).foldl (fun dp mask =>
    if mask == 0 || (mask &&& (mask - 1)) == 0 then dp
    else
      let best := (List.range n).foldl (fun (acc : Float × Float × List Nat) t =>
        if !maskContains mask t then acc
        else
          let prev := mask ^^^ (1 <<< t)
          let (prevCost, prevCard, prevOrd) := dp.getD prev (inf, 1.0, [])
          let applies := conjuncts.filter fun (ps, _) =>
            !ps.isEmpty && ps.contains t && ps.all (maskContains mask)
          let newCard := prevCard * rows.getD t 1.0 * (applies.map (·.2)).foldl (· * ·) 1.0
          let newCost := prevCost + newCard
          if newCost < acc.1 then (newCost, newCard, t :: prevOrd) else acc) (inf, 1.0, [])
      dp.set! mask best) init1
  let (_, _, revOrd) := finalDp.getD (totalMasks - 1) (inf, 1.0, [])
  if revOrd.length == n then revOrd.reverse else List.range n

/-- Bushy dynamic-programming (bitmask) join-tree enumeration (`order.bushy`) for
`2 ≤ n ≤ 10` base tables. Iterates over all non-empty proper submasks `sub` of
each subset `mask`, computing `cost(sub) + cost(mask ^^^ sub) + card(mask)` and
selecting the minimum-cost binary split `.node leftTree rightTree`.
Falls back to the left-deep identity tree when `n < 2` or `n > 10`. -/
def bushyDpJoinTree (n : Nat) (rows : List Float) (conjuncts : List (List Nat × Float)) : JoinTree :=
  if !(2 ≤ n && n ≤ 10) then leftDeepJoinTree n
  else
    let totalMasks := 1 <<< n
    let inf : Float := 1.0e300
    let maskContains (mask t : Nat) : Bool := (mask &&& (1 <<< t)) != 0
    let subsetCard (mask : Nat) : Float :=
      let base := (List.range n).foldl (fun acc t =>
        if maskContains mask t then acc * rows.getD t 1.0 else acc) 1.0
      let applies := conjuncts.filter fun (ps, _) =>
        !ps.isEmpty && ps.all (maskContains mask)
      base * (applies.map (·.2)).foldl (· * ·) 1.0
    let init : Array (Float × JoinTree) := Array.replicate totalMasks (inf, .leaf 0)
    let init1 := (List.range n).foldl (fun dp t =>
      let m := 1 <<< t
      dp.set! m (subsetCard m, .leaf t)) init
    let rec bestSplit (dp : Array (Float × JoinTree)) (mask : Nat) (mCard : Float)
        (fuel sub : Nat) (acc : Float × JoinTree) : Float × JoinTree :=
      match fuel with
      | 0 => acc
      | fuel + 1 =>
        if sub == 0 then acc
        else
          let other := mask ^^^ sub
          let acc' :=
            if sub < other then
              let (cL, tL) := dp.getD sub (inf, .leaf 0)
              let (cR, tR) := dp.getD other (inf, .leaf 0)
              let c := cL + cR + mCard
              if c < acc.1 then (c, .node tL tR) else acc
            else acc
          bestSplit dp mask mCard fuel ((sub - 1) &&& mask) acc'
    let finalDp := (List.range totalMasks).foldl (fun dp mask =>
      if mask == 0 || (mask &&& (mask - 1)) == 0 then dp
      else
        let mCard := subsetCard mask
        let best := bestSplit dp mask mCard mask ((mask - 1) &&& mask) (inf, .leaf 0)
        dp.set! mask best) init1
    let (_, tree) := finalDp.getD (totalMasks - 1) (inf, leftDeepJoinTree n)
    if tree.leaves.length == n then tree else leftDeepJoinTree n

/-- Compute a bushy join tree for a `JoinSite` using `bushyDpJoinTree` when
`2 ≤ n ≤ 10` and row counts are available for every table, falling back to the
left-deep identity tree otherwise. -/
def bushyJoinTree (s : Statistics) (site : JoinSite) : JoinTree :=
  let n := site.tables.length
  if !(2 ≤ n && n ≤ 10) then leftDeepJoinTree n
  else
    let sc : Scope := ⟨s, site.lvl, site.tables.map some⟩
    match (List.range n).mapM sc.rows? with
    | none => leftDeepJoinTree n
    | some rows =>
      let conjuncts := (site.filter.flatMap flattenAnd).filterMap fun e =>
        (colRefs site.lvl e).map fun refs => (refs.map (·.1), sc.selectivity e)
      bushyDpJoinTree n rows conjuncts

/-- Order the base tables of a `SELECT`: uses exact bitmask DP (`dpJoinOrder`) for
`2 ≤ n ≤ 10` tables, and greedy selection for larger joins. Conjuncts that connect
a new table to chosen ones count only once that table joins, so a table with no
connecting predicate (a cross product) comes last. Without row counts for every
table, the order stays as written. -/
def joinChoice (s : Statistics) (site : JoinSite) : List Nat :=
  let n := site.tables.length
  let identity := List.range n
  let sc : Scope := ⟨s, site.lvl, site.tables.map some⟩
  match (List.range n).mapM sc.rows? with
  | none => identity
  | some rows =>
    let conjuncts := (site.filter.flatMap flattenAnd).filterMap fun e =>
      (colRefs site.lvl e).map fun refs => (refs.map (·.1), sc.selectivity e)
    if 2 ≤ n && n ≤ 10 then
      dpJoinOrder n rows conjuncts
    else
      let joinRows (chosen : List Nat) (card : Float) (t : Nat) : Float :=
        let all := t :: chosen
        let applies := conjuncts.filter fun (ps, _) =>
          !ps.isEmpty && ps.contains t && ps.all all.contains
        card * rows.getD t 1 * (applies.map (·.2)).foldl (· * ·) 1
      let rec go (fuel : Nat) (chosen : List Nat) (card : Float) : List Nat :=
        match fuel with
        | 0 => chosen.reverse
        | fuel + 1 =>
          let rest := identity.filter fun t => !chosen.contains t
          match rest with
          | [] => chosen.reverse
          | t₀ :: ts =>
            let best := ts.foldl (fun b t =>
              if joinRows chosen card t < joinRows chosen card b then t else b) t₀
            go fuel (best :: chosen) (joinRows chosen card best)
      go n [] 1

/-! ## Columnar & Index-Aware Costing (`Mapping.ColumnarMeta`) -/

/-- Look up the optional `ColumnarMeta` for table `tbl` in `m`. -/
def tableColumnarMeta? (m : Mapping) (tbl : String) : Option ColumnarMeta :=
  (m.tables.find? (·.name == tbl)).bind (·.columnar)

/-- Multiplicative access-cost factor (`0.05..1.0`, lower = cheaper) when evaluating predicate `e`
against table `tbl` with `ColumnarMeta`:
- Sort-key prefix or BKD/range index on range/equality: `0.10`
- Inverted / Roaring bitmap / FST / Bloom / custom index match: `0.15`–`0.25`
- Zone-map granule skipping or `LowCardinality` dictionary filter: `0.40`–`0.50`
- Full unindexed column scan: `1.0`. -/
def columnarPredicateFactor (m : Mapping) (lvl : Nat) (tables : List (Option String)) (e : Expr) : Float :=
  let lookup (pos : Nat) : Option ColumnarMeta :=
    (tables[pos]?).join.bind (tableColumnarMeta? m)
  match e with
  | .cmp op (.col l p c) (.lit _) | .cmp op (.lit _) (.col l p c) =>
    if l != lvl then 1.0
    else match lookup p with
    | none => 1.0
    | some cm =>
      if op == .eq then
        if cm.hasLeadingSortKey c || cm.hasIndexOn c [.btree, .bkd, .inverted, .bitmap] then 0.10
        else if cm.hasIndexOn c [.bloom, .custom] then 0.20
        else if cm.isLowCardinality c || cm.hasIndexOn c [.zoneMap] then 0.40
        else 1.0
      else if op == .lt || op == .le || op == .gt || op == .ge then
        if cm.hasLeadingSortKey c || cm.hasIndexOn c [.btree, .bkd] then 0.12
        else if cm.hasIndexOn c [.zoneMap, .starTree] then 0.35
        else if cm.isLowCardinality c then 0.50
        else 1.0
      else if cm.isLowCardinality c then 0.55
      else 1.0
  | .strPred sp (.col l p c) (.lit _) =>
    if l != lvl then 1.0
    else match lookup p with
    | none => 1.0
    | some cm =>
      match sp with
      | .startsWith =>
        if cm.hasIndexOn c [.fst, .inverted, .btree] || cm.hasLeadingSortKey c then 0.15
        else if cm.hasIndexOn c [.ngramBloom] then 0.30
        else 1.0
      | .contains | .endsWith =>
        if cm.hasIndexOn c [.ngramBloom, .inverted, .fst] then 0.25
        else 1.0
  | .isNull (.col l p c) | .isNotNull (.col l p c) =>
    if l != lvl then 1.0
    else match lookup p with
    | none => 1.0
    | some cm =>
      if cm.hasIndexOn c [.zoneMap, .bitmap, .inverted] || cm.isLowCardinality c then 0.20
      else 1.0
  | _ => 1.0

/-- Whether two tables in `m` are shard-colocated on equi-join keys `(lCols, rCols)`,
eliminating network shuffle cost (`col.colocated-shard`). -/
def isColocatedJoin (m : Mapping) (lTbl rTbl : String) (lCols rCols : List String) : Bool :=
  match tableColumnarMeta? m lTbl, tableColumnarMeta? m rTbl with
  | some a, some b => a.isColocatedWith b lCols rCols
  | _, _ => false

/-- Whether `GROUP BY groupCols` on `tbl` can execute locally per shard without a shuffle. -/
def isColocatedGroupBy (m : Mapping) (tbl : String) (groupCols : List String) : Bool :=
  match tableColumnarMeta? m tbl with
  | some cm => !cm.shardKey.isEmpty && cm.shardKey.all groupCols.contains
  | none => false

/-- Index- and columnar-aware effective scan cost of reading table `tbl` with single-table
predicates `preds` (at `lvl = 0, pos = 0`). Combines cardinality selectivity with BKD/inverted/
sort-key/Bloom/zone-map pruning factors from `Mapping.ColumnarMeta`. -/
def tableAccessCost (s : Statistics) (m : Mapping) (tbl : String) (preds : List Expr) : Float :=
  let baseRows :=
    match (s.table? tbl).bind (·.rows) with
    | some n => n.toFloat
    | none =>
      match (m.tables.find? (·.name == tbl)).bind (fun t => t.stream.bind (·.estimatedRows)) with
      | some n => n.toFloat
      | none => 1000.0
  let sc : Scope := ⟨s, 0, [some tbl]⟩
  let tables := [some tbl]
  let factor := preds.foldl (fun acc e =>
    let sel := sc.selectivity e
    let idx := columnarPredicateFactor m 0 tables e
    acc * min 1.0 (max 0.01 (sel * idx))) 1.0
  baseRows * factor

/-- Cost-based choice between a correlated subquery plan (probed `outerRows` times with
per-probe cost `innerProbeCost`) and an unnested join/group plan (`unnestedCost`), wired to
`chooseUnnestPlan` (`subq.cost-based-unnest`). -/
def chooseUnnestByCost {α : Type} (outerRows innerProbeCost unnestedCost : Float)
    (correlatedPlan unnestedPlan : α) : α :=
  let corrCost := (outerRows * innerProbeCost).toUInt64.toNat
  let unnCost := unnestedCost.toUInt64.toNat
  (chooseUnnestPlan (fun p => p.2) (correlatedPlan, corrCost) (unnestedPlan, unnCost)).1

/-- Statistics- and columnar-index-aware predicate score (`0..1000`, lower runs first) for
`WHERE` conjunct reordering (`pred.reorder`) and `PREWHERE` staging. Predicates backed by
BKD, inverted, sort-key prefix, Bloom, bitmap, FST, or `LowCardinality` dictionary indexes
receive a proportional cost discount so index-prunable filters execute first. -/
def predScoreChoice (s : Statistics) (m : Mapping) (lvl : Nat) (froms : List From) (e : Expr) : Nat :=
  if e.hasSubquery then 900
  else
    let tables := fromTables froms
    let sc : Scope := ⟨s, lvl, tables⟩
    let sel := min 1.0 (max 0.0 (sc.selectivity e))
    let idxFactor := columnarPredicateFactor m lvl tables e
    ((sel * idxFactor) * 1000.0).toUInt64.toNat

/-- Join ordering that incorporates `Mapping.ColumnarMeta` index/sort-key access discounts and
shard-colocation bonuses when choosing join anchors and join order. -/
def joinChoiceWithMapping (s : Statistics) (m : Mapping) (site : JoinSite) : List Nat :=
  let n := site.tables.length
  let identity := List.range n
  let tables := site.tables.map some
  let sc : Scope := ⟨s, site.lvl, tables⟩
  match (List.range n).mapM sc.rows? with
  | none => identity
  | some baseRows =>
    -- Scale each table's effective initial scan cost by its best single-table index/columnar factor.
    let flat := site.filter.flatMap flattenAnd
    let adjRows := (List.range n).map fun i =>
      let r := baseRows.getD i 1.0
      let bestFactor := flat.foldl (fun acc e =>
        match colRefs site.lvl e with
        | some refs =>
          if !refs.isEmpty && refs.all (fun (p, _) => p == i) then
            min acc (columnarPredicateFactor m site.lvl tables e)
          else acc
        | none => acc) 1.0
      max 1.0 (r * bestFactor)
    let conjuncts := flat.filterMap fun e =>
      (colRefs site.lvl e).map fun refs =>
        let sel := sc.selectivity e
        -- Discount equi-joins on shard-colocated tables (no network shuffle).
        let colocBonus := match e with
          | .cmp .eq (.col l₁ p₁ c₁) (.col l₂ p₂ c₂) =>
            if l₁ == site.lvl && l₂ == site.lvl then
              match site.tables[p₁]?, site.tables[p₂]? with
              | some t₁, some t₂ => if isColocatedJoin m t₁ t₂ [c₁] [c₂] then 0.5 else 1.0
              | _, _ => 1.0
            else 1.0
          | _ => 1.0
        (refs.map (·.1), sel * colocBonus)
    if 2 ≤ n && n ≤ 10 then
      dpJoinOrder n adjRows conjuncts
    else
      s.joinChoice site

/-- The plan choice these statistics and mapping support. -/
def planChoice (s : Statistics) (m : Mapping) : PlanChoice :=
  { reach := s.reachChoice m
    magic := s.magicChoice m
    join := s.joinChoiceWithMapping m
    predScore := s.predScoreChoice m }

/-! ## Multiplicity and Selectivity Estimators for Flink Streaming Workloads -/

/-- Estimated row count for `tbl`, preferring `Statistics` and falling back to `StreamMeta.estimatedRows`. -/
def tableRows? (s : Statistics) (m : Mapping) (tbl : String) : Option Float :=
  match (s.table? tbl).bind (·.rows) with
  | some n => some n.toFloat
  | none =>
    match m.tables.find? (·.name == tbl) with
    | some t => (t.stream.bind (·.estimatedRows)).map (·.toFloat)
    | none => none

/-- Estimated `(avgMultiplicity, peakMultiplicity)` for `tbl.col`, using `ColumnStats` first
and falling back to `StreamMeta.distinctValues` / PK uniqueness. -/
def colMultiplicity? (s : Statistics) (m : Mapping) (tbl col : String) : Option (Float × Float) := do
  let rows ← s.tableRows? m tbl
  match (s.table? tbl).bind (·.column? col) with
  | some cs => pure (cs.multiplicity rows)
  | none =>
    match m.tables.find? (·.name == tbl) with
    | some t =>
      let sm := t.stream.getD {}
      if sm.primaryKey == [col] then pure (1.0, 1.0)
      else
        match sm.distinctValues.find? (·.1 == col) with
        | some (_, ndv) =>
          let avg := if ndv == 0 then 0.0 else max 1.0 (rows / ndv.toFloat)
          pure (avg, avg)
        | none => none
    | none => none

/-- Combined selectivity (`0.0..1.0`) of single-table predicates `preds` on `tbl` (at `lvl = 0, pos = 0`). -/
def filterSelectivity (s : Statistics) (tbl : String) (preds : List Expr) : Float :=
  if preds.isEmpty then 1.0
  else
    let sc : Cost.Scope := { stats := s, lvl := 0, tables := [some tbl] }
    let sel := preds.foldl (fun acc e => acc * sc.selectivity e) 1.0
    min 1.0 (max 0.0 sel)

/-- Estimated `(outputRows, leftUpdateFanout, rightUpdateFanout)` for an equi-join
`lTbl.lCol = rTbl.rCol`:
- `leftUpdateFanout`: avg matching right rows per left key (amplification when left updates)
- `rightUpdateFanout`: avg matching left rows per right key (amplification when right updates). -/
def joinCardinality? (s : Statistics) (m : Mapping)
    (lTbl rTbl lCol rCol : String) : Option (Float × Float × Float) := do
  let lRows ← s.tableRows? m lTbl
  let rRows ← s.tableRows? m rTbl
  let (lAvg, _) := (s.colMultiplicity? m lTbl lCol).getD (1.0, 1.0)
  let (rAvg, _) := (s.colMultiplicity? m rTbl rCol).getD (1.0, 1.0)
  -- Distinct keys on each side = rows / avgMultiplicity.
  let lNdv := max 1.0 (lRows / max 1.0 lAvg)
  let rNdv := max 1.0 (rRows / max 1.0 rAvg)
  let matchedKeys := min lNdv rNdv
  let outRows := matchedKeys * lAvg * rAvg
  pure (outRows, rAvg, lAvg)

/-- Estimated `(outputGroups, reductionRatio)` for `GROUP BY groupCols` on `tbl` after a filter
of selectivity `filterSel`. `reductionRatio = inputRows / outputGroups` (higher = better compression). -/
def groupCardinality? (s : Statistics) (m : Mapping)
    (tbl : String) (groupCols : List String) (filterSel : Float := 1.0) : Option (Float × Float) := do
  let baseRows ← s.tableRows? m tbl
  let inRows := max 1.0 (baseRows * min 1.0 (max 0.0 filterSel))
  if groupCols.isEmpty then
    pure (1.0, inRows)
  else
    let prodNdv : Float := groupCols.foldl (fun acc c =>
      let ndv :=
        match (s.table? tbl).bind (·.column? c) |>.bind (·.distinct) with
        | some d => max 1.0 d.toFloat
        | none =>
          match (m.tables.find? (·.name == tbl)).bind (fun t =>
            (t.stream.getD {}).distinctValues.find? (·.1 == c)) with
          | some (_, d) => max 1.0 d.toFloat
          | none => max 1.0 (inRows / 10.0)
      acc * ndv) 1.0
    let outGroups := min inRows (max 1.0 prodNdv)
    pure (outGroups, inRows / outGroups)

end Statistics

end CypherLean
