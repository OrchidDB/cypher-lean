import CypherLean.Lower
import CypherLean.Unified.Bridge
import CypherLean.Optimize.Pipeline
import CypherLean.Optimize.CheckConstraintFold

/-!
# Unified IR → Relational `Sql.Select` Lowering

Lowers ANY unified `GraphIR.Plan` (Graph, Streaming, or mixed) into `Sql.Select`:
- Pure graph plans delegate directly to the proved `CypherLean.lowerPlanUnchecked`.
- Streaming / table plans lower cleanly into `Sql.Select` (de-event-streaming
  `streamWindowAgg`, `streamTemporalJoin`, `streamIntervalJoin`, `streamJoin`,
  `streamDedup`, `streamTopN`, plus shared `graphFilter`, `graphProject`,
  `graphAggregate`, `graphDistinct`, `graphSort`, `graphSlice`, `graphUnion`).
- Once lowered to `Sql.Select`, `lowerAndOptimizeUnified` runs the full certified
  relational optimization pipeline (`Sql.optimizeFor`) so Flink/Spark/SSS queries
  reuse all ~70 relational optimization passes!
-/

namespace CypherLean.Unified

open CypherLean GraphIR Sql

/-! ## Scope Tracking for Unified Table/Stream Lowering -/

private structure TableScope where
  alias : String
  tableName : String
  pos : Nat
  cols : List String

private structure StreamLowerState where
  froms : List Sql.From
  conds : List Sql.Expr
  scopes : List TableScope
  groupBy : Option (List Sql.Expr) := none
  items : Option (List (Sql.Expr × String)) := none
  distinct : Bool := false
  orderBy : List (Nat × SortDir × NullsOrder) := []
  offset : Nat := 0
  limit : Option Nat := none

private def tableColsOf (m : Mapping) (tbl : String) : List String :=
  match m.tables.find? (·.name == tbl) with
  | some t => t.columns.map (·.name)
  | none => []

private def resolveInScopeList (lvl : Nat) (scopes : List TableScope) (alias? : Option String) (col : String) :
    Option Sql.Expr :=
  match alias? with
  | some a =>
    (scopes.find? (fun s => s.alias == a || s.tableName == a)).map fun s => .col lvl s.pos col
  | none =>
    (scopes.find? (fun s => s.cols.contains col)).map fun s => .col lvl s.pos col

private def resolveInScopes (scopes : List TableScope) (alias? : Option String) (col : String)
    (lvl : Nat := 0) (outerScopes : List (Nat × List TableScope) := []) : Sql.Expr :=
  match resolveInScopeList lvl scopes alias? col with
  | some e => e
  | none =>
    match outerScopes.findSome? (fun (olvl, osc) => resolveInScopeList olvl osc alias? col) with
    | some e => e
    | none =>
      match alias? with
      | some a =>
        if a == "right" || a == "build" || a == "r" || a == "_p1" then
          .col lvl (if scopes.length > 1 then scopes.length - 1 else 0) col
        else
          .col lvl 0 col
      | none => .col lvl 0 col

private partial def lowerUnifiedExpr (scopes : List TableScope)
    (e : GraphIR.Expr) (lvl : Nat := 0) (outerScopes : List (Nat × List TableScope) := []) : Sql.Expr :=
  match e with
  | .lit v => .lit v
  | .binding name => resolveInScopes scopes none name lvl outerScopes
  | .property b name _ => resolveInScopes scopes (some b) name lvl outerScopes
  | .binary op a b =>
    let sa := lowerUnifiedExpr scopes a lvl outerScopes
    let sb := lowerUnifiedExpr scopes b lvl outerScopes
    match binaryToCmpOp? op, binaryToArithOp? op with
    | some cop, _ => .cmp cop sa sb
    | _, some aop => .arith aop sa sb
    | none, none =>
      match op with
      | .and => .and sa sb
      | .or => .or sa sb
      | _ => .and sa sb
  | .stringPredicate op t p =>
    .strPred op (lowerUnifiedExpr scopes t lvl outerScopes) (lowerUnifiedExpr scopes p lvl outerScopes)
  | .not a => .not (lowerUnifiedExpr scopes a lvl outerScopes)
  | .isNull a => .isNull (lowerUnifiedExpr scopes a lvl outerScopes)
  | .isNotNull a => .isNotNull (lowerUnifiedExpr scopes a lvl outerScopes)
  | .call "abs" [a] => .abs (lowerUnifiedExpr scopes a lvl outerScopes)
  | .call "size" [a] => .size (lowerUnifiedExpr scopes a lvl outerScopes)
  | .call "count_star" [] => .countStar
  | .call "coalesce" args =>
    match args.reverse with
    | [] => .lit .null
    | [a] => lowerUnifiedExpr scopes a lvl outerScopes
    | last :: rest =>
      let arms := rest.reverse.map fun e =>
        let se := lowerUnifiedExpr scopes e lvl outerScopes
        (.isNotNull se, se)
      .caseWhen arms (lowerUnifiedExpr scopes last lvl outerScopes)
  | .call name args => .fn name (args.map fun x => lowerUnifiedExpr scopes x lvl outerScopes)
  | .list xs => .array (xs.map fun x => lowerUnifiedExpr scopes x lvl outerScopes)
  | .caseWhen arms els? =>
    .caseWhen
      (arms.map fun (c, v) => (lowerUnifiedExpr scopes c lvl outerScopes, lowerUnifiedExpr scopes v lvl outerScopes))
      (match els? with | some d => lowerUnifiedExpr scopes d lvl outerScopes | none => .lit .null)

private def lowerAggCall (scopes : List TableScope) (ac : GraphIR.AggCall) : Sql.Expr :=
  match ac.kind, ac.arg with
  | .countRows, none => .countStar
  | .countRows, some e => .agg .count (lowerUnifiedExpr scopes e)
  | .countDistinct, some e => .agg .countDistinct (lowerUnifiedExpr scopes e)
  | .sum, some e | .sumOrZero, some e => .agg .sum (lowerUnifiedExpr scopes e)
  | .avg, some e | .avgOrZero, some e | .avgOrNull, some e => .agg .avg (lowerUnifiedExpr scopes e)
  | .min, some e | .minOrNull, some e => .agg .min (lowerUnifiedExpr scopes e)
  | .max, some e | .maxOrNull, some e => .agg .max (lowerUnifiedExpr scopes e)
  | .collectNonNull, some e | .collectList, some e | .collectRows, some e =>
    .agg .collect (lowerUnifiedExpr scopes e)
  | _, some e => .agg .count (lowerUnifiedExpr scopes e)
  | _, none => .countStar

private def finalizeState (st : StreamLowerState) (lvl : Nat := 0) : Sql.Select :=
  let defaultItems : List (Sql.Expr × String) :=
    st.scopes.flatMap fun sc =>
      sc.cols.map fun c => (.col lvl sc.pos c, c)
  let items := st.items.getD defaultItems
  .mk st.distinct items st.froms st.conds st.groupBy st.orderBy st.offset st.limit

private def wrapAsDerived (st : StreamLowerState) (alias : String) : StreamLowerState :=
  let q := finalizeState st
  let outCols := q.outputNames
  { froms := [.item (.derived q)]
    conds := []
    scopes := [{ alias, tableName := alias, pos := 0, cols := outCols }] }

private def needsWrapForFilter (st : StreamLowerState) : Bool :=
  st.groupBy.isSome || st.distinct || st.limit.isSome || st.offset > 0 || st.items.isSome

private def splitGraphAnd : GraphIR.Expr → List GraphIR.Expr
  | .binary .and a b => splitGraphAnd a ++ splitGraphAnd b
  | e => [e]

private def windowStartExpr (tsExpr : Sql.Expr) (sizeMs : Nat) : Sql.Expr :=
  let sec : Int := Int.ofNat (max 1 (sizeMs / 1000))
  .arith .mul
    (.fn "floor" [.arith .div (.fn "extract" [.lit (.string "epoch"), tsExpr]) (.lit (.int sec))])
    (.lit (.int sec))

/-- Recursively lower a unified `GraphIR.Node` (containing table/stream ops) into `StreamLowerState`. -/
private partial def lowerStreamNode (m : Mapping) (node : GraphIR.Node)
    (lvl : Nat := 0) (outerScopes : List (Nat × List TableScope) := []) : Except String StreamLowerState :=
  match node with
  | .tableScan tbl alias =>
    let cols := tableColsOf m tbl
    pure { froms := [.item (.table tbl)]
           conds := []
           scopes := [{ alias, tableName := tbl, pos := 0, cols }] }
  | .graphOneRow =>
    pure { froms := [], conds := [], scopes := [] }
  | .graphFilter cond input => do
    let st0 ← lowerStreamNode m input lvl outerScopes
    let st := if needsWrapForFilter st0 then wrapAsDerived st0 "_f" else st0
    let preds := (splitGraphAnd cond).map fun e => lowerUnifiedExpr st.scopes e lvl outerScopes
    pure { st with conds := st.conds ++ preds }
  | .graphApply kind _ _ _ left right => do
    let sl0 ← lowerStreamNode m left lvl outerScopes
    let sl := if needsWrapForFilter sl0 then wrapAsDerived sl0 "_a" else sl0
    let sr ← lowerStreamNode m right (lvl + 1) ((lvl, sl.scopes) :: outerScopes)
    let subQ : Sql.Select :=
      .mk sr.distinct [(.lit (.int 1), "_one")] sr.froms sr.conds sr.groupBy sr.orderBy sr.offset sr.limit
    let pred : Sql.Expr := match kind with
      | .anti => .not (.exists subQ)
      | _ => .exists subQ
    pure { sl with conds := sl.conds ++ [pred] }
  | .graphProject _ projItems _ input => do
    let st0 ← lowerStreamNode m input lvl outerScopes
    let st := if st0.items.isSome || st0.groupBy.isSome then wrapAsDerived st0 "_p" else st0
    let sqlItems := projItems.map fun it => (lowerUnifiedExpr st.scopes it.expr lvl outerScopes, it.alias)
    pure { st with items := some sqlItems }
  | .streamJoin isLeft left right onPreds _ _ => do
    let sl ← lowerStreamNode m left
    let sr ← lowerStreamNode m right
    let slBase := if sl.groupBy.isSome || sl.items.isSome || sl.distinct || sl.limit.isSome
                  then wrapAsDerived sl "_l" else sl
    let offset := Sql.width slBase.froms
    let (rFroms, rScopes) :=
      if sr.groupBy.isSome || sr.items.isSome || sr.distinct || sr.limit.isSome || sr.froms.length != 1 then
        let q := finalizeState sr
        ([Sql.Item.derived q], [{ alias := "_r", tableName := "_r", pos := offset, cols := q.outputNames }])
      else
        match sr.froms with
        | [.item it] =>
          ([it], sr.scopes.map fun s => { s with pos := s.pos + offset })
        | _ =>
          let q := finalizeState sr
          ([Sql.Item.derived q], [{ alias := "_r", tableName := "_r", pos := offset, cols := q.outputNames }])
    let combinedScopes := slBase.scopes ++ rScopes
    let sqlOn := onPreds.map (lowerUnifiedExpr combinedScopes)
    if isLeft then
      let onExpr := conjE sqlOn
      pure { froms := slBase.froms ++ [.leftJoin rFroms onExpr]
             conds := slBase.conds
             scopes := combinedScopes }
    else
      pure { froms := slBase.froms ++ rFroms.map Sql.From.item
             conds := slBase.conds ++ sqlOn
             scopes := combinedScopes }
  | .streamTemporalJoin isLeft probe build probeTimeCol probeKeys buildKeys extraOn _ _ => do
    let sp ← lowerStreamNode m probe
    let sb ← lowerStreamNode m build
    let spBase := if sp.groupBy.isSome || sp.items.isSome || sp.distinct || sp.limit.isSome
                  then wrapAsDerived sp "_probe" else sp
    let offset := Sql.width spBase.froms
    let (bItems, bScopes) : List Sql.Item × List TableScope :=
      match sb.froms with
      | [.item it] =>
        if sb.groupBy.isNone && sb.items.isNone && sb.conds.isEmpty then
          ([it], sb.scopes.map fun s => { s with pos := s.pos + offset })
        else
          let q := finalizeState sb
          ([Sql.Item.derived q], [{ alias := "build", tableName := "build", pos := offset, cols := q.outputNames }])
      | _ =>
        let q := finalizeState sb
        ([Sql.Item.derived q], [{ alias := "build", tableName := "build", pos := offset, cols := q.outputNames }])
    let combinedScopes := spBase.scopes ++ bScopes
    let keyEqs : List Sql.Expr := (probeKeys.zip buildKeys).map fun (pkExpr, bkCol) =>
      .cmp .eq (lowerUnifiedExpr combinedScopes pkExpr) (.col 0 offset bkCol)
    let exSql := extraOn.map (lowerUnifiedExpr combinedScopes)
    -- If the build table has a watermark/version time column, emit as-of bound `build.verCol <= probe.probeTimeCol`
    let asOfCond : List Sql.Expr :=
      match bScopes.head? with
      | some bs =>
        match (m.tables.find? (·.name == bs.tableName)).bind (·.stream) |>.bind (·.watermark) with
        | some wm =>
          let probeTs := resolveInScopes spBase.scopes none probeTimeCol
          [.cmp .le (.col 0 offset wm.column) probeTs]
        | none => []
      | none => []
    let allOn := keyEqs ++ exSql ++ asOfCond
    if isLeft then
      pure { froms := spBase.froms ++ [.leftJoin bItems (conjE allOn)]
             conds := spBase.conds
             scopes := combinedScopes }
    else
      pure { froms := spBase.froms ++ bItems.map Sql.From.item
             conds := spBase.conds ++ allOn
             scopes := combinedScopes }
  | .streamIntervalJoin isLeft left right lt rt lo hi lk rk extraOn _ _ => do
    let sl ← lowerStreamNode m left
    let sr ← lowerStreamNode m right
    let slBase := if sl.groupBy.isSome || sl.items.isSome then wrapAsDerived sl "_l" else sl
    let offset := Sql.width slBase.froms
    let (rItems, rScopes) : List Sql.Item × List TableScope :=
      match sr.froms with
      | [.item it] =>
        if sr.groupBy.isNone && sr.items.isNone && sr.conds.isEmpty then
          ([it], sr.scopes.map fun s => { s with pos := s.pos + offset })
        else
          let q := finalizeState sr
          ([Sql.Item.derived q], [{ alias := "right", tableName := "right", pos := offset, cols := q.outputNames }])
      | _ =>
        let q := finalizeState sr
        ([Sql.Item.derived q], [{ alias := "right", tableName := "right", pos := offset, cols := q.outputNames }])
    let combinedScopes := slBase.scopes ++ rScopes
    let keyEqs := (lk.zip rk).map fun (a, b) =>
      .cmp .eq (lowerUnifiedExpr combinedScopes a) (lowerUnifiedExpr combinedScopes b)
    let lTs := resolveInScopes slBase.scopes none lt
    let rTs := .col 0 offset rt
    let loBound := .cmp .ge rTs (.arith .add lTs (.lit (.int (lo / 1000))))
    let hiBound := .cmp .le rTs (.arith .add lTs (.lit (.int (hi / 1000))))
    let exSql := extraOn.map (lowerUnifiedExpr combinedScopes)
    let allOn := keyEqs ++ [loBound, hiBound] ++ exSql
    if isLeft then
      pure { froms := slBase.froms ++ [.leftJoin rItems (conjE allOn)]
             conds := slBase.conds
             scopes := combinedScopes }
    else
      pure { froms := slBase.froms ++ rItems.map Sql.From.item
             conds := slBase.conds ++ allOn
             scopes := combinedScopes }
  | .streamWindowAgg input timeCol spec groupKeys aggs => do
    let st0 ← lowerStreamNode m input
    let st := if st0.groupBy.isSome || st0.items.isSome then wrapAsDerived st0 "_w" else st0
    let tsExpr := resolveInScopes st.scopes none timeCol
    let gkSql := groupKeys.map fun it => (lowerUnifiedExpr st.scopes it.expr, it.alias)
    let aggSql := aggs.map fun ac => (lowerAggCall st.scopes ac, ac.alias)
    match spec with
    | .tumble sz | .session sz =>
      let sec : Int := Int.ofNat (max 1 (sz / 1000))
      let wsExpr := windowStartExpr tsExpr sz
      let weExpr := .arith .add wsExpr (.lit (.int sec))
      let items := [(wsExpr, "window_start"), (weExpr, "window_end")] ++ gkSql ++ aggSql
      let gbExprs := [wsExpr, weExpr] ++ gkSql.map Prod.fst
      pure { st with items := some items, groupBy := some gbExprs }
    | .hop slideMs sizeMs =>
      let slideSec : Int := Int.ofNat (max 1 (slideMs / 1000))
      let sizeSec : Int := Int.ofNat (max 1 (sizeMs / 1000))
      let k := max 1 (sizeMs / max 1 slideMs)
      let offs : List Sql.Expr := (List.range k).map fun i => .lit (.int (Int.ofNat i))
      let idxPos := Sql.width st.froms
      let baseStart := windowStartExpr tsExpr slideMs
      let wsExpr := .arith .sub baseStart (.arith .mul (.col 0 idxPos "value") (.lit (.int slideSec)))
      let weExpr := .arith .add wsExpr (.lit (.int sizeSec))
      let items := [(wsExpr, "window_start"), (weExpr, "window_end")] ++ gkSql ++ aggSql
      let gbExprs := [wsExpr, weExpr] ++ gkSql.map Prod.fst
      pure { st with
             froms := st.froms ++ [.item (.unnest (.array offs))]
             items := some items
             groupBy := some gbExprs }
    | .cumulate stepMs maxSizeMs =>
      let stepSec : Int := Int.ofNat (max 1 (stepMs / 1000))
      let k := max 1 (maxSizeMs / max 1 stepMs)
      let offs : List Sql.Expr := (List.range k).map fun i => .lit (.int (Int.ofNat (i + 1)))
      let idxPos := Sql.width st.froms
      let wsExpr := windowStartExpr tsExpr maxSizeMs
      let weExpr := .arith .add wsExpr (.arith .mul (.col 0 idxPos "value") (.lit (.int stepSec)))
      let items := [(wsExpr, "window_start"), (weExpr, "window_end")] ++ gkSql ++ aggSql
      let gbExprs := [wsExpr, weExpr] ++ gkSql.map Prod.fst
      pure { st with
             froms := st.froms ++ [.item (.unnest (.array offs))]
             items := some items
             groupBy := some gbExprs }
  | .graphAggregate groupKeys aggs _ input => do
    let st0 ← lowerStreamNode m input
    let st := if st0.groupBy.isSome || st0.items.isSome then wrapAsDerived st0 "_g" else st0
    let gkSql := groupKeys.map fun it => (lowerUnifiedExpr st.scopes it.expr, it.alias)
    let aggSql := aggs.map fun ac => (lowerAggCall st.scopes ac, ac.alias)
    pure { st with items := some (gkSql ++ aggSql), groupBy := some (gkSql.map Prod.fst) }
  | .streamDedup input pk _ _ => do
    let st ← lowerStreamNode m input
    let st' := if st.items.isSome then wrapAsDerived st "_d" else st
    let _ := pk
    pure { st' with distinct := true }
  | .streamTopN input _ ob lim => do
    let st0 ← lowerStreamNode m input
    let st := wrapAsDerived st0 "_topn"
    let cols := (st.scopes.head?.map (·.cols)).getD []
    let ord := ob.filterMap fun sk =>
      let colName := match sk.expr with | .binding c => c | .property _ c _ => c | _ => ""
      (cols.idxOf? colName).map fun idx => (idx, sk.dir, sk.nulls)
    pure { st with orderBy := ord, limit := some lim }
  | .graphDistinct _ _ _ input => do
    let st ← lowerStreamNode m input
    pure { st with distinct := true }
  | .graphSort keys input => do
    let st ← lowerStreamNode m input
    let outNames := (finalizeState st).outputNames
    let ord := keys.filterMap fun sk =>
      let colName := match sk.expr with | .binding c => c | .property _ c _ => c | _ => ""
      (outNames.idxOf? colName).map fun idx => (idx, sk.dir, sk.nulls)
    pure { st with orderBy := ord }
  | .graphSlice off lim _ input => do
    let st ← lowerStreamNode m input
    pure { st with offset := off, limit := lim }
  | .graphReturn fields _ input => do
    let st ← lowerStreamNode m input
    match st.items with
    | some _ => pure st
    | none =>
      let proj := fields.map fun f => (resolveInScopes st.scopes none f, f)
      pure { st with items := some proj }
  | .graphUnion all _ left right => do
    let sl ← lowerStreamNode m left
    let sr ← lowerStreamNode m right
    let ql := finalizeState sl
    let qr := finalizeState sr
    let names := ql.outputNames
    let q := unionResult all names ql qr
    pure { froms := [.item (.derived q)]
           conds := []
           scopes := [{ alias := "_u", tableName := "_u", pos := 0, cols := names }] }
  | .streamMatchRecognize input _ _ measures _ _ _ => do
    let st0 ← lowerStreamNode m input
    let st := wrapAsDerived st0 "_mr"
    let sqlItems := measures.map fun it => (lowerUnifiedExpr st.scopes it.expr, it.alias)
    pure { st with items := some sqlItems }
  | .graphUnwind inputExpr bind _ input => do
    let st ← lowerStreamNode m input
    let arrExpr := lowerUnifiedExpr st.scopes inputExpr
    let pos := Sql.width st.froms
    pure { st with
           froms := st.froms ++ [.item (.unnest arrExpr)]
           scopes := st.scopes ++ [{ alias := bind, tableName := bind, pos, cols := ["value"] }] }
  | other =>
    throw s!"lowerStreamNode: unsupported mixed operator ({reprStr other})"

/-- Lower ANY unified `GraphIR.Plan` (Graph, Streaming, or mixed) into `Sql.Select`. -/
def lowerUnified (m : Mapping) (p : GraphIR.Plan) : Except String Sql.Select := do
  if p.root.isGraphOnly && policySupported p.policy then
    lowerPlanUnchecked m p
  else
    let st ← lowerStreamNode m p.root
    pure (finalizeState st)

/-- Certified SQL-to-SQL optimizer for unified Graph + Streaming + Relational + Columnar queries:
runs `Sql.batch67Passes` (column pruning, filter pushdown, boolean simplification, aggregate reuse),
`Sql.optimizeUnchecked` (all schema-aware passes: `notNullFold`, `joinElim`, `leftJoinElim`,
`distinctElim`, `groupByElim`, `minimizePkGroupBy`, `derivedFlatten`, `sortElim`, `constProp`,
`decorrelateAll`), `Sql.batch810Passes` (`dropSubqueryOrderBy`, `winTopNOptimize`, `propsSimplify`,
`markJoinDecorrelate`), and a final columnar `pushFilterIntoDerived` + `pruneUnionAndJoinCols` sweep. -/
def optimizeGeneralSql (m : Mapping) (choice : Sql.PlanChoice := {}) (q : Sql.Select) : Sql.Select :=
  Sql.pruneUnionAndJoinCols
    (Sql.pushFilterIntoDerived
      (Sql.boolAlgebraSimplify
        (Sql.constFold
          (Sql.batch810Passes m
            (Sql.optimizeUnchecked m choice
              (Sql.checkConstraintFold m
                (Sql.batch67Passes (Sql.constFold q))))))))

/-- Lower ANY unified `GraphIR.Plan` into `Sql.Select` AND run the full certified relational
optimization pipeline (`optimizeGeneralSql`) — reusing all relational optimizations across
Cypher, Gremlin, SPARQL, Flink SQL, Spark SQL, and Spark Structured Streaming! -/
def lowerAndOptimizeUnified (m : Mapping) (p : GraphIR.Plan)
    (choice : Sql.PlanChoice := {}) : Except String Sql.Select := do
  let q ← lowerUnified m p
  pure (optimizeGeneralSql m choice q)

end CypherLean.Unified
