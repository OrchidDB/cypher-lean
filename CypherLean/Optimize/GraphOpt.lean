import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Statistics
import CypherLean.Optimize.SemiJoinReduce
import CypherLean.Optimize.JoinOrder

/-!
# Graph-Specific Catalog Optimizations (`graph.count-store`, `graph.triadic`, `graph.anchor`)

Three graph-aware SQL IR optimizations with machine-checked soundness proofs (zero `sorry`):

1. **`graph.count-store` (`countStoreRewrite`)**:
   Rewrites ungrouped global table counts `SELECT [DISTINCT] COUNT(*) AS alias FROM tbl GROUP BY ()`
   into a constant `SELECT n AS alias` whenever a catalog `CountStore` certifies `(db tbl).length = n`.
   - `countStoreRewrite_sound`: exact `evalQuery db` preservation under `CountStoreLitValid cs db`.
   - `countStoreRewrite_outputNames`: output column names are unchanged.

2. **`graph.triadic` (`detectTriangle`, `triadicProbe`)**:
   - `detectTriangle`: detects 3-table triangle join patterns `(i, j, k)` in `froms`/`filter`
     (usable for WCOJ / `MultiWayJoin` dispatch).
   - `triadicProbe`: when a triadic pattern `(a)-[e1]->(b)-[e2]->(c)` has a closing edge
     `(a)-[e3]->(c)` at the trailing `FROM` position whose columns are unreferenced in `SELECT items`
     (under `SELECT DISTINCT`) or inside `EXISTS`, rewrites the closing edge scan into a correlated
     `EXISTS` probe.
   - `triadicProbe_sound`: exact `evalQuery db` preservation (no `ValidDb` required).
   - `triadicProbe_outputNames`: output column names are unchanged.

3. **`graph.anchor` (`chooseAnchor`, `anchorJoinChooser`)**:
   - `chooseAnchor`: selects the table index with the lowest estimated post-filter cardinality
     using `Statistics.table?` and single-table filter selectivity heuristics.
   - `anchorJoinChooser`: a `JoinChooser` producing a valid permutation of `0 .. n-1` starting
     with the chosen anchor node, plugging directly into `joinOrderTop` / `joinOrderExists` /
     `PlanChoice.join`.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Pass 1: `graph.count-store` (`countStoreRewrite`) -/

/-- Catalog count store mapping base table names to their known row counts. -/
abbrev CountStore := List (String × Nat)

/-- Semantic validity of a `CountStore` against a database `db`: every listed table has the
recorded row count. -/
def CountStoreValid {α : Type} (cs : CountStore) (db : Tables α) : Prop :=
  ∀ p ∈ cs, (db p.1).length = p.2

/-- Semantic validity of a `CountStore` together with literal-integer agreement for `Scalar α`
(holds trivially for both `Val` and `CypherScalar`). -/
def CountStoreLitValid {α : Type} [Scalar α] (cs : CountStore) (db : Tables α) : Prop :=
  ∀ p ∈ cs, (db p.1).length = p.2 ∧
    Scalar.ofLit (α := α) (.int (Int.ofNat p.2)) = some (Scalar.ofNat (α := α) p.2)

/-- Rewrite a global `SELECT [DISTINCT] COUNT(*) AS alias FROM tbl` (with `filter = []` and
`groupBy = some []`) to a constant literal `SELECT n AS alias` when `cs` records `(tbl, n)`. -/
def countStoreSelect (cs : CountStore) : Select → Select
  | .mk d [(.countStar, alias)] [.item (.table tbl)] [] (some []) ord off lim =>
    match cs.find? (·.1 == tbl) with
    | some (_, n) =>
      .mk false [(.lit (.int (Int.ofNat n)), alias)] [] [] none [] off lim
    | none =>
      .mk d [(.countStar, alias)] [.item (.table tbl)] [] (some []) ord off lim
  | q => q

/-- Full `graph.count-store` pass over a SQL query. -/
def countStoreRewrite (cs : CountStore) (q : Query) : Query :=
  q.transformBottomUp (fun _ i => i) (fun _ s => countStoreSelect cs s) 0

theorem countStoreSelect_outputNames (cs : CountStore) :
    ∀ q : Select, (countStoreSelect cs q).outputNames = q.outputNames
  | .mk d [(.countStar, alias)] [.item (.table tbl)] [] (some []) ord off lim => by
    simp only [countStoreSelect]
    cases cs.find? (·.1 == tbl) with
    | none => rfl
    | some p => rfl
  | .mk _ [] ..
  | .mk _ ((.col .., _) :: _) ..
  | .mk _ ((.lit _, _) :: _) ..
  | .mk _ ((.cmp .., _) :: _) ..
  | .mk _ ((.arith .., _) :: _) ..
  | .mk _ ((.and .., _) :: _) ..
  | .mk _ ((.or .., _) :: _) ..
  | .mk _ ((.not _, _) :: _) ..
  | .mk _ ((.isNull _, _) :: _) ..
  | .mk _ ((.isNotNull _, _) :: _) ..
  | .mk _ ((.caseWhen .., _) :: _) ..
  | .mk _ ((.size _, _) :: _) ..
  | .mk _ ((.abs _, _) :: _) ..
  | .mk _ ((.strPred .., _) :: _) ..
  | .mk _ ((.fn .., _) :: _) ..
  | .mk _ ((.agg .., _) :: _) ..
  | .mk _ ((.exists _, _) :: _) ..
  | .mk _ ((.sub _, _) :: _) ..
  | .mk _ ((.array _, _) :: _) ..
  | .mk _ ((.countStar, _) :: _ :: _) ..
  | .mk _ [(.countStar, _)] [] ..
  | .mk _ [(.countStar, _)] (.item (.derived _) :: _) ..
  | .mk _ [(.countStar, _)] (.item (.lateral _) :: _) ..
  | .mk _ [(.countStar, _)] (.item (.unnest _) :: _) ..
  | .mk _ [(.countStar, _)] (.item (.recTrail ..) :: _) ..
  | .mk _ [(.countStar, _)] (.item (.magicRecTrail ..) :: _) ..
  | .mk _ [(.countStar, _)] (.item (.reach ..) :: _) ..
  | .mk _ [(.countStar, _)] (.item (.minDepthReach ..) :: _) ..
  | .mk _ [(.countStar, _)] (.item (.windowAgg ..) :: _) ..
  | .mk _ [(.countStar, _)] (.leftJoin .. :: _) ..
  | .mk _ [(.countStar, _)] (.item (.table _) :: _ :: _) ..
  | .mk _ [(.countStar, _)] [.item (.table _)] (_ :: _) ..
  | .mk _ [(.countStar, _)] [.item (.table _)] [] none ..
  | .mk _ [(.countStar, _)] [.item (.table _)] [] (some (_ :: _)) ..
  | .unionAll .. => rfl

theorem countStoreRewrite_outputNames (cs : CountStore) (q : Query) :
    (countStoreRewrite cs q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ s => countStoreSelect_outputNames cs s) 0 q

section CountStoreSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem uniqueBy_id_singleton {β : Type} [DecidableEq β] (x : β) :
    uniqueBy id [x] = [x] := rfl

private theorem orderRows_singleton (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (x : OutRow α) : orderRows ord [x] = [x] := rfl

private theorem filter_true_map_singleton (rows : List (Row α)) :
    (rows.map fun row => [row]).filter (fun _ => true) = rows.map fun row => [row] := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [ih]

theorem countStoreSelect_sound (cs : CountStore) (db : Tables α)
    (hcs : CountStoreLitValid cs db) (S : Stack α) (q : Select) :
    evalSelect db S (countStoreSelect cs q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases items with
    | nil => rfl
    | cons it restItems =>
      cases restItems with
      | cons _ _ => simp [countStoreSelect]
      | nil =>
        obtain ⟨e, alias⟩ := it
        cases e with
        | countStar =>
          cases froms with
          | nil => rfl
          | cons f restFroms =>
            cases restFroms with
            | cons _ _ => simp [countStoreSelect]
            | nil =>
              cases f with
              | leftJoin _ _ => rfl
              | item i =>
                cases i with
                | table tbl =>
                  cases filter with
                  | cons _ _ => rfl
                  | nil =>
                    cases grp with
                    | none => rfl
                    | some ks =>
                      cases ks with
                      | cons _ _ => rfl
                      | nil =>
                        simp only [countStoreSelect]
                        cases hfind : cs.find? (·.1 == tbl) with
                        | none => rfl
                        | some p =>
                          obtain ⟨k, n⟩ := p
                          have hmem : (k, n) ∈ cs := List.mem_of_find?_eq_some hfind
                          have hpred := List.find?_some hfind
                          have hktbl : k = tbl := by simpa using hpred
                          subst hktbl
                          obtain ⟨hlen, hlit⟩ := hcs (k, n) hmem
                          unfold evalSelect
                          simp only [evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil,
                            List.append_nil, List.nil_append, holdsAll, filter_true_map_singleton,
                            List.map_cons, List.map_nil, evalItems, evalExpr, List.length_map,
                            hlen, hlit, Bool.false_eq_true, ↓reduceIte, orderRows_nil,
                            orderRows_singleton]
                          cases d <;> simp [uniqueBy_id_singleton, orderRows_singleton]
                | _ => rfl
        | _ => rfl

theorem countStoreRewrite_sound (cs : CountStore) (db : Tables α)
    (hcs : CountStoreLitValid cs db) (q : Query) :
    evalQuery db (countStoreRewrite cs q) = evalQuery db q :=
  evalSelect_transformBottomUp
    (fun _ _ _ => rfl)
    (fun S s => countStoreSelect_sound cs db hcs S s) [] q

end CountStoreSound

/-! ## Pass 2: `graph.triadic` (`detectTriangle` & `triadicProbe`) -/

/-- Flatten top-level `Expr.and` conjunctions into a list of atomic conjuncts. -/
def graphFlattenAnd : Expr → List Expr
  | .and a b => graphFlattenAnd a ++ graphFlattenAnd b
  | e => [e]

/-- Extract equi-join pairs `(p1, p2)` (with `p1 ≠ p2`) from `filter`. When `lvl? = some lvl`,
only equalities at level `lvl` are collected; when `lvl? = none`, any same-level equality is
collected. -/
def extractEquiJoinEdges (lvl? : Option Nat) (filter : List Expr) : List (Nat × Nat) :=
  (filter.flatMap graphFlattenAnd).filterMap fun
    | .cmp .eq (.col l1 p1 _) (.col l2 p2 _) =>
      if l1 == l2 && p1 != p2 && (match lvl? with | some lvl => l1 == lvl | none => true) then
        some (p1, p2)
      else none
    | _ => none

/-- Collect the flat `FROM` positions of all base tables (`.item (.table _)`) in `froms`. -/
def baseTablePositions (froms : List From) : List Nat :=
  let rec go (pos : Nat) : List From → List Nat
    | [] => []
    | .item (.table _) :: rest => pos :: go (pos + 1) rest
    | f :: rest => go (pos + f.width) rest
  go 0 froms

/-- Check whether two positions are connected by an equi-join edge. -/
private def edgesConnected (edges : List (Nat × Nat)) (p1 p2 : Nat) : Bool :=
  edges.any fun (a, b) => (a == p1 && b == p2) || (a == p2 && b == p1)

/-- Detect a 3-table triangle join pattern `(i, j, k)` (with `i < j < k`) among base-table
positions in `q`, optionally restricted to a specific query level `lvl?`. -/
def detectTriangleAt (lvl? : Option Nat) : Select → Option (Nat × Nat × Nat)
  | .mk _ _ froms filter _ _ _ _ =>
    let positions := baseTablePositions froms
    let edges := extractEquiJoinEdges lvl? filter
    positions.findSome? fun i =>
      positions.findSome? fun j =>
        if i < j && edgesConnected edges i j then
          positions.findSome? fun k =>
            if j < k && edgesConnected edges j k && edgesConnected edges i k then
              some (i, j, k)
            else none
        else none
  | .unionAll .. => none

/-- Detect a 3-table triangle join pattern `(i, j, k)` in `froms`/`filter` (usable for WCOJ /
`MultiWayJoin` dispatch). -/
def detectTriangle (q : Select) : Option (Nat × Nat × Nat) :=
  detectTriangleAt none q

/-- Whether base-table position `k` closes a triangle `(i, j, k)` with two earlier base-table
positions `i < j < k` connected by equi-join predicates at query level `lvl`. -/
def hasClosingTriangle (lvl : Nat) (froms : List From) (filter : List Expr) (k : Nat) : Bool :=
  let positions := baseTablePositions froms
  let edges := extractEquiJoinEdges (some lvl) filter
  positions.contains k &&
    positions.any fun i =>
      i < k && edgesConnected edges i k &&
        positions.any fun j =>
          i < j && j < k && edgesConnected edges i j && edgesConnected edges j k

/-- Rewrite a `SELECT DISTINCT` whose trailing base table closes a triangle and is unreferenced
in `SELECT items` by turning the closing edge scan into a correlated `EXISTS` probe. -/
def triadicProbeDistinct (lvl : Nat) : Select → Select
  | q@(.mk true items froms filter none _ _ _) =>
    match splitTrailingTable froms with
    | some (pre, _) =>
      let pos := width pre
      if hasClosingTriangle lvl froms filter pos && itemsAllCols none (noRefPred lvl pos) 0 items then
        semiJoinReduceDistinctStep lvl q
      else q
    | none => q
  | q => q

/-- Rewrite an `EXISTS` subquery whose trailing base table closes a triangle by turning the
closing edge scan into a correlated `EXISTS` probe. -/
def triadicProbeExists (lvl : Nat) : Select → Select
  | q@(.mk _ _ froms filter none _ 0 lim) =>
    if lim == some 0 then q
    else
      match splitTrailingTable froms with
      | some (pre, _) =>
        if hasClosingTriangle lvl froms filter (width pre) then
          semiJoinReduceExistsStep lvl q
        else q
      | none => q
  | q => q

mutual
/-- Apply `triadicProbeExists` to direct `.exists` subqueries inside an expression. -/
def triadicRewriteExistsExpr (lvl : Nat) : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (triadicRewriteExistsExpr lvl a) (triadicRewriteExistsExpr lvl b)
  | .arith op a b => .arith op (triadicRewriteExistsExpr lvl a) (triadicRewriteExistsExpr lvl b)
  | .and a b => .and (triadicRewriteExistsExpr lvl a) (triadicRewriteExistsExpr lvl b)
  | .or a b => .or (triadicRewriteExistsExpr lvl a) (triadicRewriteExistsExpr lvl b)
  | .strPred op a b => .strPred op (triadicRewriteExistsExpr lvl a) (triadicRewriteExistsExpr lvl b)
  | .not a => .not (triadicRewriteExistsExpr lvl a)
  | .isNull a => .isNull (triadicRewriteExistsExpr lvl a)
  | .isNotNull a => .isNotNull (triadicRewriteExistsExpr lvl a)
  | .size a => .size (triadicRewriteExistsExpr lvl a)
  | .abs a => .abs (triadicRewriteExistsExpr lvl a)
  | .agg fn a => .agg fn (triadicRewriteExistsExpr lvl a)
  | .caseWhen arms e => .caseWhen (triadicRewriteExistsArms lvl arms) (triadicRewriteExistsExpr lvl e)
  | .array xs => .array (triadicRewriteExistsExprs lvl xs)
  | .fn n xs => .fn n (triadicRewriteExistsExprs lvl xs)
  | .exists q => .exists (triadicProbeExists lvl q)
  | .sub q => .sub q

def triadicRewriteExistsArms (lvl : Nat) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
    (triadicRewriteExistsExpr lvl c, triadicRewriteExistsExpr lvl v) ::
      triadicRewriteExistsArms lvl rest

def triadicRewriteExistsExprs (lvl : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => triadicRewriteExistsExpr lvl e :: triadicRewriteExistsExprs lvl rest
end

def triadicRewriteExistsExprLists (lvl : Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => triadicRewriteExistsExprs lvl xs :: triadicRewriteExistsExprLists lvl rest

def triadicRewriteExistsNamedExprs (lvl : Nat) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, triadicRewriteExistsExpr lvl e) :: triadicRewriteExistsNamedExprs lvl rest

def triadicRewriteExistsKeyFilters (lvl : Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, triadicRewriteExistsExpr lvl e) :: triadicRewriteExistsKeyFilters lvl rest

def triadicRewriteExistsItems (lvl : Nat) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (triadicRewriteExistsExpr lvl e, n) :: triadicRewriteExistsItems lvl rest

def triadicRewriteExistsOptExprs (lvl : Nat) : Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (triadicRewriteExistsExprs lvl ks)

def triadicRewriteExistsFroms (lvl : Nat) : List From → List From
  | [] => []
  | .item i :: rest => .item i :: triadicRewriteExistsFroms lvl rest
  | .leftJoin is on :: rest =>
    .leftJoin is (triadicRewriteExistsExpr (lvl + 1) on) :: triadicRewriteExistsFroms lvl rest

/-- `onItem` hook for `transformBottomUp`: apply `triadicProbeExists` to `.exists` inside item
expressions. -/
def triadicProbeOnItem (lvl : Nat) : Item → Item
  | .unnest e => .unnest (triadicRewriteExistsExpr (lvl + 1) e)
  | .reach et near far tt tk sk => .reach et near far tt tk (triadicRewriteExistsExprs (lvl + 1) sk)
  | .minDepthReach et near far tt tk sk =>
    .minDepthReach et near far tt tk (triadicRewriteExistsExprs (lvl + 1) sk)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (triadicRewriteExistsExprs (lvl + 1) sk)
      (triadicRewriteExistsNamedExprs (lvl + 1) sc)
      (triadicRewriteExistsExprLists (lvl + 1) prior)
      (triadicRewriteExistsKeyFilters (lvl + 1) kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail seed et near far eid tt tk tc md (triadicRewriteExistsKeyFilters lvl kf)
  | i => i

/-- `onSelect` hook for `transformBottomUp`: apply `triadicProbeExists` to direct `.exists`
predicates, then apply `triadicProbeDistinct`. -/
def triadicProbeOnSelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    triadicProbeDistinct lvl
      (.mk d (triadicRewriteExistsItems (lvl + 1) items) (triadicRewriteExistsFroms lvl froms)
        (triadicRewriteExistsExprs (lvl + 1) filter) (triadicRewriteExistsOptExprs (lvl + 1) grp)
        ord off lim)
  | q => q

/-- Full `graph.triadic` pass over a SQL query. -/
def triadicProbe (q : Query) : Query :=
  q.transformBottomUp triadicProbeOnItem triadicProbeOnSelect 0

/-! ### Output-name preservation for `triadicProbe` -/

private theorem triadicRewriteExistsItems_names (lvl : Nat) :
    ∀ its : List (Expr × String), (triadicRewriteExistsItems lvl its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [triadicRewriteExistsItems, triadicRewriteExistsItems_names lvl rest]

private theorem triadicProbeDistinct_outputNames (lvl : Nat) :
    ∀ q : Select, (triadicProbeDistinct lvl q).outputNames = q.outputNames
  | .mk true items froms filter none ord off lim => by
    simp only [triadicProbeDistinct]
    cases hsp : splitTrailingTable froms with
    | none => rfl
    | some p =>
      obtain ⟨pre, tbl⟩ := p
      simp only
      split
      · simp only [semiJoinReduceDistinctStep, hsp]
        split <;> rfl
      · rfl
  | .mk false .. | .mk true _ _ _ (some _) .. | .unionAll .. => rfl

private theorem triadicProbeOnSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (triadicProbeOnSelect lvl q).outputNames = q.outputNames
  | .mk d items froms filter grp ord off lim => by
    simp only [triadicProbeOnSelect]
    rw [triadicProbeDistinct_outputNames]
    simp [Select.outputNames, triadicRewriteExistsItems_names]
  | .unionAll .. => rfl

theorem triadicProbe_outputNames (q : Query) :
    (triadicProbe q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ triadicProbeOnSelect_outputNames 0 q

/-! ### Soundness proofs for `triadicProbe` -/

section TriadicSound
variable {α : Type} [Scalar α] [DecidableEq α]

theorem triadicProbeDistinct_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (triadicProbeDistinct S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases d with
    | false => rfl
    | true =>
      cases grp with
      | some _ => rfl
      | none =>
        simp only [triadicProbeDistinct]
        cases splitTrailingTable froms with
        | none => rfl
        | some p =>
          dsimp only
          split
          · exact semiJoinReduceDistinctStep_sound db S _
          · rfl

theorem triadicProbeExists_isEmpty (db : Tables α) (S : Stack α) (q : Select) :
    (evalSelect db S (triadicProbeExists S.length q)).isEmpty = (evalSelect db S q).isEmpty := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      cases off with
      | succ _ => rfl
      | zero =>
        simp only [triadicProbeExists]
        split
        · rfl
        · cases splitTrailingTable froms with
          | none => rfl
          | some p =>
            dsimp only
            split
            · exact semiJoinReduceExistsStep_isEmpty db S _
            · rfl

mutual
private theorem evalExpr_triadicRewriteExists (db : Tables α) (S : Stack α) (grp : List (Level α))
    (hne : S ≠ [] ∨ grp = []) :
    ∀ e : Expr, evalExpr db S grp (triadicRewriteExistsExpr S.length e) = evalExpr db S grp e
  | .col .. | .lit _ | .countStar | .sub _ => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp only [triadicRewriteExistsExpr, evalExpr,
      evalExpr_triadicRewriteExists db S grp hne a, evalExpr_triadicRewriteExists db S grp hne b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => by
    simp only [triadicRewriteExistsExpr, evalExpr, evalExpr_triadicRewriteExists db S grp hne a]
  | .caseWhen arms e => by
    simp only [triadicRewriteExistsExpr, evalExpr,
      evalArms_triadicRewriteExists db S grp hne arms, evalExpr_triadicRewriteExists db S grp hne e]
  | .array xs | .fn _ xs => by
    simp only [triadicRewriteExistsExpr, evalExpr, evalValues_triadicRewriteExists db S grp hne xs]
  | .agg fn a => by
    simp only [triadicRewriteExistsExpr, evalExpr]
    congr 1
    rcases hne with hSne | rfl
    · apply List.map_congr_left; intro x _
      have hlen : S.length = (S.dropLast ++ [x]).length := by
        cases hS : S with
        | nil => exact absurd hS hSne
        | cons _ _ => simp
      rw [hlen]
      exact evalExpr_triadicRewriteExists db (S.dropLast ++ [x]) [] (Or.inr rfl) a
    · rfl
  | .exists q => by
    simp only [triadicRewriteExistsExpr, evalExpr, triadicProbeExists_isEmpty]

private theorem evalArms_triadicRewriteExists (db : Tables α) (S : Stack α) (grp : List (Level α))
    (hne : S ≠ [] ∨ grp = []) :
    ∀ arms : List (Expr × Expr),
      evalArms db S grp (triadicRewriteExistsArms S.length arms) = evalArms db S grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [triadicRewriteExistsArms, evalArms,
      evalExpr_triadicRewriteExists db S grp hne c, evalExpr_triadicRewriteExists db S grp hne v,
      evalArms_triadicRewriteExists db S grp hne rest]

private theorem evalValues_triadicRewriteExists (db : Tables α) (S : Stack α) (grp : List (Level α))
    (hne : S ≠ [] ∨ grp = []) :
    ∀ xs : List Expr,
      evalValues db S grp (triadicRewriteExistsExprs S.length xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [triadicRewriteExistsExprs, evalValues,
      evalExpr_triadicRewriteExists db S grp hne e,
      evalValues_triadicRewriteExists db S grp hne rest]
end

private theorem evalValueLists_triadicRewriteExists (db : Tables α) (S : Stack α) :
    ∀ xss : List (List Expr),
      evalValueLists db S [] (triadicRewriteExistsExprLists S.length xss) = evalValueLists db S [] xss
  | [] => rfl
  | xs :: rest => by
    simp only [triadicRewriteExistsExprLists, evalValueLists,
      evalValues_triadicRewriteExists db S [] (Or.inr rfl) xs,
      evalValueLists_triadicRewriteExists db S rest]

private theorem evalNamedExprs_triadicRewriteExists (db : Tables α) (S : Stack α) :
    ∀ xs : List (String × Expr),
      evalNamedExprs db S [] (triadicRewriteExistsNamedExprs S.length xs) = evalNamedExprs db S [] xs
  | [] => rfl
  | (_, e) :: rest => by
    simp only [triadicRewriteExistsNamedExprs, evalNamedExprs,
      evalExpr_triadicRewriteExists db S [] (Or.inr rfl) e,
      evalNamedExprs_triadicRewriteExists db S rest]

private theorem evalKeyFilters_triadicRewriteExists (db : Tables α) (S : Stack α) :
    ∀ kf : List (Nat × Expr),
      evalKeyFilters db S [] (triadicRewriteExistsKeyFilters S.length kf) = evalKeyFilters db S [] kf
  | [] => rfl
  | (_, e) :: rest => by
    simp only [triadicRewriteExistsKeyFilters, evalKeyFilters,
      evalExpr_triadicRewriteExists db S [] (Or.inr rfl) e,
      evalKeyFilters_triadicRewriteExists db S rest]

private theorem evalItems_triadicRewriteExists (db : Tables α) (S : Stack α) (grp : List (Level α))
    (hne : S ≠ [] ∨ grp = []) :
    ∀ its : List (Expr × String),
      evalItems db S grp (triadicRewriteExistsItems S.length its) = evalItems db S grp its
  | [] => rfl
  | (e, _) :: rest => by
    simp only [triadicRewriteExistsItems, evalItems,
      evalExpr_triadicRewriteExists db S grp hne e,
      evalItems_triadicRewriteExists db S grp hne rest]

private theorem evalFroms_triadicRewriteExists (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (triadicRewriteExistsFroms S.length fs) acc = evalFroms db S fs acc
  | [], _ => rfl
  | .item _ :: rest, acc => by
    simp only [triadicRewriteExistsFroms, evalFroms]
    exact evalFroms_triadicRewriteExists db S rest _
  | .leftJoin is on :: rest, acc => by
    simp only [triadicRewriteExistsFroms, evalFroms]
    have hstep : (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (triadicRewriteExistsExpr (S.length + 1) on))
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      have hfilt : ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (triadicRewriteExistsExpr (S.length + 1) on))) =
          ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ => by
          have hlen : S.length + 1 = (S ++ [lv']).length := by simp
          rw [hlen]
          exact congrArg isTrue (evalExpr_triadicRewriteExists db (S ++ [lv']) [] (Or.inr rfl) on)
      rw [hfilt]
    rw [hstep]
    exact evalFroms_triadicRewriteExists db S rest _

theorem triadicProbeOnItem_sound (db : Tables α) (S : Stack α) (cur : Level α) :
    ∀ it : Item, evalItem db S cur (triadicProbeOnItem S.length it) = evalItem db S cur it
  | .table _ | .windowAgg .. | .derived _ | .lateral _ => rfl
  | .unnest e => by
    have hlen : S.length + 1 = (S ++ [cur]).length := by simp
    simp only [triadicProbeOnItem, evalItem, hlen,
      evalExpr_triadicRewriteExists db (S ++ [cur]) [] (Or.inr rfl) e]
  | .reach _ _ _ _ _ sk => by
    have hlen : S.length + 1 = (S ++ [cur]).length := by simp
    simp only [triadicProbeOnItem, evalItem, hlen,
      evalValues_triadicRewriteExists db (S ++ [cur]) [] (Or.inr rfl) sk]
  | .minDepthReach _ _ _ _ _ sk => by
    have hlen : S.length + 1 = (S ++ [cur]).length := by simp
    simp only [triadicProbeOnItem, evalItem, hlen,
      evalValues_triadicRewriteExists db (S ++ [cur]) [] (Or.inr rfl) sk]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
    have hlen : S.length + 1 = (S ++ [cur]).length := by simp
    simp only [triadicProbeOnItem, evalItem, hlen,
      evalValues_triadicRewriteExists db (S ++ [cur]) [] (Or.inr rfl) sk,
      evalNamedExprs_triadicRewriteExists db (S ++ [cur]) sc,
      evalValueLists_triadicRewriteExists db (S ++ [cur]) prior,
      evalKeyFilters_triadicRewriteExists db (S ++ [cur]) kf]
  | .magicRecTrail _ _ _ _ _ _ _ _ _ kf => by
    simp only [triadicProbeOnItem, evalItem, evalKeyFilters_triadicRewriteExists db S kf]

theorem triadicProbeOnSelect_sound (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (triadicProbeOnSelect S.length q) = evalSelect db S q
  | .unionAll _ _ _ => rfl
  | .mk d items froms filter grp ord off lim => by
    simp only [triadicProbeOnSelect]
    rw [triadicProbeDistinct_sound]
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ ?_ ?_
    · rw [evalFroms_triadicRewriteExists]
      apply List.filter_congr; intro cur _
      have hlen : S.length + 1 = (S ++ [cur]).length := by simp
      rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues, hlen,
        evalValues_triadicRewriteExists db (S ++ [cur]) [] (Or.inr rfl) filter]
    · intro kept
      cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | nil => rfl
        | cons k ks' =>
          simp only [triadicRewriteExistsOptExprs, triadicRewriteExistsExprs]
          have hkeys : (fun cur => evalKeys db (S ++ [cur])
                (triadicRewriteExistsExpr (S.length + 1) k ::
                  triadicRewriteExistsExprs (S.length + 1) ks')) =
              (fun cur => evalKeys db (S ++ [cur]) (k :: ks')) := by
            funext cur
            have hlen : S.length + 1 = (S ++ [cur]).length := by simp
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues, hlen]
            exact evalValues_triadicRewriteExists db (S ++ [cur]) [] (Or.inr rfl) (k :: ks')
          rw [hkeys]
    · intro pr
      have hlen : S.length + 1 = (S ++ [pr.1]).length := by simp
      rw [hlen]
      exact evalItems_triadicRewriteExists db (S ++ [pr.1]) pr.2 (Or.inl (by simp)) items

theorem triadicProbe_sound (db : Tables α) (q : Query) :
    evalQuery db (triadicProbe q) = evalQuery db q :=
  evalSelect_transformBottomUp
    (fun S cur it => triadicProbeOnItem_sound db S cur it)
    (fun S q => triadicProbeOnSelect_sound db S q) [] q

end TriadicSound

/-! ## Pass 3: `graph.anchor` (`chooseAnchor` & `anchorJoinChooser`) -/

/-- Convert a `GraphIR.Lit` to a `StatValue` for column selectivity lookups. -/
def litToStatValue : GraphIR.Lit → Option StatValue
  | .int n => some (.num (Float.ofInt n))
  | .float bits => some (.num (Float.ofBits bits.toUInt64))
  | .string s => some (.text s)
  | .bool b => some (.bool b)
  | .null => none

/-- Estimate the selectivity (`0.0 .. 1.0`) of a single-table predicate on `(lvl, pos)`. -/
def predSelectivity (ts? : Option TableStats) (baseRows : Float) (lvl pos : Nat) : Expr → Float
  | .cmp .eq (.col l p col) (.lit lit) =>
    if l == lvl && p == pos then
      match ts?.bind (·.column? col) with
      | some cs => cs.selectivityEq baseRows (litToStatValue lit)
      | none => 0.1
    else 0.5
  | .cmp .eq (.lit lit) (.col l p col) =>
    if l == lvl && p == pos then
      match ts?.bind (·.column? col) with
      | some cs => cs.selectivityEq baseRows (litToStatValue lit)
      | none => 0.1
    else 0.5
  | .cmp .eq (.col l p col) _ =>
    if l == lvl && p == pos then
      match ts?.bind (·.column? col) with
      | some cs => cs.selectivityEq baseRows none
      | none => 0.1
    else 0.5
  | .cmp .eq _ (.col l p col) =>
    if l == lvl && p == pos then
      match ts?.bind (·.column? col) with
      | some cs => cs.selectivityEq baseRows none
      | none => 0.1
    else 0.5
  | .cmp .ne _ _ => 0.9
  | .cmp .lt _ _ | .cmp .le _ _ | .cmp .gt _ _ | .cmp .ge _ _ => 0.33
  | .isNull (.col l p col) =>
    if l == lvl && p == pos then
      match ts?.bind (·.column? col) with
      | some cs => cs.nullFraction baseRows
      | none => 0.05
    else 0.05
  | .isNotNull (.col l p col) =>
    if l == lvl && p == pos then
      match ts?.bind (·.column? col) with
      | some cs => 1.0 - cs.nullFraction baseRows
      | none => 0.95
    else 0.95
  | .strPred _ _ _ => 0.1
  | .or a b =>
    let sa := predSelectivity ts? baseRows lvl pos a
    let sb := predSelectivity ts? baseRows lvl pos b
    min 1.0 (sa + sb - sa * sb)
  | .not a =>
    max 0.0 (1.0 - predSelectivity ts? baseRows lvl pos a)
  | _ => 0.5

/-- Estimate the post-filter cardinality of base table `tbl` at `(lvl, pos)`. -/
def estTableCard (stats : Statistics) (tbl : String) (filter : List Expr) (lvl pos : Nat) : Float :=
  let ts? := stats.table? tbl
  let baseRows : Float :=
    match ts? with
    | some ts => (ts.rows.getD 1000).toFloat
    | none => 1000.0
  let atoms := filter.flatMap graphFlattenAnd
  let singlePreds := atoms.filter fun e =>
    e.allCols none (fun l p _ => l != lvl || p == pos) 0 && !noRefExpr lvl pos e
  let sel := singlePreds.foldl (fun acc e => acc * predSelectivity ts? baseRows lvl pos e) 1.0
  baseRows * sel

/-- Pick the table index `0 ≤ i < tables.length` with the lowest estimated post-filter
cardinality (using `stats.table?` and single-table filter selectivity heuristics). Returns `0`
when `tables` is empty. -/
def chooseAnchor (stats : Statistics) (tables : List String) (filter : List Expr) (lvl : Nat) : Nat :=
  match tables with
  | [] => 0
  | t0 :: rest =>
    let c0 := estTableCard stats t0 filter lvl 0
    let rec go (idx : Nat) (bestIdx : Nat) (bestCard : Float) : List String → Nat
      | [] => bestIdx
      | t :: ts =>
        let c := estTableCard stats t filter lvl idx
        if c < bestCard then go (idx + 1) idx c ts
        else go (idx + 1) bestIdx bestCard ts
    go 1 0 c0 rest

/-- `JoinChooser` that places the lowest-cardinality anchor table first while preserving the
relative order of the remaining tables. Always produces a valid permutation of `0 .. n-1`,
plugging directly into `joinOrderTop` / `joinOrderExists` / `PlanChoice.join`. -/
def anchorJoinChooser (stats : Statistics) : JoinChooser := fun site =>
  let n := site.tables.length
  if n ≤ 1 then List.range n
  else
    let anchor := chooseAnchor stats site.tables site.filter site.lvl
    if anchor < n then
      anchor :: (List.range n).filter (· != anchor)
    else
      List.range n

private theorem chooseAnchor_go_lt (stats : Statistics) (filter : List Expr) (lvl : Nat) :
    ∀ (ts : List String) (idx bestIdx : Nat) (bestCard : Float),
      bestIdx < idx →
      chooseAnchor.go stats filter lvl idx bestIdx bestCard ts < idx + ts.length
  | [], idx, bestIdx, _, hlt => by simpa [chooseAnchor.go] using hlt
  | t :: ts, idx, bestIdx, bestCard, hlt => by
    simp only [chooseAnchor.go, List.length_cons]
    split
    · have ih := chooseAnchor_go_lt stats filter lvl ts (idx + 1) idx (estTableCard stats t filter lvl idx) (by omega)
      omega
    · have ih := chooseAnchor_go_lt stats filter lvl ts (idx + 1) bestIdx bestCard (by omega)
      omega

theorem chooseAnchor_lt (stats : Statistics) (tables : List String) (filter : List Expr)
    (lvl : Nat) (hne : tables ≠ []) :
    chooseAnchor stats tables filter lvl < tables.length := by
  cases tables with
  | nil => exact absurd rfl hne
  | cons t0 rest =>
    simpa [chooseAnchor, Nat.add_comm] using
      chooseAnchor_go_lt stats filter lvl rest 1 0 (estTableCard stats t0 filter lvl 0) (by omega)

private theorem length_filter_ne_range (n a : Nat) (ha : a < n) :
    ((List.range n).filter (· != a)).length + 1 = n := by
  have hnd : (List.range n).Nodup := List.nodup_range
  have hmem : a ∈ List.range n := List.mem_range.mpr ha
  have h : ∀ (xs : List Nat), xs.Nodup → a ∈ xs → (xs.filter (· != a)).length + 1 = xs.length := by
    intro xs
    induction xs with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      intro hnd hm
      simp only [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hfilt : xs.filter (· != a) = xs :=
          List.filter_eq_self.mpr fun y hy => by
            simp only [bne_iff_ne, ne_eq]
            intro hEq
            subst hEq
            exact hnd.1 hy
        simp [List.filter_cons, hfilt]
      · have hne : x ≠ a := fun hEq => hnd.1 (hEq ▸ hm')
        have hbeq : (x != a) = true := by simp [hne]
        simp only [List.filter_cons, hbeq, ↓reduceIte, List.length_cons]
        have := ih hnd.2 hm'
        omega
  simpa using h (List.range n) hnd hmem

theorem anchorJoinChooser_length (stats : Statistics) (site : JoinSite) :
    (anchorJoinChooser stats site).length = site.tables.length := by
  unfold anchorJoinChooser
  dsimp only
  split
  · simp
  · split
    · rename_i _ ha
      simp only [List.length_cons]
      exact length_filter_ne_range site.tables.length _ ha
    · simp

theorem anchorJoinChooser_mem (stats : Statistics) (site : JoinSite) (i : Nat)
    (hi : i ∈ List.range site.tables.length) :
    i ∈ anchorJoinChooser stats site := by
  unfold anchorJoinChooser
  dsimp only
  split
  · exact hi
  · split
    · by_cases h : i = chooseAnchor stats site.tables site.filter site.lvl
      · subst h; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hi, by simp [h]⟩)
    · exact hi

end CypherLean.Sql
