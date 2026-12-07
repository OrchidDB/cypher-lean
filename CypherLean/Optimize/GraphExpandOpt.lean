import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Statistics
import CypherLean.Optimize.SemiJoinReduce
import CypherLean.Optimize.JoinOrder
import CypherLean.Optimize.GraphOpt

/-!
# Graph Expansion Optimizations

Five graph-aware SQL IR optimizations with machine-checked soundness proofs (zero `sorry`):

1. **`graph.expand-into` (`varLenExpandInto`)**:
   Extends `Expand(Into)` to bounded-endpoint variable-length `Item.reach` / `Item.minDepthReach`:
   when both start (`srcKey`) and end endpoints are bound by outer equalities, pushes the target
   bound check into a correlated first-witness `EXISTS` reachability probe (under `SELECT DISTINCT`
   and inside `EXISTS`).
   - `varLenExpandInto_sound`: unconditional `evalQuery db` preservation.
   - `varLenExpandInto_outputNames`: output column names are unchanged.

2. **`graph.expand-order` (`graphExpandOrderChooser`)**:
   Graph-aware `JoinChooser` combining `graph.anchor` (`chooseAnchor`) with relationship
   degree/fan-out statistics (`Statistics.relationships`) to greedily order multi-hop expansions
   while preferring connected joins and minimizing intermediate fan-out.
   - `graphExpandOrderChooser_perm`: always returns a permutation of `List.range site.tables.length`,
     so `joinOrderExists_sound` and `joinOrderTop_answers` apply directly.

3. **`graph.edge-multiplicity-collapse` (`edgeMultiplicityCollapse`)**:
   FalkorDB `reduce_expand_into`: inside `EXISTS (...)` or `SELECT DISTINCT`, when a base table
   only has its endpoint columns `(src, dst)` referenced (at most 2 columns; edge properties/ID
   unread), collapses multi-edges into `SELECT DISTINCT c1, c2 FROM edge_tbl`.
   - `edgeMultiplicityCollapse_sound`: unconditional `evalQuery db` preservation.
   - `edgeMultiplicityCollapse_outputNames`: output column names are unchanged.

4. **`graph.optional-traverse-fuse` (`optionalTraverseFuse`)**:
   FalkorDB `fuse_optional_traverse`: fuses `LEFT JOIN (SELECT ... FROM edge WHERE p) d ON ...`
   (a filtered single-table derived `LEFT JOIN` with no `GROUP BY`/`DISTINCT`/`ORDER BY`/`LIMIT`)
   into a direct `LEFT JOIN edge ON (... AND p)`.
   - `optionalTraverseFuse_sound`: unconditional `evalQuery db` preservation.
   - `optionalTraverseFuse_outputNames`: output column names are unchanged.

5. **`graph.varlen-anchor-promotion` (`varlenAnchorPromote`, `varlenAnchorPromoteExists`)**:
   FalkorDB `#2558`: when a `SELECT` joins a selective variable-length `reach` / `minDepthReach`
   item (anchored by a literal on `srcKey` or `WHERE`) alongside unanchored tables, promotes the
   anchored `reach` item to position 0 of `froms` and remaps column positions.
   - `varlenAnchorPromote_perm`: preserves exact multiset semantics (`List.Perm` on `evalQuery db`).
   - `varlenAnchorPromoteExists_sound`: preserves exact `evalQuery db` inside `EXISTS`.
   - `varlenAnchorPromote_outputNames` / `varlenAnchorPromoteExists_outputNames`: output column
     names are unchanged.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Shared Helpers -/

section SharedHelpers

mutual
private theorem geoExpr_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ e : Expr, e.allCols stop (fun _ _ _ => true) d = true
  | .col .. | .lit _ | .countStar => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp [Expr.allCols, geoExpr_allCols_true stop d a, geoExpr_allCols_true stop d b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => geoExpr_allCols_true stop d a
  | .caseWhen arms e => by
    simp [Expr.allCols, geoArms_allCols_true stop d arms, geoExpr_allCols_true stop d e]
  | .array xs | .fn _ xs => geoExprs_allCols_true stop d xs
  | .exists q | .sub q => geoSelect_allCols_true stop d q

private theorem geoArms_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ arms : List (Expr × Expr), armsAllCols stop (fun _ _ _ => true) d arms = true
  | [] => rfl
  | (c, v) :: rest => by
    simp [armsAllCols, geoExpr_allCols_true stop d c, geoExpr_allCols_true stop d v,
      geoArms_allCols_true stop d rest]

private theorem geoExprs_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ xs : List Expr, exprsAllCols stop (fun _ _ _ => true) d xs = true
  | [] => rfl
  | e :: rest => by
    simp [exprsAllCols, geoExpr_allCols_true stop d e, geoExprs_allCols_true stop d rest]

private theorem geoExprLists_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ xss : List (List Expr), exprListsAllCols stop (fun _ _ _ => true) d xss = true
  | [] => rfl
  | xs :: rest => by
    simp [exprListsAllCols, geoExprs_allCols_true stop d xs, geoExprLists_allCols_true stop d rest]

private theorem geoNamedExprs_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ xs : List (String × Expr), namedExprsAllCols stop (fun _ _ _ => true) d xs = true
  | [] => rfl
  | (_, e) :: rest => by
    simp [namedExprsAllCols, geoExpr_allCols_true stop d e, geoNamedExprs_allCols_true stop d rest]

private theorem geoKeyFilters_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ kf : List (Nat × Expr), keyFiltersAllCols stop (fun _ _ _ => true) d kf = true
  | [] => rfl
  | (_, e) :: rest => by
    simp [keyFiltersAllCols, geoExpr_allCols_true stop d e, geoKeyFilters_allCols_true stop d rest]

private theorem geoItems_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ its : List (Expr × String), itemsAllCols stop (fun _ _ _ => true) d its = true
  | [] => rfl
  | (e, _) :: rest => by
    simp [itemsAllCols, geoExpr_allCols_true stop d e, geoItems_allCols_true stop d rest]

private theorem geoItem_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ i : Item, i.allCols stop (fun _ _ _ => true) d = true
  | .table _ | .windowAgg .. => rfl
  | .derived q => by simp [Item.allCols, geoSelect_allCols_true stop d q]
  | .lateral q => by simp [Item.allCols, geoSelect_allCols_true stop (nextDepth stop d) q]
  | .unnest e => by simp [Item.allCols, geoExpr_allCols_true stop (nextDepth stop d) e]
  | .reach _ _ _ _ _ sk => by simp [Item.allCols, geoExprs_allCols_true stop (nextDepth stop d) sk]
  | .minDepthReach _ _ _ _ _ sk => by
    simp [Item.allCols, geoExprs_allCols_true stop (nextDepth stop d) sk]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
    simp [Item.allCols, geoExprs_allCols_true stop (nextDepth stop d) sk,
      geoNamedExprs_allCols_true stop (nextDepth stop d) sc,
      geoExprLists_allCols_true stop (nextDepth stop d) prior,
      geoKeyFilters_allCols_true stop (nextDepth stop d) kf]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf => by
    simp [Item.allCols, geoSelect_allCols_true stop d seed, geoKeyFilters_allCols_true stop d kf]

private theorem geoItemList_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ is : List Item, itemListAllCols stop (fun _ _ _ => true) d is = true
  | [] => rfl
  | i :: rest => by
    simp [itemListAllCols, geoItem_allCols_true stop d i, geoItemList_allCols_true stop d rest]

private theorem geoFroms_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ fs : List From, fromsAllCols stop (fun _ _ _ => true) d fs = true
  | [] => rfl
  | .item i :: rest => by
    simp [fromsAllCols, geoItem_allCols_true stop d i, geoFroms_allCols_true stop d rest]
  | .leftJoin is on :: rest => by
    simp [fromsAllCols, geoItemList_allCols_true stop d is,
      geoExpr_allCols_true stop (nextDepth stop d) on, geoFroms_allCols_true stop d rest]

private theorem geoOptExprs_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ grp : Option (List Expr), optExprsAllCols stop (fun _ _ _ => true) d grp = true
  | none => rfl
  | some ks => geoExprs_allCols_true stop d ks

private theorem geoSelect_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ q : Select, q.allCols stop (fun _ _ _ => true) d = true
  | .mk _ items froms filter grp _ _ _ => by
    simp [Select.allCols, geoItems_allCols_true stop (nextDepth stop d) items,
      geoFroms_allCols_true stop d froms, geoExprs_allCols_true stop (nextDepth stop d) filter,
      geoOptExprs_allCols_true stop (nextDepth stop d) grp]
  | .unionAll _ a b => by
    simp [Select.allCols, geoSelect_allCols_true stop d a, geoSelect_allCols_true stop d b]
end

/-! ### Generic `EXISTS`-subquery + `SELECT` bottom-up pass combinator -/

mutual
private def geoRewriteExistsExpr (f : Nat → Select → Select) (lvl : Nat) : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (geoRewriteExistsExpr f lvl a) (geoRewriteExistsExpr f lvl b)
  | .arith op a b => .arith op (geoRewriteExistsExpr f lvl a) (geoRewriteExistsExpr f lvl b)
  | .and a b => .and (geoRewriteExistsExpr f lvl a) (geoRewriteExistsExpr f lvl b)
  | .or a b => .or (geoRewriteExistsExpr f lvl a) (geoRewriteExistsExpr f lvl b)
  | .strPred op a b => .strPred op (geoRewriteExistsExpr f lvl a) (geoRewriteExistsExpr f lvl b)
  | .not a => .not (geoRewriteExistsExpr f lvl a)
  | .isNull a => .isNull (geoRewriteExistsExpr f lvl a)
  | .isNotNull a => .isNotNull (geoRewriteExistsExpr f lvl a)
  | .size a => .size (geoRewriteExistsExpr f lvl a)
  | .abs a => .abs (geoRewriteExistsExpr f lvl a)
  | .agg fn a => .agg fn (geoRewriteExistsExpr f lvl a)
  | .caseWhen arms e => .caseWhen (geoRewriteExistsArms f lvl arms) (geoRewriteExistsExpr f lvl e)
  | .array xs => .array (geoRewriteExistsExprs f lvl xs)
  | .fn n xs => .fn n (geoRewriteExistsExprs f lvl xs)
  | .exists q => .exists (f lvl q)
  | .sub q => .sub q

private def geoRewriteExistsArms (f : Nat → Select → Select) (lvl : Nat) :
    List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
    (geoRewriteExistsExpr f lvl c, geoRewriteExistsExpr f lvl v) ::
      geoRewriteExistsArms f lvl rest

private def geoRewriteExistsExprs (f : Nat → Select → Select) (lvl : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => geoRewriteExistsExpr f lvl e :: geoRewriteExistsExprs f lvl rest
end

private def geoRewriteExistsExprLists (f : Nat → Select → Select) (lvl : Nat) :
    List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => geoRewriteExistsExprs f lvl xs :: geoRewriteExistsExprLists f lvl rest

private def geoRewriteExistsNamedExprs (f : Nat → Select → Select) (lvl : Nat) :
    List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, geoRewriteExistsExpr f lvl e) :: geoRewriteExistsNamedExprs f lvl rest

private def geoRewriteExistsKeyFilters (f : Nat → Select → Select) (lvl : Nat) :
    List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest =>
    (idx, geoRewriteExistsExpr f lvl e) :: geoRewriteExistsKeyFilters f lvl rest

private def geoRewriteExistsItems (f : Nat → Select → Select) (lvl : Nat) :
    List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (geoRewriteExistsExpr f lvl e, n) :: geoRewriteExistsItems f lvl rest

private def geoRewriteExistsOptExprs (f : Nat → Select → Select) (lvl : Nat) :
    Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (geoRewriteExistsExprs f lvl ks)

private def geoRewriteExistsFroms (f : Nat → Select → Select) (lvl : Nat) : List From → List From
  | [] => []
  | .item i :: rest => .item i :: geoRewriteExistsFroms f lvl rest
  | .leftJoin is on :: rest =>
    .leftJoin is (geoRewriteExistsExpr f (lvl + 1) on) :: geoRewriteExistsFroms f lvl rest

private def geoRewriteExistsOnItem (f : Nat → Select → Select) (lvl : Nat) : Item → Item
  | .unnest e => .unnest (geoRewriteExistsExpr f (lvl + 1) e)
  | .reach et near far tt tk sk => .reach et near far tt tk (geoRewriteExistsExprs f (lvl + 1) sk)
  | .minDepthReach et near far tt tk sk =>
    .minDepthReach et near far tt tk (geoRewriteExistsExprs f (lvl + 1) sk)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (geoRewriteExistsExprs f (lvl + 1) sk)
      (geoRewriteExistsNamedExprs f (lvl + 1) sc)
      (geoRewriteExistsExprLists f (lvl + 1) prior)
      (geoRewriteExistsKeyFilters f (lvl + 1) kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail seed et near far eid tt tk tc md (geoRewriteExistsKeyFilters f lvl kf)
  | i => i

private def geoRewriteExistsOnSelect (f g : Nat → Select → Select) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    g lvl
      (.mk d (geoRewriteExistsItems f (lvl + 1) items) (geoRewriteExistsFroms f lvl froms)
        (geoRewriteExistsExprs f (lvl + 1) filter) (geoRewriteExistsOptExprs f (lvl + 1) grp)
        ord off lim)
  | q => g lvl q

private def geoRewriteExistsPass (f g : Nat → Select → Select) (q : Query) : Query :=
  q.transformBottomUp (geoRewriteExistsOnItem f) (geoRewriteExistsOnSelect f g) 0

private theorem geoRewriteExistsItems_names (f : Nat → Select → Select) (lvl : Nat) :
    ∀ its : List (Expr × String),
      (geoRewriteExistsItems f lvl its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [geoRewriteExistsItems, geoRewriteExistsItems_names f lvl rest]

private theorem geoRewriteExistsPass_outputNames (f g : Nat → Select → Select)
    (hg : ∀ lvl q, (g lvl q).outputNames = q.outputNames) (q : Query) :
    (geoRewriteExistsPass f g q).outputNames = q.outputNames := by
  apply Select.transformBottomUp_outputNames
  intro lvl s
  cases s with
  | unionAll _ _ _ => exact hg lvl _
  | mk d items froms filter grp ord off lim =>
    simp only [geoRewriteExistsOnSelect]
    rw [hg]
    simp [Select.outputNames, geoRewriteExistsItems_names]

section RewriteExistsSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem geoEvalExpr_rewriteExists (db : Tables α) (f : Nat → Select → Select)
    (hf : ∀ (S : Stack α) (q : Select),
      (evalSelect db S (f S.length q)).isEmpty = (evalSelect db S q).isEmpty)
    (S : Stack α) (grp : List (Level α)) (hne : S ≠ [] ∨ grp = []) :
    ∀ e : Expr, evalExpr db S grp (geoRewriteExistsExpr f S.length e) = evalExpr db S grp e
  | .col .. | .lit _ | .countStar | .sub _ => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp only [geoRewriteExistsExpr, evalExpr,
      geoEvalExpr_rewriteExists db f hf S grp hne a,
      geoEvalExpr_rewriteExists db f hf S grp hne b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => by
    simp only [geoRewriteExistsExpr, evalExpr, geoEvalExpr_rewriteExists db f hf S grp hne a]
  | .caseWhen arms e => by
    simp only [geoRewriteExistsExpr, evalExpr,
      geoEvalArms_rewriteExists db f hf S grp hne arms,
      geoEvalExpr_rewriteExists db f hf S grp hne e]
  | .array xs | .fn _ xs => by
    simp only [geoRewriteExistsExpr, evalExpr, geoEvalValues_rewriteExists db f hf S grp hne xs]
  | .agg fn a => by
    simp only [geoRewriteExistsExpr, evalExpr]
    congr 1
    rcases hne with hSne | rfl
    · apply List.map_congr_left; intro x _
      have hlen : S.length = (S.dropLast ++ [x]).length := by
        cases hS : S with
        | nil => exact absurd hS hSne
        | cons _ _ => simp
      rw [hlen]
      exact geoEvalExpr_rewriteExists db f hf (S.dropLast ++ [x]) [] (Or.inr rfl) a
    · rfl
  | .exists q => by
    simp only [geoRewriteExistsExpr, evalExpr, hf]

private theorem geoEvalArms_rewriteExists (db : Tables α) (f : Nat → Select → Select)
    (hf : ∀ (S : Stack α) (q : Select),
      (evalSelect db S (f S.length q)).isEmpty = (evalSelect db S q).isEmpty)
    (S : Stack α) (grp : List (Level α)) (hne : S ≠ [] ∨ grp = []) :
    ∀ arms : List (Expr × Expr),
      evalArms db S grp (geoRewriteExistsArms f S.length arms) = evalArms db S grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [geoRewriteExistsArms, evalArms,
      geoEvalExpr_rewriteExists db f hf S grp hne c,
      geoEvalExpr_rewriteExists db f hf S grp hne v,
      geoEvalArms_rewriteExists db f hf S grp hne rest]

private theorem geoEvalValues_rewriteExists (db : Tables α) (f : Nat → Select → Select)
    (hf : ∀ (S : Stack α) (q : Select),
      (evalSelect db S (f S.length q)).isEmpty = (evalSelect db S q).isEmpty)
    (S : Stack α) (grp : List (Level α)) (hne : S ≠ [] ∨ grp = []) :
    ∀ xs : List Expr,
      evalValues db S grp (geoRewriteExistsExprs f S.length xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [geoRewriteExistsExprs, evalValues,
      geoEvalExpr_rewriteExists db f hf S grp hne e,
      geoEvalValues_rewriteExists db f hf S grp hne rest]
end

private theorem geoEvalValueLists_rewriteExists (db : Tables α) (f : Nat → Select → Select)
    (hf : ∀ (S : Stack α) (q : Select),
      (evalSelect db S (f S.length q)).isEmpty = (evalSelect db S q).isEmpty)
    (S : Stack α) :
    ∀ xss : List (List Expr),
      evalValueLists db S [] (geoRewriteExistsExprLists f S.length xss) =
        evalValueLists db S [] xss
  | [] => rfl
  | xs :: rest => by
    simp only [geoRewriteExistsExprLists, evalValueLists,
      geoEvalValues_rewriteExists db f hf S [] (Or.inr rfl) xs,
      geoEvalValueLists_rewriteExists db f hf S rest]

private theorem geoEvalNamedExprs_rewriteExists (db : Tables α) (f : Nat → Select → Select)
    (hf : ∀ (S : Stack α) (q : Select),
      (evalSelect db S (f S.length q)).isEmpty = (evalSelect db S q).isEmpty)
    (S : Stack α) :
    ∀ xs : List (String × Expr),
      evalNamedExprs db S [] (geoRewriteExistsNamedExprs f S.length xs) =
        evalNamedExprs db S [] xs
  | [] => rfl
  | (_, e) :: rest => by
    simp only [geoRewriteExistsNamedExprs, evalNamedExprs,
      geoEvalExpr_rewriteExists db f hf S [] (Or.inr rfl) e,
      geoEvalNamedExprs_rewriteExists db f hf S rest]

private theorem geoEvalKeyFilters_rewriteExists (db : Tables α) (f : Nat → Select → Select)
    (hf : ∀ (S : Stack α) (q : Select),
      (evalSelect db S (f S.length q)).isEmpty = (evalSelect db S q).isEmpty)
    (S : Stack α) :
    ∀ kf : List (Nat × Expr),
      evalKeyFilters db S [] (geoRewriteExistsKeyFilters f S.length kf) =
        evalKeyFilters db S [] kf
  | [] => rfl
  | (_, e) :: rest => by
    simp only [geoRewriteExistsKeyFilters, evalKeyFilters,
      geoEvalExpr_rewriteExists db f hf S [] (Or.inr rfl) e,
      geoEvalKeyFilters_rewriteExists db f hf S rest]

private theorem geoEvalItems_rewriteExists (db : Tables α) (f : Nat → Select → Select)
    (hf : ∀ (S : Stack α) (q : Select),
      (evalSelect db S (f S.length q)).isEmpty = (evalSelect db S q).isEmpty)
    (S : Stack α) (grp : List (Level α)) (hne : S ≠ [] ∨ grp = []) :
    ∀ its : List (Expr × String),
      evalItems db S grp (geoRewriteExistsItems f S.length its) = evalItems db S grp its
  | [] => rfl
  | (e, _) :: rest => by
    simp only [geoRewriteExistsItems, evalItems,
      geoEvalExpr_rewriteExists db f hf S grp hne e,
      geoEvalItems_rewriteExists db f hf S grp hne rest]

private theorem geoEvalFroms_rewriteExists (db : Tables α) (f : Nat → Select → Select)
    (hf : ∀ (S : Stack α) (q : Select),
      (evalSelect db S (f S.length q)).isEmpty = (evalSelect db S q).isEmpty)
    (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (geoRewriteExistsFroms f S.length fs) acc = evalFroms db S fs acc
  | [], _ => rfl
  | .item _ :: rest, acc => by
    simp only [geoRewriteExistsFroms, evalFroms]
    exact geoEvalFroms_rewriteExists db f hf S rest _
  | .leftJoin is on :: rest, acc => by
    simp only [geoRewriteExistsFroms, evalFroms]
    have hstep : (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (geoRewriteExistsExpr f (S.length + 1) on))
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      have hfilt : ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (geoRewriteExistsExpr f (S.length + 1) on))) =
          ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ => by
          have hlen : S.length + 1 = (S ++ [lv']).length := by simp
          rw [hlen]
          exact congrArg isTrue (geoEvalExpr_rewriteExists db f hf (S ++ [lv']) [] (Or.inr rfl) on)
      rw [hfilt]
    rw [hstep]
    exact geoEvalFroms_rewriteExists db f hf S rest _

private theorem geoRewriteExistsPass_sound (db : Tables α) (f g : Nat → Select → Select)
    (hf : ∀ (S : Stack α) (q : Select),
      (evalSelect db S (f S.length q)).isEmpty = (evalSelect db S q).isEmpty)
    (hg : ∀ (S : Stack α) (q : Select),
      evalSelect db S (g S.length q) = evalSelect db S q)
    (q : Query) :
    evalQuery db (geoRewriteExistsPass f g q) = evalQuery db q := by
  apply evalSelect_transformBottomUp
  · intro S cur it
    cases it with
    | table _ | windowAgg _ _ _ _ | derived _ | lateral _ => rfl
    | unnest e =>
      have hlen : S.length + 1 = (S ++ [cur]).length := by simp
      simp only [geoRewriteExistsOnItem, evalItem, hlen,
        geoEvalExpr_rewriteExists db f hf (S ++ [cur]) [] (Or.inr rfl) e]
    | reach _ _ _ _ _ sk =>
      have hlen : S.length + 1 = (S ++ [cur]).length := by simp
      simp only [geoRewriteExistsOnItem, evalItem, hlen,
        geoEvalValues_rewriteExists db f hf (S ++ [cur]) [] (Or.inr rfl) sk]
    | minDepthReach _ _ _ _ _ sk =>
      have hlen : S.length + 1 = (S ++ [cur]).length := by simp
      simp only [geoRewriteExistsOnItem, evalItem, hlen,
        geoEvalValues_rewriteExists db f hf (S ++ [cur]) [] (Or.inr rfl) sk]
    | recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
      have hlen : S.length + 1 = (S ++ [cur]).length := by simp
      simp only [geoRewriteExistsOnItem, evalItem, hlen,
        geoEvalValues_rewriteExists db f hf (S ++ [cur]) [] (Or.inr rfl) sk,
        geoEvalNamedExprs_rewriteExists db f hf (S ++ [cur]) sc,
        geoEvalValueLists_rewriteExists db f hf (S ++ [cur]) prior,
        geoEvalKeyFilters_rewriteExists db f hf (S ++ [cur]) kf]
    | magicRecTrail _ _ _ _ _ _ _ _ _ kf =>
      simp only [geoRewriteExistsOnItem, evalItem, geoEvalKeyFilters_rewriteExists db f hf S kf]
  · intro S s
    cases s with
    | unionAll _ _ _ => exact hg S _
    | mk d items froms filter grp ord off lim =>
      simp only [geoRewriteExistsOnSelect]
      rw [hg]
      refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ ?_ ?_
      · rw [geoEvalFroms_rewriteExists db f hf]
        apply List.filter_congr; intro cur _
        have hlen : S.length + 1 = (S ++ [cur]).length := by simp
        rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues, hlen,
          geoEvalValues_rewriteExists db f hf (S ++ [cur]) [] (Or.inr rfl) filter]
      · intro kept
        cases grp with
        | none => rfl
        | some ks =>
          cases ks with
          | nil => rfl
          | cons k ks' =>
            simp only [geoRewriteExistsOptExprs, geoRewriteExistsExprs]
            have hkeys : (fun cur => evalKeys db (S ++ [cur])
                  (geoRewriteExistsExpr f (S.length + 1) k ::
                    geoRewriteExistsExprs f (S.length + 1) ks')) =
                (fun cur => evalKeys db (S ++ [cur]) (k :: ks')) := by
              funext cur
              have hlen : S.length + 1 = (S ++ [cur]).length := by simp
              rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues, hlen]
              exact geoEvalValues_rewriteExists db f hf (S ++ [cur]) [] (Or.inr rfl) (k :: ks')
            rw [hkeys]
      · intro pr
        have hlen : S.length + 1 = (S ++ [pr.1]).length := by simp
        rw [hlen]
        exact geoEvalItems_rewriteExists db f hf (S ++ [pr.1]) pr.2 (Or.inl (by simp)) items

end RewriteExistsSound

/-! ### List / `uniqueBy` / `Perm` helpers -/

private theorem geoUniqueBy_id_append_left {β : Type} [DecidableEq β] :
    ∀ (a b : List β), uniqueBy id (uniqueBy id a ++ b) = uniqueBy id (a ++ b)
  | [], _ => rfl
  | x :: xs, b => by
    simp only [uniqueBy, List.cons_append]
    split
    · rename_i hx
      have hxb : (xs ++ b).any (fun y => decide (id y = id x)) = true := by
        obtain ⟨y, hy, hEq⟩ := List.any_eq_true.mp hx
        exact List.any_eq_true.mpr ⟨y, List.mem_append_left b hy, hEq⟩
      simp only [hxb, ↓reduceIte]
      exact geoUniqueBy_id_append_left xs b
    · rename_i hx
      simp only [List.cons_append, uniqueBy]
      have hiff : (uniqueBy id xs ++ b).any (fun y => decide (id y = id x)) =
          (xs ++ b).any (fun y => decide (id y = id x)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_append, id, decide_eq_true_eq]
        constructor
        · rintro ⟨y, hy | hy, rfl⟩
          · exact ⟨y, Or.inl (mem_uniqueBy_id.mp hy), rfl⟩
          · exact ⟨y, Or.inr hy, rfl⟩
        · rintro ⟨y, hy | hy, rfl⟩
          · exact ⟨y, Or.inl (mem_uniqueBy_id.mpr hy), rfl⟩
          · exact ⟨y, Or.inr hy, rfl⟩
      rw [hiff]
      split
      · exact geoUniqueBy_id_append_left xs b
      · rw [geoUniqueBy_id_append_left xs b]

private theorem geoUniqueBy_id_append_right {β : Type} [DecidableEq β] :
    ∀ (a : List β) {b1 b2 : List β}, uniqueBy id b1 = uniqueBy id b2 →
      uniqueBy id (a ++ b1) = uniqueBy id (a ++ b2)
  | [], _, _, h => h
  | x :: xs, b1, b2, h => by
    simp only [List.cons_append, uniqueBy]
    have hiff : (xs ++ b1).any (fun y => decide (id y = id x)) =
        (xs ++ b2).any (fun y => decide (id y = id x)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_append, id, decide_eq_true_eq]
      have hmem : ∀ y, y ∈ b1 ↔ y ∈ b2 := fun y => by
        rw [← mem_uniqueBy_id, h, mem_uniqueBy_id]
      constructor
      · rintro ⟨y, hy | hy, rfl⟩
        · exact ⟨y, Or.inl hy, rfl⟩
        · exact ⟨y, Or.inr ((hmem y).mp hy), rfl⟩
      · rintro ⟨y, hy | hy, rfl⟩
        · exact ⟨y, Or.inl hy, rfl⟩
        · exact ⟨y, Or.inr ((hmem y).mpr hy), rfl⟩
    rw [hiff]
    split
    · exact geoUniqueBy_id_append_right xs h
    · rw [geoUniqueBy_id_append_right xs h]

private theorem geoUniqueBy_id_append_congr {β : Type} [DecidableEq β]
    {a1 a2 b1 b2 : List β} (ha : uniqueBy id a1 = uniqueBy id a2)
    (hb : uniqueBy id b1 = uniqueBy id b2) :
    uniqueBy id (a1 ++ b1) = uniqueBy id (a2 ++ b2) := by
  rw [← geoUniqueBy_id_append_left a1 b1, ha, geoUniqueBy_id_append_left a2 b1,
    geoUniqueBy_id_append_right a2 hb]

private theorem geoUniqueBy_id_flatMap_congr {β γ : Type} [DecidableEq γ]
    {f1 f2 : β → List γ} :
    ∀ (xs : List β), (∀ x ∈ xs, uniqueBy id (f1 x) = uniqueBy id (f2 x)) →
      uniqueBy id (xs.flatMap f1) = uniqueBy id (xs.flatMap f2)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    exact geoUniqueBy_id_append_congr
      (h x (List.mem_cons_self ..))
      (geoUniqueBy_id_flatMap_congr xs fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem geoUniqueBy_id_append_sub {β : Type} [DecidableEq β] :
    ∀ (a b : List β), (∀ x ∈ a, x ∈ b) → uniqueBy id (a ++ b) = uniqueBy id b
  | [], _, _ => rfl
  | x :: xs, b, h => by
    simp only [List.cons_append, uniqueBy]
    have hx : (xs ++ b).any (fun y => decide (id y = id x)) = true :=
      List.any_eq_true.mpr ⟨x, List.mem_append_right xs (h x (List.mem_cons_self ..)), by simp⟩
    simp only [hx, ↓reduceIte]
    exact geoUniqueBy_id_append_sub xs b fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem geoUniqueBy_id_flatMap_uniqueBy {β γ : Type} [DecidableEq β] [DecidableEq γ]
    (f : β → List γ) :
    ∀ xs : List β, uniqueBy id ((uniqueBy id xs).flatMap f) = uniqueBy id (xs.flatMap f)
  | [] => rfl
  | x :: xs => by
    simp only [uniqueBy, List.flatMap_cons]
    split
    · rename_i hx
      have hmem : x ∈ xs := by
        obtain ⟨y, hy, hEq⟩ := List.any_eq_true.mp hx
        have hxy : y = x := of_decide_eq_true hEq
        rwa [← hxy]
      rw [geoUniqueBy_id_flatMap_uniqueBy f xs]
      exact (geoUniqueBy_id_append_sub (f x) (xs.flatMap f) fun z hz =>
        List.mem_flatMap.mpr ⟨x, hmem, hz⟩).symm
    · simp only [List.flatMap_cons]
      exact geoUniqueBy_id_append_right (f x) (geoUniqueBy_id_flatMap_uniqueBy f xs)

private theorem geoIsEmpty_uniqueBy_id {β : Type} [DecidableEq β] (xs : List β) :
    (uniqueBy id xs).isEmpty = xs.isEmpty := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
  exact ⟨fun h x hx => h x (mem_uniqueBy_id.mpr hx), fun h x hx => h x (mem_uniqueBy_id.mp hx)⟩

private theorem geoPerm_flatMap_congr {β γ : Type} {f g : β → List γ} :
    ∀ (l : List β), (∀ x ∈ l, (f x).Perm (g x)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .nil
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    exact (h x (List.mem_cons_self ..)).append
      (geoPerm_flatMap_congr xs fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem geoPerm_flatMap_append {β γ : Type} (f g : β → List γ) :
    ∀ l : List β, (l.flatMap fun x => f x ++ g x).Perm (l.flatMap f ++ l.flatMap g)
  | [] => .nil
  | x :: xs => by
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine ((List.Perm.append_left _ (geoPerm_flatMap_append f g xs)).trans ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

private theorem geoPerm_flatMap_comm {β γ δ : Type} (f : β → γ → List δ) :
    ∀ (xs : List β) (ys : List γ),
      (xs.flatMap fun x => ys.flatMap fun y => f x y).Perm
        (ys.flatMap fun y => xs.flatMap fun x => f x y)
  | [], ys => by simp
  | x :: xs, ys => by
    simp only [List.flatMap_cons]
    refine (List.Perm.append_left _ (geoPerm_flatMap_comm f xs ys)).trans ?_
    exact (geoPerm_flatMap_append (fun y => f x y) (fun y => xs.flatMap fun x => f x y) ys).symm

private theorem geoIsTrue_andCell {α : Type} [Scalar α] [DecidableEq α] (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  simp only [isTrue, andCell, boolCell, truthOf]
  cases ha : a.bind Scalar.truth with
  | none =>
    cases hb : b.bind Scalar.truth with
    | none => simp [and3]
    | some bv => cases bv <;> simp [and3, Scalar.truth_ofBool]
  | some av =>
    cases av <;> cases hb : b.bind Scalar.truth with
    | none => simp [and3, Scalar.truth_ofBool]
    | some bv => cases bv <;> simp [and3, Scalar.truth_ofBool]

end SharedHelpers

/-! ## Pass 1: `graph.expand-into` (`varLenExpandInto`) -/

/-- Split a `FROM` list of length ≥ 2 ending in `.item (.reach ..)` or `.item (.minDepthReach ..)`
into `(pre, reachItem, targetKey, srcKey)` with `pre ≠ []`. -/
private def geoSplitTrailingReach : List From → Option (List From × Item × List String × List Expr)
  | [] => none
  | [_] => none
  | f :: rest =>
    match rest.getLast? with
    | some (.item r@(.reach _ _ _ _ tk sk)) => some (f :: rest.dropLast, r, tk, sk)
    | some (.item r@(.minDepthReach _ _ _ _ tk sk)) => some (f :: rest.dropLast, r, tk, sk)
    | _ => none

private theorem geoGetLast?_split {β : Type} :
    ∀ (xs : List β) (x : β), xs.getLast? = some x → xs = xs.dropLast ++ [x]
  | [], _, h => by simp at h
  | [a], x, h => by simp at h; subst h; rfl
  | a :: b :: rest, x, h => by
    simp only [List.getLast?_cons_cons] at h
    have ih := geoGetLast?_split (b :: rest) x h
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.cons_append]
    exact congrArg (a :: ·) ih

private theorem geoSplitTrailingReach_spec :
    ∀ {froms : List From} {pre : List From} {r : Item} {tk : List String} {sk : List Expr},
      geoSplitTrailingReach froms = some (pre, r, tk, sk) →
      froms = pre ++ [.item r] ∧
        ((∃ et near far tt, r = .reach et near far tt tk sk) ∨
         (∃ et near far tt, r = .minDepthReach et near far tt tk sk))
  | [], _, _, _, _, h => by simp [geoSplitTrailingReach] at h
  | [_], _, _, _, _, h => by simp [geoSplitTrailingReach] at h
  | f :: g :: rest, pre, r, tk, sk, h => by
    simp only [geoSplitTrailingReach] at h
    cases hgl : (g :: rest).getLast? with
    | none => rw [hgl] at h; simp at h
    | some last =>
      rw [hgl] at h
      cases last with
      | leftJoin _ _ => simp at h
      | item i =>
        cases i with
        | reach et near far tt tk' sk' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          refine ⟨?_, Or.inl ⟨et, near, far, tt, rfl⟩⟩
          have happ := geoGetLast?_split (g :: rest) _ hgl
          simpa [List.cons_append] using congrArg (f :: ·) happ
        | minDepthReach et near far tt tk' sk' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          refine ⟨?_, Or.inr ⟨et, near, far, tt, rfl⟩⟩
          have happ := geoGetLast?_split (g :: rest) _ hgl
          simpa [List.cons_append] using congrArg (f :: ·) happ
        | _ => simp at h

/-- Check whether `filter` constrains at least one target key column `"t." ++ c` (`c ∈ tk`)
of the reachability item at `(lvl, pos)` via an equality with an outer/prior expression. -/
private def geoHasTargetBound (lvl pos : Nat) (tk : List String) (filter : List Expr) : Bool :=
  (filter.flatMap graphFlattenAnd).any fun
    | .cmp .eq (.col l p c) rhs =>
      l == lvl && p == pos && tk.any (fun k => "t." ++ k == c) && noRefExpr lvl pos rhs
    | .cmp .eq lhs (.col l p c) =>
      l == lvl && p == pos && tk.any (fun k => "t." ++ k == c) && noRefExpr lvl pos lhs
    | _ => false

/-- Remap `srcKey` of a `.reach` / `.minDepthReach` item when moving it into a correlated `EXISTS`. -/
private def geoRemapReachItem (lvl pos : Nat) : Item → Item
  | .reach et near far tt tk sk =>
    .reach et near far tt tk (exprsMapCols none (remapColToSemi lvl pos) 0 sk)
  | .minDepthReach et near far tt tk sk =>
    .minDepthReach et near far tt tk (exprsMapCols none (remapColToSemi lvl pos) 0 sk)
  | i => i

/-- One step of `graph.expand-into` on `SELECT DISTINCT`: rewrite a bounded-endpoint trailing
`.reach` / `.minDepthReach` (unreferenced in `SELECT items`) into a correlated `EXISTS` probe
with `LIMIT 1`. -/
private def geoExpandIntoDistinctStep (lvl : Nat) : Select → Select
  | q@(.mk true items froms filter none ord off lim) =>
    match geoSplitTrailingReach froms with
    | some (pre, rItem, tk, sk) =>
      let pos := width pre
      if geoHasTargetBound lvl pos tk filter &&
          itemsAllCols none (noRefPred lvl pos) 0 items &&
          exprsAllCols none (noRefPred lvl pos) 0 sk then
        let keepFilter := filter.filter (noRefExpr lvl pos)
        let semiFilter := filter.filter (fun e => !noRefExpr lvl pos e)
        let semiSub := Select.mk false [(.lit (.int 1), "_")]
          [.item (geoRemapReachItem lvl pos rItem)]
          (exprsMapCols none (remapColToSemi lvl pos) 0 semiFilter) none [] 0 (some 1)
        .mk true items pre (keepFilter ++ [.exists semiSub]) none ord off lim
      else q
    | none => q
  | q => q

/-- One step of `graph.expand-into` inside `EXISTS`: rewrite a bounded-endpoint trailing
`.reach` / `.minDepthReach` into a correlated `EXISTS` probe with `LIMIT 1`. -/
private def geoExpandIntoExistsStep (lvl : Nat) : Select → Select
  | q@(.mk _ _ froms filter none _ 0 lim) =>
    if lim == some 0 then q
    else
      match geoSplitTrailingReach froms with
      | some (pre, rItem, tk, sk) =>
        let pos := width pre
        if geoHasTargetBound lvl pos tk filter &&
            exprsAllCols none (noRefPred lvl pos) 0 sk then
          let keepFilter := filter.filter (noRefExpr lvl pos)
          let semiFilter := filter.filter (fun e => !noRefExpr lvl pos e)
          let semiSub := Select.mk false [(.lit (.int 1), "_")]
            [.item (geoRemapReachItem lvl pos rItem)]
            (exprsMapCols none (remapColToSemi lvl pos) 0 semiFilter) none [] 0 (some 1)
          .mk false [(.lit (.int 1), "_")] pre (keepFilter ++ [.exists semiSub]) none [] 0 (some 1)
        else q
      | none => q
  | q => q

/-- Full `graph.expand-into` pass (`varLenExpandInto`) over a SQL query. -/
def varLenExpandInto (q : Query) : Query :=
  geoRewriteExistsPass geoExpandIntoExistsStep geoExpandIntoDistinctStep q

theorem varLenExpandInto_outputNames (q : Query) :
    (varLenExpandInto q).outputNames = q.outputNames := by
  apply geoRewriteExistsPass_outputNames
  intro lvl s
  cases s with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases d with
    | false => rfl
    | true =>
      cases grp with
      | some _ => rfl
      | none =>
        simp only [geoExpandIntoDistinctStep]
        cases geoSplitTrailingReach froms with
        | none => rfl
        | some p => dsimp only; split <;> rfl

section ExpandIntoSound
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Stack relation for `noRefPred`: adding a row `r` at position `pos` of level `lvl`
does not affect any column reference satisfying `noRefPred lvl pos`. -/
private def GeoAppendRowRel (lvl pos : Nat) (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧ lvl < S₁.length ∧
  (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
  (∃ lv r, S₁[lvl]? = some lv ∧ S₂[lvl]? = some (lv ++ [r]) ∧ lv.length = pos)

private theorem geoAppendRowRel_spec (db : Tables α) (lvl pos : Nat) :
    MapColsSpec db none (noRefPred lvl pos) Expr.col (GeoAppendRowRel (α := α) lvl pos) where
  push := fun _ S₁ S₂ lv ⟨hlen, hlt, hne, lv0, r, h1, h2, hpos⟩ _ => by
    refine ⟨by simp [hlen], by simp; omega, fun l hl => ?_, lv0, r, ?_, ?_, hpos⟩
    · by_cases hl' : l < S₁.length
      · rw [List.getElem?_append_left hl', List.getElem?_append_left (hlen ▸ hl')]
        exact hne l hl
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
    · rw [List.getElem?_append_left hlt]; exact h1
    · rw [List.getElem?_append_left (hlen ▸ hlt)]; exact h2
  onStop := fun _ _ _ _ h => by simp at h
  onCol := fun _ S₁ S₂ _ _ l p c ⟨_, _, hne, lv0, r, h1, h2, hpos⟩ _ hp => by
    simp only [evalExpr]
    unfold lookupCol
    by_cases hl : l = lvl
    · subst hl
      rw [h1, h2]
      dsimp only
      simp [noRefPred] at hp
      by_cases hlt : p < lv0.length
      · rw [List.getElem?_append_left hlt]
      · have hgt : lv0.length < p := by omega
        rw [List.getElem?_eq_none (by simp; omega),
            List.getElem?_eq_none (by omega)]
    · rw [hne l hl]

/-- Stack relation for remapping `srcKey` when moving a reachability item from `(lvl, pos)`
into a correlated `EXISTS` subquery at level `lvl + 1`. -/
private def GeoSrcKeyRel (lvl : Nat) (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₂.length = S₁.length + 1 ∧ lvl < S₁.length ∧
  (∀ l, l ≤ lvl → S₁[l]? = S₂[l]?) ∧
  (∀ l, lvl < l → S₁[l]? = S₂[l + 1]?)

private theorem geoSrcKeyRel_spec (db : Tables α) (lvl pos : Nat) :
    MapColsSpec db none (noRefPred lvl pos) (remapColToSemi lvl pos)
      (GeoSrcKeyRel (α := α) lvl) where
  push := fun _ S₁ S₂ lv ⟨hlen, hlt, hle, hgt⟩ _ => by
    refine ⟨by simp [hlen], by simp; omega, fun l hl => ?_, fun l hl => ?_⟩
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact hle l hl
    · by_cases hlt1 : l < S₁.length
      · rw [List.getElem?_append_left hlt1, List.getElem?_append_left (by omega)]
        exact hgt l hl
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        have : l + 1 - S₂.length = l - S₁.length := by omega
        rw [this]
  onStop := fun _ _ _ _ h => by simp at h
  onCol := fun _ S₁ S₂ _ _ l p c ⟨_, _, hle, hgt⟩ _ hp => by
    unfold remapColToSemi
    by_cases hlt : l < lvl
    · simp only [hlt, ↓reduceIte, evalExpr, lookupCol, hle l (by omega)]
    · by_cases heq : l = lvl
      · subst heq
        simp [noRefPred] at hp
        have hbeq : (p == pos) = false := by simp [hp]
        simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, Bool.true_and, hbeq, Bool.false_eq_true,
          evalExpr, lookupCol, hle l (Nat.le_refl _)]
      · have hgt' : lvl < l := by omega
        have hbeq : (l == lvl) = false := by simp [heq]
        simp only [hlt, ↓reduceIte, hbeq, Bool.false_eq_true, evalExpr, lookupCol, hgt l hgt']

/-- Stack relation for remapping `semiFilter` when moving a reachability item from `(lvl, pos)`
into a correlated `EXISTS` subquery at level `lvl + 1`. -/
private def GeoSemiRel (lvl pos : Nat) (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₂.length = S₁.length + 1 ∧ lvl < S₁.length ∧
  (∀ l, l < lvl → S₁[l]? = S₂[l]?) ∧
  (∀ l, lvl < l → S₁[l]? = S₂[l + 1]?) ∧
  (∃ lv r, S₁[lvl]? = some (lv ++ [r]) ∧ S₂[lvl]? = some lv ∧
    S₂[lvl + 1]? = some [r] ∧ lv.length = pos)

private theorem geoSemiRel_spec (db : Tables α) (lvl pos : Nat) :
    MapColsSpec db none (fun _ _ _ => true) (remapColToSemi lvl pos)
      (GeoSemiRel (α := α) lvl pos) where
  push := fun _ S₁ S₂ x ⟨hlen, hlt, hlt_eq, hgt_eq, lv, r, h1, h2, h3, hpos⟩ _ => by
    refine ⟨by simp [hlen], by simp; omega, fun l hl => ?_, fun l hl => ?_,
      lv, r, ?_, ?_, ?_, hpos⟩
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact hlt_eq l hl
    · by_cases hlt1 : l < S₁.length
      · rw [List.getElem?_append_left hlt1, List.getElem?_append_left (by omega)]
        exact hgt_eq l hl
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        have : l + 1 - S₂.length = l - S₁.length := by omega
        rw [this]
    · rw [List.getElem?_append_left hlt]; exact h1
    · rw [List.getElem?_append_left (by omega)]; exact h2
    · rw [List.getElem?_append_left (by omega)]; exact h3
  onStop := fun _ _ _ _ h => by simp at h
  onCol := fun _ S₁ S₂ _ _ l p c ⟨_, _, hlt_eq, hgt_eq, lv, r, h1, h2, h3, hpos⟩ _ _ => by
    unfold remapColToSemi
    by_cases hlt : l < lvl
    · simp only [hlt, ↓reduceIte, evalExpr, lookupCol, hlt_eq l hlt]
    · by_cases heq : l = lvl
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, Bool.true_and]
        by_cases hp : p = pos
        · subst hp
          simp only [beq_self_eq_true, ↓reduceIte, evalExpr, lookupCol, h1, h3]
          rw [← hpos, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        · have hbeq : (p == pos) = false := by simp [hp]
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol, h1, h2]
          by_cases hplt : p < lv.length
          · rw [List.getElem?_append_left hplt]
          · rw [List.getElem?_eq_none (by omega),
                List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega)]
      · have hgt' : lvl < l := by omega
        have hbeq : (l == lvl) = false := by simp [heq]
        simp only [hlt, ↓reduceIte, hbeq, Bool.false_eq_true, evalExpr, lookupCol, hgt_eq l hgt']

private theorem geoEvalItem_remapReach (db : Tables α) (S : Stack α) (lv : Level α)
    {rItem : Item} {tk : List String} {sk : List Expr}
    (hr : (∃ et near far tt, rItem = .reach et near far tt tk sk) ∨
          (∃ et near far tt, rItem = .minDepthReach et near far tt tk sk))
    (hsk : exprsAllCols none (noRefPred S.length lv.length) 0 sk = true) :
    evalItem db (S ++ [lv]) [] (geoRemapReachItem S.length lv.length rItem) =
      evalItem db S lv rItem := by
  have hrel : GeoSrcKeyRel (α := α) S.length 0 (S ++ [lv]) (S ++ [lv] ++ [[]]) := by
    refine ⟨by simp, by simp, fun l hl => ?_, fun l hl => ?_⟩
    · exact (List.getElem?_append_left (by simp; omega)).symm
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have hvals : evalValues db ((S ++ [lv]) ++ [[]]) []
      (exprsMapCols none (remapColToSemi S.length lv.length) 0 sk) =
      evalValues db (S ++ [lv]) [] sk :=
    evalValues_mapCols (geoSrcKeyRel_spec db S.length lv.length) hrel .nil sk hsk
  rcases hr with ⟨et, near, far, tt, rfl⟩ | ⟨et, near, far, tt, rfl⟩
  · simp only [geoRemapReachItem, evalItem, hvals]
  · simp only [geoRemapReachItem, evalItem, hvals]

private theorem geoHoldsAll_filter_split (db : Tables α) (T : Stack α) (p : Expr → Bool) :
    ∀ fs : List Expr,
      holdsAll db T fs = (holdsAll db T (fs.filter p) && holdsAll db T (fs.filter fun e => !p e))
  | [] => rfl
  | e :: rest => by
    simp only [List.filter_cons, holdsAll]
    cases p e <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, holdsAll]
    · rw [geoHoldsAll_filter_split db T p rest]
      simp [Bool.and_left_comm]
    · rw [geoHoldsAll_filter_split db T p rest, Bool.and_assoc]

private theorem geoSemiSub_isEmpty_iff (db : Tables α) (S : Stack α) (lv : Level α)
    {rItem : Item} {tk : List String} {sk : List Expr} (semiFilter : List Expr)
    (hr : (∃ et near far tt, rItem = .reach et near far tt tk sk) ∨
          (∃ et near far tt, rItem = .minDepthReach et near far tt tk sk))
    (hsk : exprsAllCols none (noRefPred S.length lv.length) 0 sk = true) :
    let semiSub := Select.mk false [(.lit (.int 1), "_")]
      [.item (geoRemapReachItem S.length lv.length rItem)]
      (exprsMapCols none (remapColToSemi S.length lv.length) 0 semiFilter) none [] 0 (some 1)
    (!(evalSelect db (S ++ [lv]) semiSub).isEmpty) =
      (evalItem db S lv rItem).any fun row => holdsAll db (S ++ [lv ++ [row]]) semiFilter := by
  intro semiSub
  have hitem := geoEvalItem_remapReach db S lv hr hsk
  have hfilt : ∀ row ∈ evalItem db S lv rItem,
      holdsAll db ((S ++ [lv]) ++ [[row]])
        (exprsMapCols none (remapColToSemi S.length lv.length) 0 semiFilter) =
      holdsAll db (S ++ [lv ++ [row]]) semiFilter := by
    intro row _
    have hrel : GeoSemiRel (α := α) S.length lv.length 0
        (S ++ [lv ++ [row]]) ((S ++ [lv]) ++ [[row]]) := by
      refine ⟨by simp, by simp, fun l hl => ?_, fun l hl => ?_, lv, row, ?_, ?_, ?_, rfl⟩
      · rw [List.getElem?_append_left hl, List.getElem?_append_left (by simp; omega),
            List.getElem?_append_left hl]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      · rw [List.getElem?_append_left (by simp), List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self]; rfl
      · rw [List.getElem?_append_right (by simp)]; simp
    rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
    exact congrArg (·.all isTrue)
      (evalValues_mapCols (geoSemiRel_spec db S.length lv.length) hrel .nil semiFilter
        (geoExprs_allCols_true none 0 semiFilter))
  have hempty : (evalSelect db (S ++ [lv]) semiSub).isEmpty =
      ((evalItem db S lv rItem).filter fun row =>
        holdsAll db (S ++ [lv ++ [row]]) semiFilter).isEmpty := by
    simp only [semiSub, evalSelect, evalFroms, List.flatMap_singleton, List.nil_append,
      hitem, orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte]
    have hlen : ∀ (xs : List (OutRow α)), (xs.take 1).isEmpty = xs.isEmpty := by
      intro xs; cases xs <;> rfl
    rw [hlen]
    have hmap : ∀ {β γ : Type} (f : β → γ) (xs : List β), (xs.map f).isEmpty = xs.isEmpty :=
      fun _ xs => by cases xs <;> rfl
    rw [hmap, hmap, List.filter_map, hmap]
    have heq : List.filter
        ((fun lv' => holdsAll db ((S ++ [lv]) ++ [lv'])
          (exprsMapCols none (remapColToSemi S.length lv.length) 0 semiFilter)) ∘ (fun r => [r]))
        (evalItem db S lv rItem) =
        (evalItem db S lv rItem).filter fun row =>
          holdsAll db (S ++ [lv ++ [row]]) semiFilter :=
      List.filter_congr fun row hrow => by
        simp only [Function.comp_apply]
        exact hfilt row hrow
    rw [heq]
  rw [hempty]
  cases h : (evalItem db S lv rItem).filter (fun row => holdsAll db (S ++ [lv ++ [row]]) semiFilter) with
  | nil =>
    simp only [List.isEmpty_nil, Bool.not_true]
    symm
    apply Bool.eq_false_iff.mpr
    intro hany
    obtain ⟨r, hr, hp⟩ := List.any_eq_true.mp hany
    have : r ∈ ([] : List (Row α)) := h ▸ List.mem_filter.mpr ⟨hr, hp⟩
    simp at this
  | cons r rs =>
    simp only [List.isEmpty_cons, Bool.not_false]
    symm
    have hmem : r ∈ (evalItem db S lv rItem).filter (fun row => holdsAll db (S ++ [lv ++ [row]]) semiFilter) :=
      h ▸ List.mem_cons_self ..
    obtain ⟨hr, hp⟩ := List.mem_filter.mp hmem
    exact List.any_eq_true.mpr ⟨r, hr, hp⟩

private theorem geoExprsAllCols_filter (p : Nat → Nat → String → Bool) (f : Expr → Bool) :
    ∀ (es : List Expr), (∀ e ∈ es, f e = true → e.allCols none p 0 = true) →
      exprsAllCols none p 0 (es.filter f) = true
  | [], _ => rfl
  | e :: rest, h => by
    simp only [List.filter_cons]
    split
    · rename_i he
      simp only [exprsAllCols, Bool.and_eq_true]
      exact ⟨h e (List.mem_cons_self ..) he,
        geoExprsAllCols_filter p f rest fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    · exact geoExprsAllCols_filter p f rest fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem geoExpandIntoDistinctStep_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (geoExpandIntoDistinctStep S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases d with
    | false => rfl
    | true =>
      cases grp with
      | some _ => rfl
      | none =>
        simp only [geoExpandIntoDistinctStep]
        cases hsp : geoSplitTrailingReach froms with
        | none => rfl
        | some p =>
          obtain ⟨pre, rItem, tk, sk⟩ := p
          dsimp only
          split
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨⟨_, hitems⟩, hsk⟩ := hcond
            obtain ⟨hfroms, hr⟩ := geoSplitTrailingReach_spec hsp
            subst hfroms
            unfold evalSelect
            apply congrArg (fun out => window off lim (orderRows ord out))
            simp only [↓reduceIte, evalFroms_append, evalFroms, List.flatMap_singleton]
            let keepFilter := filter.filter (noRefExpr S.length (width pre))
            let semiFilter := filter.filter fun e => !noRefExpr S.length (width pre) e
            let semiSub := Select.mk false [(.lit (.int 1), "_")]
              [.item (geoRemapReachItem S.length (width pre) rItem)]
              (exprsMapCols none (remapColToSemi S.length (width pre)) 0 semiFilter)
              none [] 0 (some 1)
            have hkeep_all : exprsAllCols none (noRefPred S.length (width pre)) 0 keepFilter = true :=
              geoExprsAllCols_filter _ _ filter fun _ _ he => he
            -- Rewrite LHS and RHS as flatMap over `evalFroms db S pre [[]]`
            have hlhs :
                (((evalFroms db S pre [[]]).filter fun lv =>
                    holdsAll db (S ++ [lv]) (keepFilter ++ [.exists semiSub])).map
                  fun lv => (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2 items) =
                (evalFroms db S pre [[]]).flatMap fun lv =>
                  if holdsAll db (S ++ [lv]) keepFilter && !(evalSelect db (S ++ [lv]) semiSub).isEmpty
                  then [evalItems db (S ++ [lv]) [lv] items] else [] := by
              rw [List.map_map]
              clear hitems hsk hr hkeep_all
              induction evalFroms db S pre [[]] with
              | nil => rfl
              | cons lv lvs ih =>
                have hcond : holdsAll db (S ++ [lv]) (keepFilter ++ [.exists semiSub]) =
                    (holdsAll db (S ++ [lv]) keepFilter && !(evalSelect db (S ++ [lv]) semiSub).isEmpty) := by
                  simp [holdsAll_append, holdsAll_single, evalExpr, isTrue, boolCell, truthOf,
                    Scalar.truth_ofBool]
                simp only [List.filter_cons, List.flatMap_cons, hcond]
                cases holdsAll db (S ++ [lv]) keepFilter && !(evalSelect db (S ++ [lv]) semiSub).isEmpty <;>
                  simp [ih]
            have hrhs :
                ((((evalFroms db S pre [[]]).flatMap fun lv =>
                    (evalItem db S lv rItem).map fun row => lv ++ [row]).filter fun lv =>
                      holdsAll db (S ++ [lv]) filter).map
                  fun lv => (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2 items) =
                (evalFroms db S pre [[]]).flatMap fun lv =>
                  ((evalItem db S lv rItem).filter fun row =>
                    holdsAll db (S ++ [lv ++ [row]]) filter).map fun row =>
                      evalItems db (S ++ [lv ++ [row]]) [lv ++ [row]] items := by
              rw [List.map_map, List.filter_flatMap, List.map_flatMap]
              congr 1; funext lv
              rw [List.filter_map, List.map_map]
              rfl
            rw [hlhs, hrhs]
            apply geoUniqueBy_id_flatMap_congr
            intro lv hlv
            have hlv_len : lv.length = width pre := by
              simpa using evalFroms_width_eq db S pre 0 [[]] (by simp) lv hlv
            have hrel : ∀ row, GeoAppendRowRel (α := α) S.length (width pre) 0
                (S ++ [lv]) (S ++ [lv ++ [row]]) := fun row => by
              refine ⟨by simp, by simp, fun l hl => ?_, lv, row, ?_, ?_, hlv_len⟩
              · by_cases hlt : l < S.length
                · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
                · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
              · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
              · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
            have hkeep_eq : ∀ row,
                holdsAll db (S ++ [lv ++ [row]]) keepFilter = holdsAll db (S ++ [lv]) keepFilter := by
              intro row
              rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
              have hvals := evalValues_mapCols (geoAppendRowRel_spec db S.length (width pre))
                (hrel row) .nil keepFilter hkeep_all
              rw [exprsMapCols_id] at hvals
              exact congrArg (·.all isTrue) hvals
            have hitems_eq : ∀ row,
                evalItems db (S ++ [lv ++ [row]]) [lv ++ [row]] items =
                  evalItems db (S ++ [lv]) [lv] items := by
              intro row
              have hgrp : Forall2 (fun l1 l2 => GeoAppendRowRel (α := α) S.length (width pre) 0
                  ((S ++ [lv]).dropLast ++ [l1]) ((S ++ [lv ++ [row]]).dropLast ++ [l2]))
                  [lv] [lv ++ [row]] := by
                simp only [List.dropLast_concat]
                exact .cons (hrel row) .nil
              have hi := evalItems_mapCols (geoAppendRowRel_spec db S.length (width pre))
                (hrel row) hgrp items hitems
              rw [itemsMapCols_id] at hi
              exact hi
            have hsemi := hlv_len ▸ geoSemiSub_isEmpty_iff db S lv semiFilter hr (hlv_len ▸ hsk)
            have huniq_const : ∀ (x : OutRow α) (n : Nat),
                uniqueBy id (List.replicate (n + 1) x) = [x] := by
              intro x n
              induction n with
              | zero => rfl
              | succ m ih =>
                rw [List.replicate_succ]
                simp only [uniqueBy]
                have hmem : (List.replicate (m + 1) x).any (fun y => decide (id y = id x)) = true :=
                  List.any_eq_true.mpr ⟨x, List.mem_replicate.mpr ⟨by omega, rfl⟩, by simp⟩
                simp only [hmem, ↓reduceIte]
                exact ih
            have hfilt_eq :
                ((evalItem db S lv rItem).filter fun row =>
                  holdsAll db (S ++ [lv ++ [row]]) filter).map
                  (fun row => evalItems db (S ++ [lv ++ [row]]) [lv ++ [row]] items) =
                List.replicate
                  ((evalItem db S lv rItem).filter fun row =>
                    holdsAll db (S ++ [lv]) keepFilter &&
                      holdsAll db (S ++ [lv ++ [row]]) semiFilter).length
                  (evalItems db (S ++ [lv]) [lv] items) := by
              have h1 : (evalItem db S lv rItem).filter (fun row => holdsAll db (S ++ [lv ++ [row]]) filter) =
                  (evalItem db S lv rItem).filter (fun row =>
                    holdsAll db (S ++ [lv]) keepFilter && holdsAll db (S ++ [lv ++ [row]]) semiFilter) :=
                List.filter_congr fun row _ => by
                  rw [geoHoldsAll_filter_split db (S ++ [lv ++ [row]]) (noRefExpr S.length (width pre)) filter,
                      hkeep_eq row]
              rw [h1]
              have hmap : ∀ (xs : List (Row α)) (c : OutRow α),
                  (xs.map fun _ => c) = List.replicate xs.length c := by
                intro xs c; induction xs with
                | nil => rfl
                | cons _ _ ih => simp [List.replicate_succ, ih]
              rw [List.map_congr_left fun row _ => hitems_eq row, hmap]
            dsimp only [semiSub]
            rw [hfilt_eq, hsemi]
            cases hk : holdsAll db (S ++ [lv]) keepFilter with
            | false =>
              have hnil : ((evalItem db S lv rItem).filter fun _ => false) = [] := by
                rw [List.filter_eq_nil_iff]; intro _ _; simp
              simp [hnil]
            | true =>
              simp only [Bool.true_and]
              cases hany : ((evalItem db S lv rItem).any fun row =>
                  holdsAll db (S ++ [lv ++ [row]]) semiFilter) with
              | false =>
                have hnil : ((evalItem db S lv rItem).filter fun row =>
                    holdsAll db (S ++ [lv ++ [row]]) semiFilter) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro row hrow
                  have := List.any_eq_false.mp hany row hrow
                  simpa using this
                simp [hnil]
              | true =>
                obtain ⟨row, hrow, hpred⟩ := List.any_eq_true.mp hany
                have hpos : 0 < ((evalItem db S lv rItem).filter fun row =>
                    holdsAll db (S ++ [lv ++ [row]]) semiFilter).length :=
                  List.length_pos_of_mem (List.mem_filter.mpr ⟨hrow, hpred⟩)
                cases hlen : ((evalItem db S lv rItem).filter fun row =>
                    holdsAll db (S ++ [lv ++ [row]]) semiFilter).length with
                | zero => omega
                | succ m => simp [huniq_const, uniqueBy]
          · rfl

private theorem geoExpandIntoExistsStep_isEmpty (db : Tables α) (S : Stack α) (q : Select) :
    (evalSelect db S (geoExpandIntoExistsStep S.length q)).isEmpty = (evalSelect db S q).isEmpty := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      cases off with
      | succ _ => rfl
      | zero =>
        simp only [geoExpandIntoExistsStep]
        split
        · rfl
        · rename_i hlim
          cases hsp : geoSplitTrailingReach froms with
          | none => rfl
          | some p =>
            obtain ⟨pre, rItem, tk, sk⟩ := p
            dsimp only
            split
            · rename_i hcond
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨_, hsk⟩ := hcond
              obtain ⟨hfroms, hr⟩ := geoSplitTrailingReach_spec hsp
              subst hfroms
              let keepFilter := filter.filter (noRefExpr S.length (width pre))
              let semiFilter := filter.filter fun e => !noRefExpr S.length (width pre) e
              let semiSub := Select.mk false [(.lit (.int 1), "_")]
                [.item (geoRemapReachItem S.length (width pre) rItem)]
                (exprsMapCols none (remapColToSemi S.length (width pre)) 0 semiFilter)
                none [] 0 (some 1)
              have hkeep_all : exprsAllCols none (noRefPred S.length (width pre)) 0 keepFilter = true :=
                geoExprsAllCols_filter _ _ filter fun _ _ he => he
              have hsel_empty : ∀ (d' : Bool) (its' : List (Expr × String)) (fs' : List From)
                  (flt' : List Expr) (ord' : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
                  (lim' : Option Nat), lim' ≠ some 0 →
                  (evalSelect db S (.mk d' its' fs' flt' none ord' 0 lim')).isEmpty =
                  ((evalFroms db S fs' [[]]).filter fun lv => holdsAll db (S ++ [lv]) flt').isEmpty := by
                intro d' its' fs' flt' ord' lim' hlim'
                unfold evalSelect
                rw [isEmpty_window]
                have hlim_false : (lim' == some 0) = false := by simp [hlim']
                rw [hlim_false, Bool.or_false, orderRows, length_sortBy]
                have hlen0 : ∀ {β : Type} (xs : List β), decide (xs.length ≤ 0) = xs.isEmpty := by
                  intro β xs; cases xs <;> rfl
                have hmap : ∀ {β γ : Type} (f : β → γ) (xs : List β), (xs.map f).isEmpty = xs.isEmpty :=
                  fun _ xs => by cases xs <;> rfl
                rw [hlen0]
                cases d'
                · simp [hmap]
                · simp [geoIsEmpty_uniqueBy_id, hmap]
              have hlim_ne : lim ≠ some 0 := by simpa using hlim
              rw [hsel_empty false _ _ _ _ (some 1) (by decide),
                  hsel_empty d items _ filter ord lim hlim_ne]
              simp only [evalFroms_append, evalFroms, List.flatMap_singleton, List.filter_flatMap]
              apply Bool.eq_iff_iff.mpr
              simp only [List.isEmpty_iff, List.filter_eq_nil_iff, List.flatMap_eq_nil_iff,
                List.mem_map, not_exists, not_and]
              constructor
              · intro h lv hlv lv' hlv' hf
                obtain ⟨row, hrow, rfl⟩ := hlv'
                have hlv_len : lv.length = width pre := by
                  simpa using evalFroms_width_eq db S pre 0 [[]] (by simp) lv hlv
                have hrel : GeoAppendRowRel (α := α) S.length (width pre) 0
                    (S ++ [lv]) (S ++ [lv ++ [row]]) := by
                  refine ⟨by simp, by simp, fun l hl => ?_, lv, row, ?_, ?_, hlv_len⟩
                  · by_cases hlt : l < S.length
                    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
                    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
                  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                have hkeep_eq : holdsAll db (S ++ [lv ++ [row]]) keepFilter =
                    holdsAll db (S ++ [lv]) keepFilter := by
                  rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
                  have hvals := evalValues_mapCols (geoAppendRowRel_spec db S.length (width pre))
                    hrel .nil keepFilter hkeep_all
                  rw [exprsMapCols_id] at hvals
                  exact congrArg (·.all isTrue) hvals
                have hsemi := hlv_len ▸ geoSemiSub_isEmpty_iff db S lv semiFilter hr (hlv_len ▸ hsk)
                rw [geoHoldsAll_filter_split db (S ++ [lv ++ [row]]) (noRefExpr S.length (width pre)) filter,
                    Bool.and_eq_true, hkeep_eq] at hf
                have hany : ((evalItem db S lv rItem).any fun r =>
                    holdsAll db (S ++ [lv ++ [r]]) semiFilter) = true :=
                  List.any_eq_true.mpr ⟨row, hrow, hf.2⟩
                have hcontra := h lv hlv
                have hcond : holdsAll db (S ++ [lv]) (keepFilter ++ [.exists semiSub]) =
                    (holdsAll db (S ++ [lv]) keepFilter && !(evalSelect db (S ++ [lv]) semiSub).isEmpty) := by
                  simp [holdsAll_append, holdsAll_single, evalExpr, isTrue, boolCell, truthOf,
                    Scalar.truth_ofBool]
                dsimp only [semiSub] at hsemi
                rw [hcond, hf.1, hsemi, hany] at hcontra
                exact hcontra rfl
              · intro h lv hlv hf
                have hlv_len : lv.length = width pre := by
                  simpa using evalFroms_width_eq db S pre 0 [[]] (by simp) lv hlv
                have hsemi := hlv_len ▸ geoSemiSub_isEmpty_iff db S lv semiFilter hr (hlv_len ▸ hsk)
                have hcond : holdsAll db (S ++ [lv]) (keepFilter ++ [.exists semiSub]) =
                    (holdsAll db (S ++ [lv]) keepFilter && !(evalSelect db (S ++ [lv]) semiSub).isEmpty) := by
                  simp [holdsAll_append, holdsAll_single, evalExpr, isTrue, boolCell, truthOf,
                    Scalar.truth_ofBool]
                dsimp only [semiSub] at hsemi
                rw [hcond, hsemi, Bool.and_eq_true, List.any_eq_true] at hf
                obtain ⟨hkeep, row, hrow, hsf⟩ := hf
                have hrel : GeoAppendRowRel (α := α) S.length (width pre) 0
                    (S ++ [lv]) (S ++ [lv ++ [row]]) := by
                  refine ⟨by simp, by simp, fun l hl => ?_, lv, row, ?_, ?_, hlv_len⟩
                  · by_cases hlt : l < S.length
                    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
                    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
                  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                have hkeep_eq : holdsAll db (S ++ [lv ++ [row]]) keepFilter =
                    holdsAll db (S ++ [lv]) keepFilter := by
                  rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
                  have hvals := evalValues_mapCols (geoAppendRowRel_spec db S.length (width pre))
                    hrel .nil keepFilter hkeep_all
                  rw [exprsMapCols_id] at hvals
                  exact congrArg (·.all isTrue) hvals
                have hfilt_true : holdsAll db (S ++ [lv ++ [row]]) filter = true := by
                  rw [geoHoldsAll_filter_split db (S ++ [lv ++ [row]]) (noRefExpr S.length (width pre)) filter,
                      hkeep_eq, hkeep, hsf]; rfl
                exact h lv hlv (lv ++ [row]) ⟨row, hrow, rfl⟩ hfilt_true
            · rfl

theorem varLenExpandInto_sound (db : Tables α) (q : Query) :
    evalQuery db (varLenExpandInto q) = evalQuery db q :=
  geoRewriteExistsPass_sound db geoExpandIntoExistsStep geoExpandIntoDistinctStep
    (geoExpandIntoExistsStep_isEmpty db)
    (geoExpandIntoDistinctStep_sound db) q

end ExpandIntoSound

/-! ## Pass 2: `graph.expand-order` (`graphExpandOrderChooser`) -/

/-- Estimate the average degree / fan-out of an edge table `tbl` from `Mapping.edges` and
`Statistics.relationships`. Returns `none` if `tbl` is not a mapped edge table or has no stats. -/
private def geoRelFanout (m : Mapping) (stats : Statistics) (tbl : String) : Option Float :=
  match m.edges.find? (·.table == tbl) with
  | none => none
  | some em =>
    match stats.relationships.find? (·.relationship == em.relationship) with
    | none => none
    | some rs =>
      match rs.edges with
      | none => none
      | some e =>
        let ef := e.toFloat
        let outDeg? := rs.sources.map fun s => ef / (max 1 s).toFloat
        let inDeg? := rs.targets.map fun t => ef / (max 1 t).toFloat
        match outDeg?, inDeg? with
        | some o, some i => some (min o i)
        | some o, none => some o
        | none, some i => some i
        | none, none => some ef

/-- Expansion cost of joining table `idx` next given already-placed table indices `placed`:
combines relationship fan-out (for edge tables) with post-filter cardinality (for node tables),
and strongly prefers tables connected by an equi-join edge to `placed` (avoiding Cartesian joins). -/
private def geoExpandCost (m : Mapping) (stats : Statistics) (site : JoinSite)
    (edges : List (Nat × Nat)) (placed : List Nat) (idx : Nat) : Float :=
  let tbl := site.tables[idx]?.getD ""
  let baseCost : Float :=
    match geoRelFanout m stats tbl with
    | some fan => fan
    | none => estTableCard stats tbl site.filter site.lvl idx
  let connected := placed.any fun p =>
    edges.any fun (a, b) => (a == p && b == idx) || (a == idx && b == p)
  if connected then baseCost else baseCost + 1.0e12

/-- Greedy minimum-cost ordering of `rem`, accumulating chosen indices in reverse in `acc`. -/
private def geoGreedyOrder (score : List Nat → Nat → Float) :
    Nat → List Nat → List Nat → List Nat
  | 0, acc, rem => acc.reverse ++ rem
  | _, acc, [] => acc.reverse
  | fuel + 1, acc, r :: rs =>
    let best := rs.foldl (fun b x => if score acc x < score acc b then x else b) r
    geoGreedyOrder score fuel (best :: acc) ((r :: rs).erase best)

/-- Graph-aware `JoinChooser` combining `graph.anchor` (`chooseAnchor`) with relationship
degree/fan-out statistics (`Statistics.relationships`) to order multi-hop expansions while
minimizing intermediate fan-out. -/
def graphExpandOrderChooser (m : Mapping) (stats : Statistics) : JoinChooser := fun site =>
  let n := site.tables.length
  if n ≤ 1 then List.range n
  else
    let anchor := chooseAnchor stats site.tables site.filter site.lvl
    if anchor < n then
      let edges := extractEquiJoinEdges (some site.lvl) site.filter
      let rem := (List.range n).erase anchor
      geoGreedyOrder (geoExpandCost m stats site edges) rem.length [anchor] rem
    else
      List.range n

private theorem geoFoldl_best_mem (score : Nat → Float) :
    ∀ (rs : List Nat) (init : Nat),
      rs.foldl (fun b x => if score x < score b then x else b) init ∈ init :: rs
  | [], init => List.mem_cons_self ..
  | x :: xs, init => by
    simp only [List.foldl_cons]
    split
    · exact List.mem_cons_of_mem init (geoFoldl_best_mem score xs x)
    · have h := geoFoldl_best_mem score xs init
      rcases List.mem_cons.mp h with heq | hxs
      · rw [heq]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem init (List.mem_cons_of_mem x hxs)

private theorem geoGreedyOrder_perm (score : List Nat → Nat → Float) :
    ∀ (fuel : Nat) (acc rem : List Nat),
      (geoGreedyOrder score fuel acc rem).Perm (acc.reverse ++ rem)
  | 0, acc, rem => by simp [geoGreedyOrder]
  | _ + 1, acc, [] => by simp [geoGreedyOrder]
  | fuel + 1, acc, r :: rs => by
    simp only [geoGreedyOrder]
    let best := rs.foldl (fun b x => if score acc x < score acc b then x else b) r
    have hmem : best ∈ r :: rs := geoFoldl_best_mem (score acc) rs r
    have ih := geoGreedyOrder_perm score fuel (best :: acc) ((r :: rs).erase best)
    refine ih.trans ?_
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact List.Perm.append_left acc.reverse (List.perm_cons_erase hmem).symm

/-- **`graphExpandOrderChooser_perm`**: `graphExpandOrderChooser` always produces a valid
permutation of `List.range site.tables.length`, so `joinOrderExists_sound` and
`joinOrderTop_answers` apply directly. -/
theorem graphExpandOrderChooser_perm (m : Mapping) (stats : Statistics) (site : JoinSite) :
    (graphExpandOrderChooser m stats site).Perm (List.range site.tables.length) := by
  unfold graphExpandOrderChooser
  dsimp only
  split
  · exact .refl _
  · split
    · rename_i _ ha
      have hmem : chooseAnchor stats site.tables site.filter site.lvl ∈
          List.range site.tables.length := List.mem_range.mpr ha
      have h1 := geoGreedyOrder_perm
        (geoExpandCost m stats site (extractEquiJoinEdges (some site.lvl) site.filter))
        ((List.range site.tables.length).erase (chooseAnchor stats site.tables site.filter site.lvl)).length
        [chooseAnchor stats site.tables site.filter site.lvl]
        ((List.range site.tables.length).erase (chooseAnchor stats site.tables site.filter site.lvl))
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at h1
      exact h1.trans (List.perm_cons_erase hmem).symm
    · exact .refl _

/-! ## Pass 3: `graph.edge-multiplicity-collapse` (`edgeMultiplicityCollapse`) -/

mutual
private def geoCollectColsExpr (lvl pos : Nat) : Expr → List String
  | .col l p c => if l == lvl && p == pos then [c] else []
  | .lit _ | .countStar => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    geoCollectColsExpr lvl pos a ++ geoCollectColsExpr lvl pos b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
    geoCollectColsExpr lvl pos a
  | .caseWhen arms e => geoCollectColsArms lvl pos arms ++ geoCollectColsExpr lvl pos e
  | .array xs | .fn _ xs => geoCollectColsExprs lvl pos xs
  | .exists q | .sub q => geoCollectColsSelect lvl pos q

private def geoCollectColsArms (lvl pos : Nat) : List (Expr × Expr) → List String
  | [] => []
  | (c, v) :: rest =>
    geoCollectColsExpr lvl pos c ++ geoCollectColsExpr lvl pos v ++ geoCollectColsArms lvl pos rest

private def geoCollectColsExprs (lvl pos : Nat) : List Expr → List String
  | [] => []
  | e :: rest => geoCollectColsExpr lvl pos e ++ geoCollectColsExprs lvl pos rest

private def geoCollectColsExprLists (lvl pos : Nat) : List (List Expr) → List String
  | [] => []
  | xs :: rest => geoCollectColsExprs lvl pos xs ++ geoCollectColsExprLists lvl pos rest

private def geoCollectColsNamedExprs (lvl pos : Nat) : List (String × Expr) → List String
  | [] => []
  | (_, e) :: rest => geoCollectColsExpr lvl pos e ++ geoCollectColsNamedExprs lvl pos rest

private def geoCollectColsKeyFilters (lvl pos : Nat) : List (Nat × Expr) → List String
  | [] => []
  | (_, e) :: rest => geoCollectColsExpr lvl pos e ++ geoCollectColsKeyFilters lvl pos rest

private def geoCollectColsItems (lvl pos : Nat) : List (Expr × String) → List String
  | [] => []
  | (e, _) :: rest => geoCollectColsExpr lvl pos e ++ geoCollectColsItems lvl pos rest

private def geoCollectColsItem (lvl pos : Nat) : Item → List String
  | .table _ | .windowAgg .. => []
  | .derived q | .lateral q => geoCollectColsSelect lvl pos q
  | .unnest e => geoCollectColsExpr lvl pos e
  | .reach _ _ _ _ _ sk | .minDepthReach _ _ _ _ _ sk => geoCollectColsExprs lvl pos sk
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
    geoCollectColsExprs lvl pos sk ++ geoCollectColsNamedExprs lvl pos sc ++
    geoCollectColsExprLists lvl pos prior ++ geoCollectColsKeyFilters lvl pos kf
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf =>
    geoCollectColsSelect lvl pos seed ++ geoCollectColsKeyFilters lvl pos kf

private def geoCollectColsItemList (lvl pos : Nat) : List Item → List String
  | [] => []
  | i :: rest => geoCollectColsItem lvl pos i ++ geoCollectColsItemList lvl pos rest

private def geoCollectColsFroms (lvl pos : Nat) : List From → List String
  | [] => []
  | .item i :: rest => geoCollectColsItem lvl pos i ++ geoCollectColsFroms lvl pos rest
  | .leftJoin is on :: rest =>
    geoCollectColsItemList lvl pos is ++ geoCollectColsExpr lvl pos on ++
    geoCollectColsFroms lvl pos rest

private def geoCollectColsOptExprs (lvl pos : Nat) : Option (List Expr) → List String
  | none => []
  | some ks => geoCollectColsExprs lvl pos ks

private def geoCollectColsSelect (lvl pos : Nat) : Select → List String
  | .mk _ items froms filter grp _ _ _ =>
    geoCollectColsItems lvl pos items ++ geoCollectColsFroms lvl pos froms ++
    geoCollectColsExprs lvl pos filter ++ geoCollectColsOptExprs lvl pos grp
  | .unionAll _ a b => geoCollectColsSelect lvl pos a ++ geoCollectColsSelect lvl pos b
end

private def geoOnlyColsPred (lvl pos : Nat) (cols : List String) (l p : Nat) (c : String) : Bool :=
  l != lvl || p != pos || cols.contains c

private def geoSmallDistinctCols (xs : List String) : Option (List String) :=
  match uniqueBy id xs with
  | [c1] => some [c1]
  | [c1, c2] => if c1 != c2 then some [c1, c2] else none
  | _ => none

private def geoDistinctEdgeDerived (lvl : Nat) (tbl : String) (cols : List String) : Item :=
  .derived (.mk true (cols.map fun c => (.col lvl 0 c, c)) [.item (.table tbl)] [] none [] 0 none)

/-- Find the first base table `.item (.table tbl)` in `froms` whose referenced columns at
`(lvl, pos)` consist of 1 or 2 distinct columns (e.g. `(src, dst)` endpoints). -/
private def geoFindCollapsibleEdge (lvl : Nat) (items : List (Expr × String))
    (filter : List Expr) : List From → List From → Option (List From × String × List String × List From)
  | _, [] => none
  | preRev, .item (.table tbl) :: post =>
    let pre := preRev.reverse
    let pos := width pre
    let rawCols := geoCollectColsItems lvl pos items ++ geoCollectColsFroms lvl pos post ++
      geoCollectColsExprs lvl pos filter
    match geoSmallDistinctCols rawCols with
    | some cols =>
      if itemsAllCols none (geoOnlyColsPred lvl pos cols) 0 items &&
         fromsAllCols none (geoOnlyColsPred lvl pos cols) 0 post &&
         exprsAllCols none (geoOnlyColsPred lvl pos cols) 0 filter then
        some (pre, tbl, cols, post)
      else geoFindCollapsibleEdge lvl items filter (.item (.table tbl) :: preRev) post
    | none => geoFindCollapsibleEdge lvl items filter (.item (.table tbl) :: preRev) post
  | preRev, f :: post => geoFindCollapsibleEdge lvl items filter (f :: preRev) post

private theorem geoFindCollapsibleEdge_spec (lvl : Nat) (items : List (Expr × String))
    (filter : List Expr) :
    ∀ (preRev rem pre : List From) (tbl : String) (cols : List String) (post : List From),
      geoFindCollapsibleEdge lvl items filter preRev rem = some (pre, tbl, cols, post) →
      preRev.reverse ++ rem = pre ++ [.item (.table tbl)] ++ post ∧
      List.Nodup cols ∧
      itemsAllCols none (geoOnlyColsPred lvl (width pre) cols) 0 items = true ∧
      fromsAllCols none (geoOnlyColsPred lvl (width pre) cols) 0 post = true ∧
      exprsAllCols none (geoOnlyColsPred lvl (width pre) cols) 0 filter = true
  | _, [], _, _, _, _, h => by simp [geoFindCollapsibleEdge] at h
  | preRev, .item (.table tbl') :: post', pre, tbl, cols, post, h => by
    simp only [geoFindCollapsibleEdge] at h
    cases hc : geoSmallDistinctCols
        (geoCollectColsItems lvl (width preRev.reverse) items ++
         geoCollectColsFroms lvl (width preRev.reverse) post' ++
         geoCollectColsExprs lvl (width preRev.reverse) filter) with
    | none =>
      rw [hc] at h
      have ih := geoFindCollapsibleEdge_spec lvl items filter
        (.item (.table tbl') :: preRev) post' pre tbl cols post h
      simpa [List.reverse_cons, List.append_assoc] using ih
    | some cs =>
      rw [hc] at h
      dsimp only at h
      split at h
      · rename_i hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true] at hcond
        have hnd : List.Nodup cs := by
          unfold geoSmallDistinctCols at hc
          generalize uniqueBy id (_ : List String) = u at hc
          cases u with
          | nil => simp at hc
          | cons a as =>
            cases as with
            | nil =>
              simp only [Option.some.injEq] at hc
              subst hc
              exact List.nodup_cons.mpr ⟨by simp, .nil⟩
            | cons b bs =>
              cases bs with
              | nil =>
                simp only at hc
                split at hc
                · rename_i hne
                  simp only [Option.some.injEq] at hc
                  subst hc
                  have hne' : a ≠ b := by simpa using hne
                  simp [List.nodup_cons, hne']
                · simp at hc
              | cons _ _ => simp at hc
        exact ⟨by simp [List.append_assoc], hnd, hcond.1.1, hcond.1.2, hcond.2⟩
      · have ih := geoFindCollapsibleEdge_spec lvl items filter
          (.item (.table tbl') :: preRev) post' pre tbl cols post h
        simpa [List.reverse_cons, List.append_assoc] using ih
  | preRev, .item (.derived _) :: post', pre, tbl, cols, post, h
  | preRev, .item (.lateral _) :: post', pre, tbl, cols, post, h
  | preRev, .item (.unnest _) :: post', pre, tbl, cols, post, h
  | preRev, .item (.recTrail ..) :: post', pre, tbl, cols, post, h
  | preRev, .item (.magicRecTrail ..) :: post', pre, tbl, cols, post, h
  | preRev, .item (.reach ..) :: post', pre, tbl, cols, post, h
  | preRev, .item (.minDepthReach ..) :: post', pre, tbl, cols, post, h
  | preRev, .item (.windowAgg ..) :: post', pre, tbl, cols, post, h
  | preRev, .leftJoin _ _ :: post', pre, tbl, cols, post, h => by
    simp only [geoFindCollapsibleEdge] at h
    have ih := geoFindCollapsibleEdge_spec lvl items filter (_ :: preRev) post' pre tbl cols post h
    simpa [List.reverse_cons, List.append_assoc] using ih

private def geoCollapseDistinctStep (lvl : Nat) : Select → Select
  | q@(.mk true items froms filter none ord off lim) =>
    match geoFindCollapsibleEdge lvl items filter [] froms with
    | some (pre, tbl, cols, post) =>
      .mk true items (pre ++ [.item (geoDistinctEdgeDerived lvl tbl cols)] ++ post)
        filter none ord off lim
    | none => q
  | q => q

private def geoCollapseDistinctLoop (lvl : Nat) : Nat → Select → Select
  | 0, q => q
  | fuel + 1, q => geoCollapseDistinctLoop lvl fuel (geoCollapseDistinctStep lvl q)

private def geoCollapseDistinct (lvl : Nat) : Select → Select
  | q@(.mk true _ froms _ none _ _ _) => geoCollapseDistinctLoop lvl froms.length q
  | q => q

private def geoCollapseExistsStep (lvl : Nat) : Select → Select
  | q@(.mk d items froms filter none ord 0 lim) =>
    if lim == some 0 then q
    else
      match geoFindCollapsibleEdge lvl items filter [] froms with
      | some (pre, tbl, cols, post) =>
        .mk d items (pre ++ [.item (geoDistinctEdgeDerived lvl tbl cols)] ++ post)
          filter none ord 0 lim
      | none => q
  | q => q

private def geoCollapseExistsLoop (lvl : Nat) : Nat → Select → Select
  | 0, q => q
  | fuel + 1, q => geoCollapseExistsLoop lvl fuel (geoCollapseExistsStep lvl q)

private def geoCollapseExists (lvl : Nat) : Select → Select
  | q@(.mk _ _ froms _ none _ 0 _) => geoCollapseExistsLoop lvl froms.length q
  | q => q

/-- Full `graph.edge-multiplicity-collapse` pass (`edgeMultiplicityCollapse`) over a SQL query. -/
def edgeMultiplicityCollapse (q : Query) : Query :=
  geoRewriteExistsPass geoCollapseExists geoCollapseDistinct q

private theorem geoCollapseDistinctStep_outputNames (lvl : Nat) :
    ∀ q : Select, (geoCollapseDistinctStep lvl q).outputNames = q.outputNames
  | .mk true items froms filter none ord off lim => by
    simp only [geoCollapseDistinctStep]
    cases geoFindCollapsibleEdge lvl items filter [] froms <;> rfl
  | .mk false .. | .mk true _ _ _ (some _) .. | .unionAll .. => rfl

private theorem geoCollapseDistinctLoop_outputNames (lvl : Nat) :
    ∀ (fuel : Nat) (q : Select), (geoCollapseDistinctLoop lvl fuel q).outputNames = q.outputNames
  | 0, _ => rfl
  | fuel + 1, q => by
    rw [geoCollapseDistinctLoop, geoCollapseDistinctLoop_outputNames lvl fuel,
        geoCollapseDistinctStep_outputNames]

theorem edgeMultiplicityCollapse_outputNames (q : Query) :
    (edgeMultiplicityCollapse q).outputNames = q.outputNames := by
  apply geoRewriteExistsPass_outputNames
  intro lvl s
  cases s with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases d with
    | false => rfl
    | true =>
      cases grp with
      | some _ => rfl
      | none => exact geoCollapseDistinctLoop_outputNames lvl froms.length _

section CollapseSound
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Two stacks agree everywhere except possibly on columns outside `cols` at `(lvl, pos)`. -/
private def GeoColAgreeRel (lvl pos : Nat) (cols : List String) (_ : Nat)
    (S₁ S₂ : Stack α) : Prop :=
  S₁ = S₂ ∨
  (S₁.length = S₂.length ∧ lvl < S₁.length ∧
  (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
  (∃ lv1 lv2, S₁[lvl]? = some lv1 ∧ S₂[lvl]? = some lv2 ∧
    lv1.length = lv2.length ∧
    (∀ p, p ≠ pos → lv1[p]? = lv2[p]?) ∧
    (∃ r1 r2, lv1[pos]? = some r1 ∧ lv2[pos]? = some r2 ∧ ∀ c ∈ cols, r1 c = r2 c)))

private theorem geoColAgreeRel_spec (db : Tables α) (lvl pos : Nat) (cols : List String) :
    MapColsSpec db none (geoOnlyColsPred lvl pos cols) Expr.col
      (GeoColAgreeRel (α := α) lvl pos cols) where
  push := fun _ S₁ S₂ x h _ => by
    rcases h with rfl | ⟨hlen, hlt, hne, lv1, lv2, h1, h2, hlenlv, hpne, r1, r2, hr1, hr2, hrc⟩
    · exact Or.inl rfl
    · right
      refine ⟨by simp [hlen], by simp; omega, fun l hl => ?_,
        lv1, lv2, ?_, ?_, hlenlv, hpne, r1, r2, hr1, hr2, hrc⟩
      · by_cases hl' : l < S₁.length
        · rw [List.getElem?_append_left hl', List.getElem?_append_left (hlen ▸ hl')]
          exact hne l hl
        · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
      · rw [List.getElem?_append_left hlt]; exact h1
      · rw [List.getElem?_append_left (hlen ▸ hlt)]; exact h2
  onStop := fun _ _ _ _ h => by simp at h
  onCol := fun _ S₁ S₂ _ _ l p c h _ hp => by
    rcases h with rfl | ⟨_, _, hne, lv1, lv2, h1, h2, _, hpne, r1, r2, hr1, hr2, hrc⟩
    · rfl
    · simp only [evalExpr]
      unfold lookupCol
      by_cases hl : l = lvl
      · subst hl
        rw [h1, h2]
        dsimp only
        by_cases hpeq : p = pos
        · subst hpeq
          rw [hr1, hr2]
          dsimp only
          simp [geoOnlyColsPred] at hp
          exact (hrc c hp).symm
        · rw [hpne p hpeq]
      · rw [hne l hl]

private theorem geoEvalItem_distinctEdgeDerived (db : Tables α) (S : Stack α) (lv : Level α)
    (tbl : String) (cols : List String) :
    evalItem db S lv (geoDistinctEdgeDerived S.length tbl cols) =
      (uniqueBy id ((db tbl).map fun r => cols.map fun c => (c, r c))).map lookupCell := by
  have hft : ∀ {β : Type} (xs : List β), xs.filter (fun _ => true) = xs :=
    fun xs => by induction xs <;> simp [*]
  simp only [geoDistinctEdgeDerived, evalItem, evalSelect, evalFroms, List.flatMap_singleton,
    List.nil_append, holdsAll, hft, List.map_map, orderRows_nil, window,
    List.drop_zero, ↓reduceIte]
  congr 1; congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, evalItems_eq, List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, evalExpr, lookupCol,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

private theorem geoForall2_isEmpty {β γ : Type} {R : β → γ → Prop} {xs : List β} {ys : List γ}
    (h : Forall2 R xs ys) : xs.isEmpty = ys.isEmpty := by
  cases h <;> rfl

private theorem geoForall2_imp {β γ : Type} {R R' : β → γ → Prop}
    (h : ∀ x y, R x y → R' x y) : ∀ {xs : List β} {ys : List γ}, Forall2 R xs ys → Forall2 R' xs ys
  | _, _, .nil => .nil
  | _, _, .cons h0 hr => .cons (h _ _ h0) (geoForall2_imp h hr)

private theorem geoLookupCell_proj (cols : List String) (hnd : List.Nodup cols) (r : Row α) :
    ∀ c ∈ cols, lookupCell (cols.map fun c' => (c', r c')) c = r c := by
  intro c hc
  apply lookupCell_nodup_mem
  · simpa [List.map_map, Function.comp_def] using hnd
  · exact List.mem_map.mpr ⟨c, hc, rfl⟩

private theorem geoColAgreeRel_append_level (S : Stack α) (pos : Nat) (cols : List String)
    {lv1 lv2 : Level α} (extra : List (Row α))
    (hlv : GeoColAgreeRel (α := α) S.length pos cols 0 (S ++ [lv1]) (S ++ [lv2])) :
    GeoColAgreeRel (α := α) S.length pos cols 0 (S ++ [lv1 ++ extra]) (S ++ [lv2 ++ extra]) := by
  rcases hlv with heq | ⟨_, _, _, _, _, h1, h2, hlenlv, hpne, r1, r2, hr1, hr2, hrc⟩
  · have hlv_eq : lv1 = lv2 := by
      have := List.append_cancel_left heq
      exact List.cons.inj this |>.1
    subst hlv_eq; exact Or.inl rfl
  · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1; subst h2
    have hpos_lt : pos < lv1.length :=
      Nat.lt_of_not_le fun hge => by rw [List.getElem?_eq_none hge] at hr1; cases hr1
    right
    refine ⟨by simp, by simp, fun l hl => ?_, lv1 ++ extra, lv2 ++ extra, ?_, ?_, by simp [hlenlv],
      fun p hp => ?_, r1, r2, ?_, ?_, hrc⟩
    · by_cases hlt : l < S.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · by_cases hplt : p < lv1.length
      · rw [List.getElem?_append_left hplt, List.getElem?_append_left (hlenlv ▸ hplt)]
        exact hpne p hp
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlenlv]
    · rw [List.getElem?_append_left hpos_lt]; exact hr1
    · rw [List.getElem?_append_left (hlenlv ▸ hpos_lt)]; exact hr2

/-- `evalFroms db S post` preserves `GeoColAgreeRel` when `post` only reads `cols` at `(lvl, pos)`. -/
private theorem geoEvalFroms_colAgree (db : Tables α) (S : Stack α) (pos : Nat)
    (cols : List String) :
    ∀ (post : List From) (acc1 acc2 : List (Level α)),
      fromsAllCols none (geoOnlyColsPred S.length pos cols) 0 post = true →
      Forall2 (fun lv1 lv2 => GeoColAgreeRel (α := α) S.length pos cols 0 (S ++ [lv1]) (S ++ [lv2]))
        acc1 acc2 →
      Forall2 (fun lv1 lv2 => GeoColAgreeRel (α := α) S.length pos cols 0 (S ++ [lv1]) (S ++ [lv2]))
        (evalFroms db S post acc1) (evalFroms db S post acc2)
  | [], _, _, _, hacc => hacc
  | .item i :: rest, acc1, acc2, hall, hacc => by
    simp only [fromsAllCols, Bool.and_eq_true] at hall
    simp only [evalFroms]
    apply geoEvalFroms_colAgree db S pos cols rest _ _ hall.2
    induction hacc with
    | nil => exact .nil
    | @cons lv1 lv2 _ _ hlv _ ih =>
      simp only [List.flatMap_cons]
      have hitem : evalItem db S lv2 i = evalItem db S lv1 i := by
        have := evalItem_mapCols (geoColAgreeRel_spec db S.length pos cols) (Or.inl rfl) hlv i hall.1
        simpa [Item.mapCols_id] using this
      rw [hitem]
      apply Forall2.append _ ih
      apply Forall2.of_map
      intro row _
      exact geoColAgreeRel_append_level S pos cols [row] hlv
  | .leftJoin is on :: rest, acc1, acc2, hall, hacc => by
    simp only [fromsAllCols, nextDepth, Bool.and_eq_true] at hall
    obtain ⟨⟨his, hon⟩, hrest⟩ := hall
    simp only [evalFroms]
    apply geoEvalFroms_colAgree db S pos cols rest _ _ hrest
    have hcross : ∀ (is' : List Item) (a1 a2 : List (Level α)),
        itemListAllCols none (geoOnlyColsPred S.length pos cols) 0 is' = true →
        Forall2 (fun lv1 lv2 => GeoColAgreeRel (α := α) S.length pos cols 0 (S ++ [lv1]) (S ++ [lv2]))
          a1 a2 →
        Forall2 (fun lv1 lv2 => GeoColAgreeRel (α := α) S.length pos cols 0 (S ++ [lv1]) (S ++ [lv2]))
          (crossItems db S is' a1) (crossItems db S is' a2) := by
      intro is'
      induction is' with
      | nil => intro _ _ _ h; exact h
      | cons i' irest ihi =>
        intro a1 a2 hall' ha
        simp only [itemListAllCols, Bool.and_eq_true] at hall'
        simp only [crossItems]
        apply ihi _ _ hall'.2
        induction ha with
        | nil => exact .nil
        | @cons lv1 lv2 _ _ hlv _ ih =>
          simp only [List.flatMap_cons]
          have hitem : evalItem db S lv2 i' = evalItem db S lv1 i' := by
            have := evalItem_mapCols (geoColAgreeRel_spec db S.length pos cols) (Or.inl rfl) hlv i' hall'.1
            simpa [Item.mapCols_id] using this
          rw [hitem]
          apply Forall2.append _ ih
          apply Forall2.of_map
          intro row _
          exact geoColAgreeRel_append_level S pos cols [row] hlv
    induction hacc with
    | nil => exact .nil
    | @cons lv1 lv2 _ _ hlv _ ih =>
      simp only [List.flatMap_cons]
      have hms : Forall2 (fun lv1 lv2 => GeoColAgreeRel (α := α) S.length pos cols 0 (S ++ [lv1]) (S ++ [lv2]))
          ((crossItems db S is [lv1]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
          ((crossItems db S is [lv2]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) := by
        apply Forall2.filter
        · intro lv1' lv2' hr
          have := evalExpr_mapCols (geoColAgreeRel_spec db S.length pos cols) hr .nil on hon
          simpa [Expr.mapCols_id] using (congrArg isTrue this).symm
        · exact hcross is [lv1] [lv2] his (.cons hlv .nil)
      have hempty : ((crossItems db S is [lv1]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)).isEmpty =
          ((crossItems db S is [lv2]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)).isEmpty :=
        geoForall2_isEmpty hms
      rw [hempty]
      split
      · exact Forall2.append (.cons (geoColAgreeRel_append_level S pos cols (is.map fun _ => nullRow) hlv) .nil) ih
      · exact Forall2.append hms ih

private theorem geoFlatMap_congr_left {β γ : Type} {f g : β → List γ} :
    ∀ {xs : List β}, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons, h x (List.mem_cons_self ..),
      geoFlatMap_congr_left fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem geoCollapseRowOut_eq (db : Tables α) (S : Stack α)
    (items : List (Expr × String)) (post : List From) (filter : List Expr)
    (lv : Level α) (cols : List String) (r1 r2 : Row α)
    (hrc : ∀ c ∈ cols, r1 c = r2 c)
    (hitems : itemsAllCols none (geoOnlyColsPred S.length lv.length cols) 0 items = true)
    (hpost : fromsAllCols none (geoOnlyColsPred S.length lv.length cols) 0 post = true)
    (hfilter : exprsAllCols none (geoOnlyColsPred S.length lv.length cols) 0 filter = true) :
    (((evalFroms db S post [lv ++ [r1]]).filter fun lv' => holdsAll db (S ++ [lv']) filter).map
      fun lv' => evalItems db (S ++ [lv']) [lv'] items) =
    (((evalFroms db S post [lv ++ [r2]]).filter fun lv' => holdsAll db (S ++ [lv']) filter).map
      fun lv' => evalItems db (S ++ [lv']) [lv'] items) := by
  have hinit : GeoColAgreeRel (α := α) S.length lv.length cols 0
      (S ++ [lv ++ [r1]]) (S ++ [lv ++ [r2]]) := by
    right
    refine ⟨by simp, by simp, fun l hl => ?_, lv ++ [r1], lv ++ [r2], ?_, ?_, by simp,
      fun p hp => ?_, r1, r2, ?_, ?_, hrc⟩
    · by_cases hlt : l < S.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · by_cases hlt : p < lv.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hfroms := geoEvalFroms_colAgree db S lv.length cols post [lv ++ [r1]] [lv ++ [r2]] hpost
    (.cons hinit .nil)
  have hkept : Forall2 (fun lv1 lv2 => GeoColAgreeRel (α := α) S.length lv.length cols 0 (S ++ [lv1]) (S ++ [lv2]))
      ((evalFroms db S post [lv ++ [r1]]).filter fun lv' => holdsAll db (S ++ [lv']) filter)
      ((evalFroms db S post [lv ++ [r2]]).filter fun lv' => holdsAll db (S ++ [lv']) filter) :=
    Forall2.filter (fun lv1 lv2 hr => by
      rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
      have := evalValues_mapCols (geoColAgreeRel_spec db S.length lv.length cols) hr .nil filter hfilter
      simpa [exprsMapCols_id] using (congrArg (·.all isTrue) this).symm) hfroms
  exact Forall2.map_eq (fun lv1 lv2 hr => by
    have hgrp : Forall2 (fun l1 l2 => GeoColAgreeRel (α := α) S.length lv.length cols 0
        ((S ++ [lv1]).dropLast ++ [l1]) ((S ++ [lv2]).dropLast ++ [l2])) [lv1] [lv2] := by
      simp only [List.dropLast_concat]
      exact .cons hr .nil
    have := evalItems_mapCols (geoColAgreeRel_spec db S.length lv.length cols) hr hgrp items hitems
    simpa [itemsMapCols_id] using this.symm) hkept

private theorem geoCollapseDistinctStep_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (geoCollapseDistinctStep S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases d with
    | false => rfl
    | true =>
      cases grp with
      | some _ => rfl
      | none =>
        simp only [geoCollapseDistinctStep]
        cases hf : geoFindCollapsibleEdge S.length items filter [] froms with
        | none => rfl
        | some p =>
          obtain ⟨pre, tbl, cols, post⟩ := p
          obtain ⟨hfroms, hnd, hitems, hpost, hfilter⟩ :=
            geoFindCollapsibleEdge_spec S.length items filter [] froms pre tbl cols post hf
          simp only [List.reverse_nil, List.nil_append] at hfroms
          subst hfroms
          unfold evalSelect
          apply congrArg (fun out => window off lim (orderRows ord out))
          simp only [↓reduceIte, List.map_map, evalFroms_append, evalFroms,
            List.flatMap_singleton]
          have hrewrite : ∀ (it : Item),
              (((evalFroms db S post ((evalFroms db S pre [[]]).flatMap fun lv =>
                    (evalItem db S lv it).map fun r => lv ++ [r])).filter
                  fun lv' => holdsAll db (S ++ [lv']) filter).map
                fun lv' => evalItems db (S ++ [lv']) [lv'] items) =
              (evalFroms db S pre [[]]).flatMap fun lv =>
                (evalItem db S lv it).flatMap fun r =>
                  ((evalFroms db S post [lv ++ [r]]).filter fun lv' =>
                      holdsAll db (S ++ [lv']) filter).map
                    fun lv' => evalItems db (S ++ [lv']) [lv'] items := by
            intro it
            rw [evalFroms_flatMap_fn, List.filter_flatMap, List.map_flatMap]
            congr 1; funext lv
            rw [evalFroms_flatMap, List.flatMap_map, List.filter_flatMap, List.map_flatMap]
          change uniqueBy id _ = uniqueBy id _
          have hlhs_eq := hrewrite (geoDistinctEdgeDerived S.length tbl cols)
          have hrhs_eq := hrewrite (.table tbl)
          simp only [Function.comp_def] at *
          rw [hlhs_eq, hrhs_eq]
          apply geoUniqueBy_id_flatMap_congr
          intro lv hlv
          have hlv_len : lv.length = width pre := by
            simpa using evalFroms_width_eq db S pre 0 [[]] (by simp) lv hlv
          rw [geoEvalItem_distinctEdgeDerived, List.flatMap_map]
          let rowOut : OutRow α → List (OutRow α) := fun outRow =>
            ((evalFroms db S post [lv ++ [lookupCell outRow]]).filter fun lv' =>
              holdsAll db (S ++ [lv']) filter).map
              fun lv' => evalItems db (S ++ [lv']) [lv'] items
          change uniqueBy id ((uniqueBy id ((db tbl).map fun r => cols.map fun c => (c, r c))).flatMap rowOut) = _
          rw [geoUniqueBy_id_flatMap_uniqueBy rowOut, List.flatMap_map]
          congr 1
          apply geoFlatMap_congr_left
          intro r _
          exact geoCollapseRowOut_eq db S items post filter lv cols
            (lookupCell (cols.map fun c => (c, r c))) r
            (geoLookupCell_proj cols hnd r)
            (hlv_len ▸ hitems) (hlv_len ▸ hpost) (hlv_len ▸ hfilter)

private theorem geoCollapseDistinctLoop_sound (db : Tables α) (S : Stack α) :
    ∀ (fuel : Nat) (q : Select),
      evalSelect db S (geoCollapseDistinctLoop S.length fuel q) = evalSelect db S q
  | 0, _ => rfl
  | fuel + 1, q => by
    rw [geoCollapseDistinctLoop, geoCollapseDistinctLoop_sound db S fuel,
        geoCollapseDistinctStep_sound]

private theorem geoCollapseDistinct_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (geoCollapseDistinct S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases d with
    | false => rfl
    | true =>
      cases grp with
      | some _ => rfl
      | none => exact geoCollapseDistinctLoop_sound db S froms.length _

private theorem geoCollapseExistsStep_isEmpty (db : Tables α) (S : Stack α) (q : Select) :
    (evalSelect db S (geoCollapseExistsStep S.length q)).isEmpty = (evalSelect db S q).isEmpty := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      cases off with
      | succ _ => rfl
      | zero =>
        simp only [geoCollapseExistsStep]
        split
        · rfl
        · rename_i hlim
          cases hf : geoFindCollapsibleEdge S.length items filter [] froms with
          | none => rfl
          | some p =>
            obtain ⟨pre, tbl, cols, post⟩ := p
            obtain ⟨hfroms, hnd, hitems, hpost, hfilter⟩ :=
              geoFindCollapsibleEdge_spec S.length items filter [] froms pre tbl cols post hf
            simp only [List.reverse_nil, List.nil_append] at hfroms
            subst hfroms
            have hlim_ne : lim ≠ some 0 := by simpa using hlim
            have hsel_empty : ∀ (fs' : List From),
                (evalSelect db S (.mk d items fs' filter none ord 0 lim)).isEmpty =
                (uniqueBy id (((evalFroms db S fs' [[]]).filter fun lv =>
                    holdsAll db (S ++ [lv]) filter).map
                  fun lv => evalItems db (S ++ [lv]) [lv] items)).isEmpty := by
              intro fs'
              unfold evalSelect
              rw [isEmpty_window]
              have hlim_false : (lim == some 0) = false := by simp [hlim_ne]
              rw [hlim_false, Bool.or_false, orderRows, length_sortBy]
              have hlen0 : ∀ {β : Type} (xs : List β), decide (xs.length ≤ 0) = xs.isEmpty := by
                intro β xs; cases xs <;> rfl
              rw [hlen0, geoIsEmpty_uniqueBy_id]
              cases d <;> simp [geoIsEmpty_uniqueBy_id, List.map_map, Function.comp_def]
            rw [hsel_empty, hsel_empty]
            -- Now both sides are `(uniqueBy id ...).isEmpty`, and the inner `uniqueBy id` are equal!
            congr 1
            have hdistinct := geoCollapseDistinctStep_sound db S
              (.mk true items (pre ++ [.item (.table tbl)] ++ post) filter none [] 0 none)
            -- Or directly apply the same `uniqueBy id` equality!
            have hrewrite : ∀ (it : Item),
                (((evalFroms db S (pre ++ [.item it] ++ post) [[]]).filter
                    fun lv' => holdsAll db (S ++ [lv']) filter).map
                  fun lv' => evalItems db (S ++ [lv']) [lv'] items) =
                (evalFroms db S pre [[]]).flatMap fun lv =>
                  (evalItem db S lv it).flatMap fun r =>
                    ((evalFroms db S post [lv ++ [r]]).filter fun lv' =>
                        holdsAll db (S ++ [lv']) filter).map
                      fun lv' => evalItems db (S ++ [lv']) [lv'] items := by
              intro it
              simp only [evalFroms_append, evalFroms, List.flatMap_singleton]
              rw [evalFroms_flatMap_fn, List.filter_flatMap, List.map_flatMap]
              congr 1; funext lv
              rw [evalFroms_flatMap, List.flatMap_map, List.filter_flatMap, List.map_flatMap]
            rw [hrewrite, hrewrite]
            apply geoUniqueBy_id_flatMap_congr
            intro lv hlv
            have hlv_len : lv.length = width pre := by
              simpa using evalFroms_width_eq db S pre 0 [[]] (by simp) lv hlv
            rw [geoEvalItem_distinctEdgeDerived, List.flatMap_map]
            let rowOut : OutRow α → List (OutRow α) := fun outRow =>
              ((evalFroms db S post [lv ++ [lookupCell outRow]]).filter fun lv' =>
                holdsAll db (S ++ [lv']) filter).map
                fun lv' => evalItems db (S ++ [lv']) [lv'] items
            change uniqueBy id ((uniqueBy id ((db tbl).map fun r => cols.map fun c => (c, r c))).flatMap rowOut) = _
            rw [geoUniqueBy_id_flatMap_uniqueBy rowOut, List.flatMap_map]
            congr 1
            apply geoFlatMap_congr_left
            intro r _
            exact geoCollapseRowOut_eq db S items post filter lv cols
              (lookupCell (cols.map fun c => (c, r c))) r
              (geoLookupCell_proj cols hnd r)
              (hlv_len ▸ hitems) (hlv_len ▸ hpost) (hlv_len ▸ hfilter)

private theorem geoCollapseExistsLoop_isEmpty (db : Tables α) (S : Stack α) :
    ∀ (fuel : Nat) (q : Select),
      (evalSelect db S (geoCollapseExistsLoop S.length fuel q)).isEmpty = (evalSelect db S q).isEmpty
  | 0, _ => rfl
  | fuel + 1, q => by
    rw [geoCollapseExistsLoop, geoCollapseExistsLoop_isEmpty db S fuel,
        geoCollapseExistsStep_isEmpty]

private theorem geoCollapseExists_isEmpty (db : Tables α) (S : Stack α) (q : Select) :
    (evalSelect db S (geoCollapseExists S.length q)).isEmpty = (evalSelect db S q).isEmpty := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      cases off with
      | succ _ => rfl
      | zero => exact geoCollapseExistsLoop_isEmpty db S froms.length _

theorem edgeMultiplicityCollapse_sound (db : Tables α) (q : Query) :
    evalQuery db (edgeMultiplicityCollapse q) = evalQuery db q :=
  geoRewriteExistsPass_sound db geoCollapseExists geoCollapseDistinct
    (geoCollapseExists_isEmpty db)
    (geoCollapseDistinct_sound db) q

end CollapseSound

/-! ## Pass 4: `graph.optional-traverse-fuse` (`optionalTraverseFuse`) -/

/-- Extract `(baseCol, alias)` pairs from a derived subquery's projection list when every item
is a direct column reference `(.col lvl 0 baseCol, alias)`. -/
private def geoExtractColProj (lvl : Nat) : List (Expr × String) → Option (List (String × String))
  | [] => some []
  | (.col l p col, alias) :: rest =>
    if l == lvl && p == 0 then
      (geoExtractColProj lvl rest).map ((col, alias) :: ·)
    else none
  | _ :: _ => none

private def geoDistinctStrings : List String → Bool
  | [] => true
  | s :: rest => !rest.contains s && geoDistinctStrings rest

private theorem geoDistinctStrings_nodup :
    ∀ xs : List String, geoDistinctStrings xs = true → xs.Nodup
  | [], _ => .nil
  | s :: rest, h => by
    simp only [geoDistinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, geoDistinctStrings_nodup rest h.2⟩
    have := List.contains_iff_mem.mpr hm
    rw [h.1] at this; cases this

private def geoLookupAlias (pairs : List (String × String)) (alias : String) : Option String :=
  (pairs.find? (·.2 == alias)).map Prod.fst

private def geoAliasValidPred (lvl pos : Nat) (pairs : List (String × String))
    (l p : Nat) (c : String) : Bool :=
  l != lvl || p != pos || (geoLookupAlias pairs c).isSome

private def geoRenameAliasCol (lvl pos : Nat) (pairs : List (String × String))
    (l p : Nat) (c : String) : Expr :=
  if l == lvl && p == pos then
    match geoLookupAlias pairs c with
    | some col => .col l p col
    | none => .col l p c
  else .col l p c

private def geoShiftDerivedCol (lvl pos : Nat) (l p : Nat) (c : String) : Expr :=
  if l == lvl && p == 0 then .col lvl pos c else .col l p c

private def geoAndExprs (on : Expr) : List Expr → Expr
  | [] => on
  | e :: es => geoAndExprs (.and on e) es

/-- Find the first fusable `LEFT JOIN (SELECT cols FROM tbl WHERE dFilter) ON on` in `froms`. -/
private def geoFindFusableLeftJoin (lvl : Nat) (items : List (Expr × String))
    (filter : List Expr) (grp : Option (List Expr)) :
    List From → List From →
      Option (List From × String × List (String × String) × List Expr × Expr × List From)
  | _, [] => none
  | preRev, .leftJoin [.derived (.mk false dItems [.item (.table tbl)] dFilter none [] 0 none)] on :: post =>
    let pre := preRev.reverse
    let pos := width pre
    match geoExtractColProj lvl dItems with
    | some pairs =>
      if geoDistinctStrings (pairs.map Prod.snd) &&
         exprsAllCols none (fun l p _ => l != lvl || p == 0) 0 dFilter &&
         on.allCols (some 0) (geoAliasValidPred lvl pos pairs) 1 &&
         fromsAllCols (some 0) (geoAliasValidPred lvl pos pairs) 0 post &&
         exprsAllCols (some 0) (geoAliasValidPred lvl pos pairs) 1 filter &&
         itemsAllCols (some 0) (geoAliasValidPred lvl pos pairs) 1 items &&
         optExprsAllCols (some 0) (geoAliasValidPred lvl pos pairs) 1 grp then
        some (pre, tbl, pairs, dFilter, on, post)
      else
        geoFindFusableLeftJoin lvl items filter grp
          (.leftJoin [.derived (.mk false dItems [.item (.table tbl)] dFilter none [] 0 none)] on :: preRev) post
    | none =>
      geoFindFusableLeftJoin lvl items filter grp
        (.leftJoin [.derived (.mk false dItems [.item (.table tbl)] dFilter none [] 0 none)] on :: preRev) post
  | preRev, f :: post => geoFindFusableLeftJoin lvl items filter grp (f :: preRev) post

private def geoFuseLeftJoinStep (lvl : Nat) : Select → Select
  | q@(.mk d items froms filter grp ord off lim) =>
    match geoFindFusableLeftJoin lvl items filter grp [] froms with
    | some (pre, tbl, pairs, dFilter, on, post) =>
      let pos := width pre
      let on' := geoAndExprs (on.mapCols (some 0) (geoRenameAliasCol lvl pos pairs) 1)
        (exprsMapCols none (geoShiftDerivedCol lvl pos) 0 dFilter)
      .mk d
        (itemsMapCols (some 0) (geoRenameAliasCol lvl pos pairs) 1 items)
        (pre ++ [.leftJoin [.table tbl] on'] ++
          fromsMapCols (some 0) (geoRenameAliasCol lvl pos pairs) 0 post)
        (exprsMapCols (some 0) (geoRenameAliasCol lvl pos pairs) 1 filter)
        (optExprsMapCols (some 0) (geoRenameAliasCol lvl pos pairs) 1 grp)
        ord off lim
    | none => q
  | q => q

private def geoFuseLeftJoinLoop (lvl : Nat) : Nat → Select → Select
  | 0, q => q
  | fuel + 1, q => geoFuseLeftJoinLoop lvl fuel (geoFuseLeftJoinStep lvl q)

private def geoFuseLeftJoinSelect (lvl : Nat) : Select → Select
  | q@(.mk _ _ froms ..) => geoFuseLeftJoinLoop lvl froms.length q
  | q => q

/-- Full `graph.optional-traverse-fuse` pass (`optionalTraverseFuse`) over a SQL query. -/
def optionalTraverseFuse (q : Query) : Query :=
  q.transformBottomUp (fun _ i => i) geoFuseLeftJoinSelect 0

private theorem geoFuseLeftJoinStep_outputNames (lvl : Nat) :
    ∀ q : Select, (geoFuseLeftJoinStep lvl q).outputNames = q.outputNames
  | .mk d items froms filter grp ord off lim => by
    simp only [geoFuseLeftJoinStep]
    cases geoFindFusableLeftJoin lvl items filter grp [] froms with
    | none => rfl
    | some p => simp [Select.outputNames, itemsMapCols_names]
  | .unionAll .. => rfl

private theorem geoFuseLeftJoinLoop_outputNames (lvl : Nat) :
    ∀ (fuel : Nat) (q : Select), (geoFuseLeftJoinLoop lvl fuel q).outputNames = q.outputNames
  | 0, _ => rfl
  | fuel + 1, q => by
    rw [geoFuseLeftJoinLoop, geoFuseLeftJoinLoop_outputNames lvl fuel,
        geoFuseLeftJoinStep_outputNames]

theorem optionalTraverseFuse_outputNames (q : Query) :
    (optionalTraverseFuse q).outputNames = q.outputNames := by
  apply Select.transformBottomUp_outputNames
  intro lvl s
  cases s with
  | unionAll _ _ _ => rfl
  | mk _ _ froms _ _ _ _ _ => exact geoFuseLeftJoinLoop_outputNames lvl froms.length _

section OptionalFuseSound
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Two stacks agree everywhere except at `(lvl, pos)` where `r1 alias = r2 col` for every
`(col, alias) ∈ pairs` (or both have `none` at `(lvl, pos)`). At depth `0`, `S₁ = S₂` with
`S₁.length ≤ lvl` so derived subqueries at `stop = some 0` are untouched. -/
private def GeoAliasRel (lvl pos : Nat) (pairs : List (String × String)) :
    Nat → Stack α → Stack α → Prop
  | 0, S₁, S₂ => S₁ = S₂ ∧ S₁.length ≤ lvl
  | _ + 1, S₁, S₂ =>
    S₁.length = S₂.length ∧ lvl < S₁.length ∧
    (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
    (∃ lv1 lv2, S₁[lvl]? = some lv1 ∧ S₂[lvl]? = some lv2 ∧
      lv1.length = lv2.length ∧
      (∀ p, p ≠ pos → lv1[p]? = lv2[p]?) ∧
      ((lv1[pos]? = none ∧ lv2[pos]? = none) ∨
       (∃ r1 r2, lv1[pos]? = some r1 ∧ lv2[pos]? = some r2 ∧
         ∀ col alias, geoLookupAlias pairs alias = some col → r1 alias = r2 col)))

private theorem geoAliasRel_spec (db : Tables α) (lvl pos : Nat) (pairs : List (String × String)) :
    MapColsSpec db (some 0) (geoAliasValidPred lvl pos pairs) (geoRenameAliasCol lvl pos pairs)
      (GeoAliasRel (α := α) lvl pos pairs) where
  push := fun d S₁ S₂ x h hne_stop => by
    cases d with
    | zero => exact absurd rfl hne_stop
    | succ k =>
      obtain ⟨hlen, hlt, hne, lv1, lv2, h1, h2, hlenlv, hpne, hpos⟩ := h
      refine ⟨by simp [hlen], by simp; omega, fun l hl => ?_,
        lv1, lv2, ?_, ?_, hlenlv, hpne, hpos⟩
      · by_cases hl' : l < S₁.length
        · rw [List.getElem?_append_left hl', List.getElem?_append_left (hlen ▸ hl')]
          exact hne l hl
        · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
      · rw [List.getElem?_append_left hlt]; exact h1
      · rw [List.getElem?_append_left (hlen ▸ hlt)]; exact h2
  onStop := fun d S₁ S₂ h hst => by
    cases d with
    | zero => exact h.1
    | succ k => simp at hst
  onCol := fun d S₁ S₂ _ _ l p c h _ hp => by
    cases d with
    | zero =>
      obtain ⟨rfl, hle⟩ := h
      unfold geoRenameAliasCol
      by_cases hl : l = lvl
      · subst hl
        simp only [evalExpr, lookupCol]
        split
        · split
          · simp only [evalExpr, lookupCol, List.getElem?_eq_none hle]
          · simp only [evalExpr, lookupCol, List.getElem?_eq_none hle]
        · rfl
      · have hbeq : (l == lvl) = false := by simp [hl]
        simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr]
    | succ k =>
      obtain ⟨_, _, hne, lv1, lv2, h1, h2, _, hpne, hpos⟩ := h
      unfold geoRenameAliasCol
      by_cases hl : l = lvl
      · subst hl
        by_cases hpeq : p = pos
        · subst hpeq
          simp only [geoAliasValidPred, bne_self_eq_false, Bool.false_or] at hp
          cases hlu : geoLookupAlias pairs c with
          | none => rw [hlu] at hp; simp at hp
          | some col =>
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hlu, evalExpr, lookupCol, h1, h2]
            rcases hpos with ⟨hn1, hn2⟩ | ⟨r1, r2, hr1, hr2, hrc⟩
            · rw [hn1, hn2]
            · rw [hr1, hr2]; exact (hrc col c hlu).symm
        · have hbeq : (p == pos) = false := by simp [hpeq]
          simp only [beq_self_eq_true, hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            evalExpr, lookupCol, h1, h2, hpne p hpeq]
      · have hbeq : (l == lvl) = false := by simp [hl]
        simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol, hne l hl]

/-- Stack relation for shifting `dFilter` from derived subquery `(lvl, 0)` to `ON` at `(lvl, pos)`. -/
private def GeoShiftDerivedRel (lvl pos : Nat) (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧ lvl < S₁.length ∧
  (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
  (∃ r lv, S₁[lvl]? = some [r] ∧ S₂[lvl]? = some (lv ++ [r]) ∧ lv.length = pos)

private theorem geoShiftDerivedRel_spec (db : Tables α) (lvl pos : Nat) :
    MapColsSpec db none (fun l p _ => l != lvl || p == 0) (geoShiftDerivedCol lvl pos)
      (GeoShiftDerivedRel (α := α) lvl pos) where
  push := fun _ S₁ S₂ x ⟨hlen, hlt, hne, r, lv, h1, h2, hpos⟩ _ => by
    refine ⟨by simp [hlen], by simp; omega, fun l hl => ?_, r, lv, ?_, ?_, hpos⟩
    · by_cases hl' : l < S₁.length
      · rw [List.getElem?_append_left hl', List.getElem?_append_left (hlen ▸ hl')]
        exact hne l hl
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
    · rw [List.getElem?_append_left hlt]; exact h1
    · rw [List.getElem?_append_left (hlen ▸ hlt)]; exact h2
  onStop := fun _ _ _ _ h => by simp at h
  onCol := fun _ S₁ S₂ _ _ l p c ⟨_, _, hne, r, lv, h1, h2, hpos⟩ _ hp => by
    unfold geoShiftDerivedCol
    by_cases hl : l = lvl
    · subst hl
      simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at hp
      subst hp
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, evalExpr, lookupCol, h1, h2]
      rw [← hpos, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    · have hbeq : (l == lvl) = false := by simp [hl]
      simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol, hne l hl]

private theorem geoExtractColProj_spec (lvl : Nat) :
    ∀ {dItems : List (Expr × String)} {pairs : List (String × String)},
      geoExtractColProj lvl dItems = some pairs →
      dItems = pairs.map fun p => (.col lvl 0 p.1, p.2)
  | [], pairs, h => by simp [geoExtractColProj] at h; subst h; rfl
  | (.col l p col, alias) :: rest, pairs, h => by
    simp only [geoExtractColProj] at h
    split at h
    · rename_i hlp
      simp only [Bool.and_eq_true, beq_iff_eq] at hlp
      obtain ⟨rfl, rfl⟩ := hlp
      cases hr : geoExtractColProj l rest with
      | none => rw [hr] at h; simp at h
      | some ps =>
        rw [hr] at h
        simp only [Option.map_some', Option.some.injEq] at h
        subst h
        simp [geoExtractColProj_spec l hr]
    · simp at h
  | (.lit _, _) :: _, _, h | (.cmp .., _) :: _, _, h | (.arith .., _) :: _, _, h
  | (.and .., _) :: _, _, h | (.or .., _) :: _, _, h | (.not _, _) :: _, _, h
  | (.isNull _, _) :: _, _, h | (.isNotNull _, _) :: _, _, h | (.caseWhen .., _) :: _, _, h
  | (.size _, _) :: _, _, h | (.abs _, _) :: _, _, h | (.strPred .., _) :: _, _, h
  | (.fn .., _) :: _, _, h | (.countStar, _) :: _, _, h | (.agg .., _) :: _, _, h
  | (.exists _, _) :: _, _, h | (.sub _, _) :: _, _, h | (.array _, _) :: _, _, h => by
    simp [geoExtractColProj] at h

private theorem geoIsTrue_andExprs (db : Tables α) (T : Stack α) :
    ∀ (es : List Expr) (on : Expr),
      isTrue (evalExpr db T [] (geoAndExprs on es)) =
        (isTrue (evalExpr db T [] on) && holdsAll db T es)
  | [], on => by simp [geoAndExprs, holdsAll]
  | e :: es, on => by
    simp only [geoAndExprs, holdsAll, geoIsTrue_andExprs db T es, evalExpr, geoIsTrue_andCell,
      Bool.and_assoc]

private theorem geoFindFusableLeftJoin_spec (lvl : Nat) (items : List (Expr × String))
    (filter : List Expr) (grp : Option (List Expr)) :
    ∀ (preRev rem pre : List From) (tbl : String) (pairs : List (String × String))
      (dFilter : List Expr) (on : Expr) (post : List From),
      geoFindFusableLeftJoin lvl items filter grp preRev rem =
        some (pre, tbl, pairs, dFilter, on, post) →
      let dItems := pairs.map fun p => (.col lvl 0 p.1, p.2)
      preRev.reverse ++ rem =
        pre ++ [.leftJoin [.derived (.mk false dItems [.item (.table tbl)] dFilter none [] 0 none)] on] ++ post ∧
      (pairs.map Prod.snd).Nodup ∧
      exprsAllCols none (fun l p _ => l != lvl || p == 0) 0 dFilter = true ∧
      on.allCols (some 0) (geoAliasValidPred lvl (width pre) pairs) 1 = true ∧
      fromsAllCols (some 0) (geoAliasValidPred lvl (width pre) pairs) 0 post = true ∧
      exprsAllCols (some 0) (geoAliasValidPred lvl (width pre) pairs) 1 filter = true ∧
      itemsAllCols (some 0) (geoAliasValidPred lvl (width pre) pairs) 1 items = true ∧
      optExprsAllCols (some 0) (geoAliasValidPred lvl (width pre) pairs) 1 grp = true
  | _, [], _, _, _, _, _, _, h => by simp [geoFindFusableLeftJoin] at h
  | preRev, .leftJoin [.derived (.mk false dItems [.item (.table tbl')] dFilter' none [] 0 none)] on' :: post',
    pre, tbl, pairs, dFilter, on, post, h => by
    simp only [geoFindFusableLeftJoin] at h
    cases hex : geoExtractColProj lvl dItems with
    | none =>
      rw [hex] at h
      have ih := geoFindFusableLeftJoin_spec lvl items filter grp
        (_ :: preRev) post' pre tbl pairs dFilter on post h
      simpa [List.reverse_cons, List.append_assoc] using ih
    | some ps =>
      rw [hex] at h
      dsimp only at h
      split at h
      · rename_i hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨⟨⟨⟨⟨hdist, hdf⟩, hon⟩, hpost⟩, hfilt⟩, hit⟩, hgrp⟩ := hcond
        have hdItems := geoExtractColProj_spec lvl hex
        exact ⟨by simp [hdItems, List.append_assoc], geoDistinctStrings_nodup _ hdist,
          hdf, hon, hpost, hfilt, hit, hgrp⟩
      · have ih := geoFindFusableLeftJoin_spec lvl items filter grp
          (_ :: preRev) post' pre tbl pairs dFilter on post h
        simpa [List.reverse_cons, List.append_assoc] using ih
  | preRev, .item _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin (_ :: _ :: _) _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.table _] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.lateral _] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.unnest _] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.recTrail ..] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.magicRecTrail ..] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.reach ..] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.minDepthReach ..] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.windowAgg ..] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.unionAll ..)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk true ..)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk false _ [] ..)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk false _ (_ :: _ :: _) ..)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk false _ [.leftJoin ..] ..)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk false _ [.item (.derived _)] ..)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk false _ [.item (.lateral _)] ..)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk false _ [.item (.unnest _)] ..)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk false _ [.item (.recTrail ..)] ..)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk false _ [.item (.magicRecTrail ..)] ..)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk false _ [.item (.reach ..)] ..)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk false _ [.item (.minDepthReach ..)] ..)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk false _ [.item (.windowAgg ..)] ..)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk false _ [.item (.table _)] _ (some _) ..)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk false _ [.item (.table _)] _ none (_ :: _) ..)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk false _ [.item (.table _)] _ none [] (_ + 1) _)] _ :: post', pre, tbl, pairs, dFilter, on, post, h
  | preRev, .leftJoin [.derived (.mk false _ [.item (.table _)] _ none [] 0 (some _))] _ :: post', pre, tbl, pairs, dFilter, on, post, h => by
    simp only [geoFindFusableLeftJoin] at h
    have ih := geoFindFusableLeftJoin_spec lvl items filter grp
      (_ :: preRev) post' pre tbl pairs dFilter on post h
    simpa [List.reverse_cons, List.append_assoc] using ih

private theorem geoAliasRel_append_ext {S : Stack α} {pos : Nat} {pairs : List (String × String)}
    {lv1 lv2 ext : Level α}
    (h : GeoAliasRel (α := α) S.length pos pairs 1 (S ++ [lv1]) (S ++ [lv2]))
    (hpos_lt : pos < lv1.length) :
    GeoAliasRel (α := α) S.length pos pairs 1 (S ++ [lv1 ++ ext]) (S ++ [lv2 ++ ext]) ∧
      pos < (lv1 ++ ext).length := by
  obtain ⟨_, _, _, _, _, h1, h2, hlenlv, hpne, hpos⟩ := h
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.some.injEq] at h1 h2
  subst h1; subst h2
  refine ⟨⟨by simp, by simp, fun l hl => ?_, lv1 ++ ext, lv2 ++ ext, ?_, ?_,
    by simp [hlenlv], fun p hp => ?_, ?_⟩, by simp; omega⟩
  · by_cases hlt : l < S.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  · by_cases hplt : p < lv1.length
    · rw [List.getElem?_append_left hplt, List.getElem?_append_left (hlenlv ▸ hplt)]
      exact hpne p hp
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlenlv]
  · rcases hpos with ⟨hn1, _⟩ | ⟨r1, r2, hr1, hr2, hrc⟩
    · have hge : lv1.length ≤ pos := List.getElem?_eq_none_iff.mp hn1
      omega
    · exact Or.inr ⟨r1, r2, by rw [List.getElem?_append_left hpos_lt]; exact hr1,
        by rw [List.getElem?_append_left (hlenlv ▸ hpos_lt)]; exact hr2, hrc⟩

private theorem geoEvalFroms_aliasMapCols (db : Tables α) (S : Stack α) (pos : Nat)
    (pairs : List (String × String)) :
    ∀ (post : List From) (acc1 acc2 : List (Level α)),
      fromsAllCols (some 0) (geoAliasValidPred S.length pos pairs) 0 post = true →
      Forall2 (fun lv1 lv2 => GeoAliasRel (α := α) S.length pos pairs 1 (S ++ [lv1]) (S ++ [lv2]) ∧ pos < lv1.length)
        acc1 acc2 →
      Forall2 (fun lv1 lv2 => GeoAliasRel (α := α) S.length pos pairs 1 (S ++ [lv1]) (S ++ [lv2]) ∧ pos < lv1.length)
        (evalFroms db S post acc1)
        (evalFroms db S (fromsMapCols (some 0) (geoRenameAliasCol S.length pos pairs) 0 post) acc2)
  | [], _, _, _, hacc => hacc
  | .item i :: rest, acc1, acc2, hall, hacc => by
    simp only [fromsAllCols, Bool.and_eq_true] at hall
    simp only [fromsMapCols, evalFroms]
    apply geoEvalFroms_aliasMapCols db S pos pairs rest _ _ hall.2
    induction hacc with
    | nil => exact .nil
    | @cons lv1 lv2 _ _ hlv _ ih =>
      simp only [List.flatMap_cons]
      have hitem := evalItem_mapCols (d := 0) (geoAliasRel_spec db S.length pos pairs) ⟨rfl, Nat.le_refl _⟩ hlv.1 i hall.1
      rw [hitem]
      apply Forall2.append _ ih
      apply Forall2.of_map
      intro row _
      exact geoAliasRel_append_ext hlv.1 hlv.2
  | .leftJoin is on :: rest, acc1, acc2, hall, hacc => by
    simp only [fromsAllCols, nextDepth, Bool.and_eq_true] at hall
    obtain ⟨⟨his, hon⟩, hrest⟩ := hall
    simp only [fromsMapCols, nextDepth, evalFroms]
    apply geoEvalFroms_aliasMapCols db S pos pairs rest _ _ hrest
    have hcross : ∀ (is' : List Item) (a1 a2 : List (Level α)),
        itemListAllCols (some 0) (geoAliasValidPred S.length pos pairs) 0 is' = true →
        Forall2 (fun lv1 lv2 => GeoAliasRel (α := α) S.length pos pairs 1 (S ++ [lv1]) (S ++ [lv2]) ∧ pos < lv1.length)
          a1 a2 →
        Forall2 (fun lv1 lv2 => GeoAliasRel (α := α) S.length pos pairs 1 (S ++ [lv1]) (S ++ [lv2]) ∧ pos < lv1.length)
          (crossItems db S is' a1)
          (crossItems db S (itemListMapCols (some 0) (geoRenameAliasCol S.length pos pairs) 0 is') a2) := by
      intro is'
      induction is' with
      | nil => intro _ _ _ h; exact h
      | cons i' irest ihi =>
        intro a1 a2 hall' ha
        simp only [itemListAllCols, Bool.and_eq_true] at hall'
        simp only [itemListMapCols, crossItems]
        apply ihi _ _ hall'.2
        induction ha with
        | nil => exact .nil
        | @cons lv1 lv2 _ _ hlv _ ih =>
          simp only [List.flatMap_cons]
          have hitem := evalItem_mapCols (d := 0) (geoAliasRel_spec db S.length pos pairs) ⟨rfl, Nat.le_refl _⟩ hlv.1 i' hall'.1
          rw [hitem]
          apply Forall2.append _ ih
          apply Forall2.of_map
          intro row _
          exact geoAliasRel_append_ext hlv.1 hlv.2
    have hnull_eq : ∀ (is' : List Item),
        (itemListMapCols (some 0) (geoRenameAliasCol S.length pos pairs) 0 is').map (fun _ => nullRow (α := α)) =
        is'.map (fun _ => nullRow (α := α)) := by
      intro is'; induction is' with
      | nil => rfl
      | cons _ _ ih => simp [itemListMapCols, ih]
    induction hacc with
    | nil => exact .nil
    | @cons lv1 lv2 _ _ hlv _ ih =>
      simp only [List.flatMap_cons]
      have hms : Forall2 (fun lv1 lv2 => GeoAliasRel (α := α) S.length pos pairs 1 (S ++ [lv1]) (S ++ [lv2]) ∧ pos < lv1.length)
          ((crossItems db S is [lv1]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
          ((crossItems db S (itemListMapCols (some 0) (geoRenameAliasCol S.length pos pairs) 0 is) [lv2]).filter
            fun lv' => isTrue (evalExpr db (S ++ [lv']) [] (on.mapCols (some 0) (geoRenameAliasCol S.length pos pairs) 1))) :=
        Forall2.filter (fun lv1' lv2' hr =>
          (congrArg isTrue (evalExpr_mapCols (geoAliasRel_spec db S.length pos pairs) hr.1 .nil on hon)).symm)
          (hcross is [lv1] [lv2] his (.cons hlv .nil))
      have hempty := geoForall2_isEmpty hms
      rw [hempty]
      split
      · have hhead : GeoAliasRel (α := α) S.length pos pairs 1
            (S ++ [lv1 ++ is.map fun _ => nullRow])
            (S ++ [lv2 ++ (itemListMapCols (some 0) (geoRenameAliasCol S.length pos pairs) 0 is).map fun _ => nullRow]) ∧
            pos < (lv1 ++ is.map fun _ => nullRow).length := by
          rw [hnull_eq]
          exact geoAliasRel_append_ext (ext := is.map fun _ => nullRow) hlv.1 hlv.2
        exact Forall2.append (.cons hhead .nil) ih
      · exact Forall2.append hms ih

private theorem geoGroupBy_forall2 {β γ δ : Type} [DecidableEq δ]
    {R : β → γ → Prop} {k1 : β → δ} {k2 : γ → δ}
    (hk : ∀ x y, R x y → k1 x = k2 y) :
    ∀ {xs : List β} {ys : List γ}, Forall2 R xs ys →
      Forall2 (fun g1 g2 => Forall2 R g1 g2) (groupBy k1 xs) (groupBy k2 ys) := by
  intro xs ys h
  have aux : ∀ (n : Nat) {xs : List β} {ys : List γ}, xs.length ≤ n → Forall2 R xs ys →
      Forall2 (fun g1 g2 => Forall2 R g1 g2) (groupBy k1 xs) (groupBy k2 ys) := by
    intro n
    induction n with
    | zero =>
      intro xs ys hlen hxy
      cases hxy with
      | nil => simp [groupBy]; exact .nil
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs ys hlen hxy
      cases hxy with
      | nil => simp [groupBy]; exact .nil
      | @cons x y xs' ys' h0 hrest =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
        rw [groupBy, groupBy]
        have hk0 : k1 x = k2 y := hk x y h0
        refine .cons (.cons h0 (Forall2.filter (fun a b hab => by rw [hk a b hab, hk0]) hrest)) ?_
        apply ih (Nat.le_trans (List.length_filter_le _ _) hlen)
        exact Forall2.filter (fun a b hab => by rw [hk a b hab, hk0]) hrest
  exact aux xs.length (Nat.le_refl _) h

private theorem geoFuseLeftJoinStep_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (geoFuseLeftJoinStep S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [geoFuseLeftJoinStep]
    cases hf : geoFindFusableLeftJoin S.length items filter grp [] froms with
    | none => rfl
    | some p =>
      obtain ⟨pre, tbl, pairs, dFilter, on, post⟩ := p
      obtain ⟨hfroms, hnd, hdf, hon, hpost, hfilt, hit, hgrp⟩ :=
        geoFindFusableLeftJoin_spec S.length items filter grp [] froms
          pre tbl pairs dFilter on post hf
      simp only [List.reverse_nil, List.nil_append] at hfroms
      subst hfroms
      let pos := width pre
      let dItems : List (Expr × String) := pairs.map fun pr => (.col S.length 0 pr.1, pr.2)
      let on' := geoAndExprs (on.mapCols (some 0) (geoRenameAliasCol S.length pos pairs) 1)
        (exprsMapCols none (geoShiftDerivedCol S.length pos) 0 dFilter)
      have hlj_forall2 :
          Forall2 (fun lv1 lv2 => GeoAliasRel (α := α) S.length pos pairs 1 (S ++ [lv1]) (S ++ [lv2]) ∧ pos < lv1.length)
            (evalFroms db S
              (pre ++ [.leftJoin [.derived (.mk false dItems [.item (.table tbl)] dFilter none [] 0 none)] on])
              [[]])
            (evalFroms db S (pre ++ [.leftJoin [.table tbl] on']) [[]]) := by
        simp only [evalFroms_append, evalFroms]
        apply Forall2.flatMap_same
        intro lv hlv
        have hlv_len : lv.length = pos := by
          simpa [pos] using evalFroms_width_eq db S pre 0 [[]] (by simp) lv hlv
        have hrow_rel : ∀ r : Row α,
            GeoAliasRel (α := α) S.length pos pairs 1
              (S ++ [lv ++ [lookupCell (evalItems db (S ++ [[r]]) [[r]] dItems)]])
              (S ++ [lv ++ [r]]) ∧
            pos < (lv ++ [lookupCell (evalItems db (S ++ [[r]]) [[r]] dItems)]).length := by
          intro r
          refine ⟨⟨by simp, by simp, fun l hl => ?_,
            lv ++ [lookupCell (evalItems db (S ++ [[r]]) [[r]] dItems)], lv ++ [r], ?_, ?_, by simp, fun p hp => ?_,
            Or.inr ⟨lookupCell (evalItems db (S ++ [[r]]) [[r]] dItems), r, ?_, ?_, ?_⟩⟩, by simp [hlv_len]⟩
          · by_cases hlt : l < S.length
            · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          · by_cases hplt : p < lv.length
            · rw [List.getElem?_append_left hplt, List.getElem?_append_left hplt]
            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          · rw [← hlv_len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          · rw [← hlv_len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          · intro col alias hlu
            simp only [geoLookupAlias, Option.map_eq_some'] at hlu
            obtain ⟨⟨c0, a0⟩, hfind, rfl⟩ := hlu
            have hmem := List.mem_of_find?_eq_some hfind
            have ha0 : a0 = alias := by simpa using List.find?_some hfind
            subst ha0
            have hEval : evalItems db (S ++ [[r]]) [[r]] dItems =
                pairs.map fun p => (p.2, r p.1) := by
              simp only [dItems, evalItems_eq, List.map_map]
              apply List.map_congr_left
              intro x _
              simp only [Function.comp_apply, evalExpr, lookupCol,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
            rw [hEval]
            apply lookupCell_nodup_mem
            · simpa [List.map_map, Function.comp_def] using hnd
            · exact List.mem_map.mpr ⟨(c0, a0), hmem, rfl⟩
        have hdf_eq : ∀ r : Row α,
            holdsAll db (S ++ [lv ++ [r]]) (exprsMapCols none (geoShiftDerivedCol S.length pos) 0 dFilter) =
            holdsAll db (S ++ [[r]]) dFilter := by
          intro r
          have hrel : GeoShiftDerivedRel (α := α) S.length pos 0 (S ++ [[r]]) (S ++ [lv ++ [r]]) := by
            refine ⟨by simp, by simp, fun l hl => ?_, r, lv, ?_, ?_, hlv_len⟩
            · by_cases hlt : l < S.length
              · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
              · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
            · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
            · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
          exact congrArg (·.all isTrue)
            (evalValues_mapCols (geoShiftDerivedRel_spec db S.length pos) hrel .nil dFilter hdf)
        have hms_rel :
            Forall2 (fun lv1 lv2 => GeoAliasRel (α := α) S.length pos pairs 1 (S ++ [lv1]) (S ++ [lv2]) ∧ pos < lv1.length)
              ((crossItems db S [.derived (.mk false dItems [.item (.table tbl)] dFilter none [] 0 none)] [lv]).filter
                fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
              ((crossItems db S [.table tbl] [lv]).filter
                fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')) := by
          simp only [crossItems, List.flatMap_singleton, evalItem, evalSelect, evalFroms,
            orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte,
            List.map_map, List.filter_map]
          rw [List.filter_filter]
          have h2 :
              List.filter
                (fun a =>
                  ((fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) ∘
                    (fun row => lv ++ [row]) ∘
                    lookupCell ∘
                    (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 dItems) ∘
                    (fun lv0 => (lv0, [lv0])) ∘
                    fun row => [] ++ [row]) a &&
                  ((fun lv0 => holdsAll db (S ++ [lv0]) dFilter) ∘ fun row => [] ++ [row]) a)
                (db tbl) =
              List.filter ((fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')) ∘ fun row => lv ++ [row])
                (db tbl) := by
            apply List.filter_congr
            intro r _
            have hon_eq := congrArg isTrue
              (evalExpr_mapCols (geoAliasRel_spec db S.length pos pairs) (hrow_rel r).1 .nil on hon)
            simp only [Function.comp_apply, List.nil_append, on', geoIsTrue_andExprs, hdf_eq r, hon_eq]
          rw [h2]
          exact Forall2.of_map fun r _ => hrow_rel r
        have hempty := geoForall2_isEmpty hms_rel
        rw [hempty]
        split
        · refine .cons ⟨⟨by simp, by simp, fun l hl => ?_, lv ++ [nullRow], lv ++ [nullRow], ?_, ?_,
            by simp, fun p _ => rfl, Or.inr ⟨nullRow, nullRow, ?_, ?_, fun _ _ _ => rfl⟩⟩, by simp [hlv_len]⟩ .nil
          · by_cases hlt : l < S.length
            · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          · rw [← hlv_len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          · rw [← hlv_len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        · exact hms_rel
      have hfroms_rel :
          Forall2 (fun lv1 lv2 => GeoAliasRel (α := α) S.length pos pairs 1 (S ++ [lv1]) (S ++ [lv2]) ∧ pos < lv1.length)
            (evalFroms db S
              (pre ++ [.leftJoin [.derived (.mk false dItems [.item (.table tbl)] dFilter none [] 0 none)] on] ++ post)
              [[]])
            (evalFroms db S
              (pre ++ [.leftJoin [.table tbl] on'] ++
                fromsMapCols (some 0) (geoRenameAliasCol S.length pos pairs) 0 post)
              [[]]) := by
        rw [evalFroms_append db S (pre ++ [_]) post, evalFroms_append db S (pre ++ [_]) _]
        exact geoEvalFroms_aliasMapCols db S pos pairs post _ _ hpost hlj_forall2
      have hkept_rel :
          Forall2 (fun lv1 lv2 => GeoAliasRel (α := α) S.length pos pairs 1 (S ++ [lv1]) (S ++ [lv2]) ∧ pos < lv1.length)
            ((evalFroms db S
              (pre ++ [.leftJoin [.derived (.mk false dItems [.item (.table tbl)] dFilter none [] 0 none)] on] ++ post)
              [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)
            ((evalFroms db S
              (pre ++ [.leftJoin [.table tbl] on'] ++
                fromsMapCols (some 0) (geoRenameAliasCol S.length pos pairs) 0 post)
              [[]]).filter fun lv =>
                holdsAll db (S ++ [lv]) (exprsMapCols (some 0) (geoRenameAliasCol S.length pos pairs) 1 filter)) :=
        Forall2.filter (fun lv1 lv2 hr => by
          rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
          exact (congrArg (·.all isTrue)
            (evalValues_mapCols (geoAliasRel_spec db S.length pos pairs) hr.1 .nil filter hfilt)).symm) hfroms_rel
      have hrel_empty : GeoAliasRel (α := α) S.length pos pairs 1 (S ++ [[]]) (S ++ [[]]) := by
        refine ⟨rfl, by simp, fun _ _ => rfl, [], [], ?_, ?_, rfl, fun _ _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
        · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      unfold evalSelect
      apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
      cases grp with
      | none =>
        simp only [optExprsMapCols, List.map_map]
        exact (Forall2.map_eq (fun lv1 lv2 hr => by
          have hgrp1 : Forall2 (fun l1 l2 => GeoAliasRel (α := α) S.length pos pairs 1
              ((S ++ [lv1]).dropLast ++ [l1]) ((S ++ [lv2]).dropLast ++ [l2])) [lv1] [lv2] := by
            simp only [List.dropLast_concat]; exact .cons hr.1 .nil
          exact (evalItems_mapCols (geoAliasRel_spec db S.length pos pairs) hr.1 hgrp1 items hit).symm) hkept_rel).symm
      | some ks =>
        cases ks with
        | nil =>
          simp only [optExprsMapCols, exprsMapCols, List.map_cons, List.map_nil, List.cons.injEq,
            and_true]
          have hhead : ∀ {xs ys : List (Level α)},
              Forall2 (fun lv1 lv2 => GeoAliasRel (α := α) S.length pos pairs 1 (S ++ [lv1]) (S ++ [lv2]) ∧ pos < lv1.length)
                xs ys →
              evalItems db (S ++ [xs.headD []]) xs items =
              evalItems db (S ++ [ys.headD []]) ys
                (itemsMapCols (some 0) (geoRenameAliasCol S.length pos pairs) 1 items) := by
            intro xs ys hxy
            cases hxy with
            | nil =>
              exact (evalItems_mapCols (geoAliasRel_spec db S.length pos pairs) hrel_empty .nil items hit).symm
            | @cons lv1 lv2 tl1 tl2 h0 hrest =>
              have hgrp1 : Forall2 (fun l1 l2 => GeoAliasRel (α := α) S.length pos pairs 1
                  ((S ++ [lv1]).dropLast ++ [l1]) ((S ++ [lv2]).dropLast ++ [l2]))
                  (lv1 :: tl1) (lv2 :: tl2) := by
                simp only [List.dropLast_concat]
                exact .cons h0.1 (geoForall2_imp (fun _ _ h => h.1) hrest)
              exact (evalItems_mapCols (geoAliasRel_spec db S.length pos pairs) h0.1 hgrp1 items hit).symm
          exact (hhead hkept_rel).symm
        | cons k ks' =>
          simp only [optExprsMapCols, exprsMapCols, List.map_map]
          have hg := geoGroupBy_forall2
            (k1 := fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
            (k2 := fun lv => evalKeys db (S ++ [lv])
              (exprsMapCols (some 0) (geoRenameAliasCol S.length pos pairs) 1 (k :: ks')))
            (fun lv1 lv2 hr => by
              dsimp only
              rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
              exact (evalValues_mapCols (geoAliasRel_spec db S.length pos pairs) hr.1 .nil (k :: ks') hgrp).symm)
            hkept_rel
          exact (Forall2.map_eq (fun g1 g2 hgg => by
            cases hgg with
            | nil =>
              exact (evalItems_mapCols (geoAliasRel_spec db S.length pos pairs) hrel_empty .nil items hit).symm
            | @cons lv1 lv2 tl1 tl2 h0 hrest =>
              have hgrp1 : Forall2 (fun l1 l2 => GeoAliasRel (α := α) S.length pos pairs 1
                  ((S ++ [lv1]).dropLast ++ [l1]) ((S ++ [lv2]).dropLast ++ [l2]))
                  (lv1 :: tl1) (lv2 :: tl2) := by
                simp only [List.dropLast_concat]
                exact .cons h0.1 (geoForall2_imp (fun _ _ h => h.1) hrest)
              exact (evalItems_mapCols (geoAliasRel_spec db S.length pos pairs) h0.1 hgrp1 items hit).symm) hg).symm

private theorem geoFuseLeftJoinLoop_sound (db : Tables α) (S : Stack α) :
    ∀ (fuel : Nat) (q : Select),
      evalSelect db S (geoFuseLeftJoinLoop S.length fuel q) = evalSelect db S q
  | 0, _ => rfl
  | fuel + 1, q => by
    rw [geoFuseLeftJoinLoop, geoFuseLeftJoinLoop_sound db S fuel, geoFuseLeftJoinStep_sound]

theorem optionalTraverseFuse_sound (db : Tables α) (q : Query) :
    evalQuery db (optionalTraverseFuse q) = evalQuery db q := by
  apply evalSelect_transformBottomUp
  · intro _ _ _; rfl
  · intro S s
    cases s with
    | unionAll _ _ _ => rfl
    | mk _ _ froms _ _ _ _ _ => exact geoFuseLeftJoinLoop_sound db S froms.length _

end OptionalFuseSound

/-! ## Pass 5: `graph.varlen-anchor-promotion` (`varlenAnchorPromote`, `varlenAnchorPromoteExists`) -/

/-- Where position `p` moves when promoting position `pos` to `0` (shifting `0 .. pos - 1` up by 1). -/
private def geoPromoteIdx (pos p : Nat) : Nat :=
  if p == pos then 0
  else if p < pos then p + 1
  else p

/-- Rewrite a column reference at level `lvl` under promoting position `pos` to `0`. -/
private def geoPromoteCol (lvl pos : Nat) (l p : Nat) (c : String) : Expr :=
  .col l (if l == lvl then geoPromoteIdx pos p else p) c

/-- Promote element at index `pos` of a level to index `0`. -/
private def geoPromoteLevel {α : Type} (pos : Nat) (lv : Level α) : Level α :=
  match lv.drop pos with
  | r :: rest => r :: lv.take pos ++ rest
  | [] => lv

private theorem geoGetElem?_promoteLevel {α : Type} (pos : Nat) (lv : Level α)
    (hlt : pos < lv.length) (p : Nat) :
    (geoPromoteLevel pos lv)[geoPromoteIdx pos p]? = lv[p]? := by
  have hdrop : lv.drop pos = lv[pos] :: lv.drop (pos + 1) := by
    rw [List.drop_eq_getElem_cons hlt]
  have htake_len : (lv.take pos).length = pos := List.length_take_of_le (Nat.le_of_lt hlt)
  simp only [geoPromoteLevel, hdrop, geoPromoteIdx]
  by_cases hp : p = pos
  · subst hp; simp
  · have hbeq : (p == pos) = false := by simp [hp]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hplt : p < pos
    · simp only [hplt, ↓reduceIte]
      rw [List.getElem?_append_left (by simp [htake_len]; omega), List.getElem?_cons_succ,
        List.getElem?_take_of_lt hplt]
    · simp only [hplt, ↓reduceIte]
      have hpgt : pos < p := by omega
      cases p with
      | zero => omega
      | succ p' =>
        rw [List.getElem?_append_right (by simp [htake_len]; omega)]
        simp only [List.length_cons, htake_len, List.getElem?_drop]
        congr 1; omega

/-- Whether a reachability item at `(lvl, pos)` with `srcKey = sk` has a literal equality anchor
on `srcKey` or in `filter`. -/
private def geoHasLitAnchor (lvl pos : Nat) (sk : List Expr) (filter : List Expr) : Bool :=
  sk.any (fun | .lit _ => true | _ => false) ||
  (filter.flatMap graphFlattenAnd).any fun
    | .cmp .eq (.col l p _) (.lit _) => l == lvl && p == pos
    | .cmp .eq (.lit _) (.col l p _) => l == lvl && p == pos
    | _ => false

/-- Whether at least one table in positions `0 .. n-1` lacks a literal equality filter. -/
private def geoHasUnanchoredTable (lvl n : Nat) (filter : List Expr) : Bool :=
  let atoms := filter.flatMap graphFlattenAnd
  (List.range n).any fun idx =>
    !atoms.any fun
      | .cmp .eq (.col l p _) (.lit _) => l == lvl && p == idx
      | .cmp .eq (.lit _) (.col l p _) => l == lvl && p == idx
      | _ => false

/-- Find an anchored `.reach` / `.minDepthReach` item at position `pos > 0` preceded only by
base tables `.item (.table _)` (at least one unanchored), whose `srcKey` does not reference `lvl`. -/
private def geoFindAnchoredReach (lvl : Nat) (filter : List Expr) :
    List String → List From → Option (List String × Item × List From)
  | _, [] => none
  | tsRev, .item (.table t) :: rest =>
    geoFindAnchoredReach lvl filter (t :: tsRev) rest
  | tsRev, .item r@(.reach _ _ _ _ _ sk) :: post =>
    let ts := tsRev.reverse
    if 0 < ts.length &&
       exprsAllCols none (fun l _ _ => l != lvl) 0 sk &&
       geoHasLitAnchor lvl ts.length sk filter &&
       geoHasUnanchoredTable lvl ts.length filter then
      some (ts, r, post)
    else none
  | tsRev, .item r@(.minDepthReach _ _ _ _ _ sk) :: post =>
    let ts := tsRev.reverse
    if 0 < ts.length &&
       exprsAllCols none (fun l _ _ => l != lvl) 0 sk &&
       geoHasLitAnchor lvl ts.length sk filter &&
       geoHasUnanchoredTable lvl ts.length filter then
      some (ts, r, post)
    else none
  | _, _ => none

private theorem geoFindAnchoredReach_spec (lvl : Nat) (filter : List Expr) :
    ∀ (tsRev : List String) (rem : List From) (ts : List String) (rItem : Item) (post : List From),
      geoFindAnchoredReach lvl filter tsRev rem = some (ts, rItem, post) →
      tableFroms tsRev.reverse ++ rem = tableFroms ts ++ [.item rItem] ++ post ∧
      0 < ts.length ∧
      ∃ sk, ((∃ et near far tt tk, rItem = .reach et near far tt tk sk) ∨
             (∃ et near far tt tk, rItem = .minDepthReach et near far tt tk sk)) ∧
        exprsAllCols none (fun l _ _ => l != lvl) 0 sk = true
  | _, [], _, _, _, h => by simp [geoFindAnchoredReach] at h
  | tsRev, .item (.table t) :: rest, ts, rItem, post, h => by
    simp only [geoFindAnchoredReach] at h
    have ih := geoFindAnchoredReach_spec lvl filter (t :: tsRev) rest ts rItem post h
    simpa [tableFroms, List.reverse_cons, List.map_append, List.append_assoc] using ih
  | tsRev, .item (.reach et near far tt tk sk) :: post', ts, rItem, post, h => by
    simp only [geoFindAnchoredReach] at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨by simp [List.append_assoc], hcond.1.1.1, sk, Or.inl ⟨et, near, far, tt, tk, rfl⟩,
        hcond.1.1.2⟩
    · simp at h
  | tsRev, .item (.minDepthReach et near far tt tk sk) :: post', ts, rItem, post, h => by
    simp only [geoFindAnchoredReach] at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨by simp [List.append_assoc], hcond.1.1.1, sk, Or.inr ⟨et, near, far, tt, tk, rfl⟩,
        hcond.1.1.2⟩
    · simp at h
  | _, .item (.derived _) :: _, _, _, _, h
  | _, .item (.lateral _) :: _, _, _, _, h
  | _, .item (.unnest _) :: _, _, _, _, h
  | _, .item (.recTrail ..) :: _, _, _, _, h
  | _, .item (.magicRecTrail ..) :: _, _, _, _, h
  | _, .item (.windowAgg ..) :: _, _, _, _, h
  | _, .leftJoin _ _ :: _, _, _, _, h => by simp [geoFindAnchoredReach] at h

/-- Promote an anchored `.reach` / `.minDepthReach` item to position 0 of `froms`, remapping
column positions in `SELECT`, `FROM` tail, and `WHERE`. -/
private def geoPromoteSelect (allowOrdLim : Bool) (lvl : Nat) : Select → Select
  | q@(.mk d items froms filter none ord off lim) =>
    let ok :=
      if allowOrdLim then off == 0 && lim != some 0
      else ord.isEmpty && off == 0 && lim.isNone
    if !ok then q
    else
      match geoFindAnchoredReach lvl filter [] froms with
      | some (ts, rItem, post) =>
        let pos := ts.length
        .mk d
          (itemsMapCols (some 0) (geoPromoteCol lvl pos) 1 items)
          ([.item rItem] ++ tableFroms ts ++ fromsMapCols (some 0) (geoPromoteCol lvl pos) 0 post)
          (exprsMapCols (some 0) (geoPromoteCol lvl pos) 1 filter)
          none ord off lim
      | none => q
  | .unionAll names a b =>
    if allowOrdLim then .unionAll names a b
    else .unionAll names (geoPromoteSelect false lvl a) (geoPromoteSelect false lvl b)
  | q => q

/-- Top-level `graph.varlen-anchor-promotion` pass preserving exact multiset semantics (`List.Perm`). -/
def varlenAnchorPromote (q : Query) : Query :=
  geoPromoteSelect false 0 q

/-- `EXISTS`-scoped `graph.varlen-anchor-promotion` pass preserving exact `evalQuery` semantics. -/
def varlenAnchorPromoteExists (q : Query) : Query :=
  geoRewriteExistsPass (geoPromoteSelect true) (fun _ s => s) q

private theorem geoPromoteSelect_outputNames (allowOrdLim : Bool) (lvl : Nat) :
    ∀ q : Select, (geoPromoteSelect allowOrdLim lvl q).outputNames = q.outputNames
  | .mk d items froms filter none ord off lim => by
    simp only [geoPromoteSelect]
    by_cases hok : (if allowOrdLim = true then off == 0 && lim != some 0 else ord.isEmpty && off == 0 && lim.isNone) = true
    · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases geoFindAnchoredReach lvl filter [] froms with
      | none => rfl
      | some _ => simp [Select.outputNames, itemsMapCols_names]
    · have hokf : (if allowOrdLim = true then off == 0 && lim != some 0 else ord.isEmpty && off == 0 && lim.isNone) = false :=
        Bool.eq_false_iff.mpr hok
      simp only [hokf, Bool.not_false, ↓reduceIte]
  | .mk _ _ _ _ (some _) .. => rfl
  | .unionAll names a b => by
    simp only [geoPromoteSelect]
    split <;> rfl

theorem varlenAnchorPromote_outputNames (q : Query) :
    (varlenAnchorPromote q).outputNames = q.outputNames :=
  geoPromoteSelect_outputNames false 0 q

theorem varlenAnchorPromoteExists_outputNames (q : Query) :
    (varlenAnchorPromoteExists q).outputNames = q.outputNames :=
  geoRewriteExistsPass_outputNames _ _ (fun _ _ => rfl) q

section PromoteSound
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Stack relation for promoting position `pos` of level `lvl` to position `0`. At depth `0`,
`S₁ = S₂` with `S₁.length ≤ lvl` so derived subqueries at `stop = some 0` are untouched. -/
private def GeoPromoteRel (lvl pos : Nat) : Nat → Stack α → Stack α → Prop
  | 0, S₁, S₂ => S₁ = S₂ ∧ S₁.length ≤ lvl
  | _ + 1, S₁, S₂ =>
    S₁.length = S₂.length ∧ lvl < S₁.length ∧
    (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
    (∃ lv, S₁[lvl]? = some lv ∧ S₂[lvl]? = some (geoPromoteLevel pos lv) ∧ pos < lv.length)

private theorem geoPromoteRel_spec (db : Tables α) (lvl pos : Nat) :
    MapColsSpec db (some 0) (fun _ _ _ => true) (geoPromoteCol lvl pos)
      (GeoPromoteRel (α := α) lvl pos) where
  push := fun d S₁ S₂ x h hne_stop => by
    cases d with
    | zero => exact absurd rfl hne_stop
    | succ k =>
      obtain ⟨hlen, hlt, hne, lv, h1, h2, hpos⟩ := h
      refine ⟨by simp [hlen], by simp; omega, fun l hl => ?_, lv, ?_, ?_, hpos⟩
      · by_cases hl' : l < S₁.length
        · rw [List.getElem?_append_left hl', List.getElem?_append_left (hlen ▸ hl')]
          exact hne l hl
        · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
      · rw [List.getElem?_append_left hlt]; exact h1
      · rw [List.getElem?_append_left (hlen ▸ hlt)]; exact h2
  onStop := fun d S₁ S₂ h hst => by
    cases d with
    | zero => exact h.1
    | succ k => simp at hst
  onCol := fun d S₁ S₂ _ _ l p c h _ _ => by
    cases d with
    | zero =>
      obtain ⟨rfl, hle⟩ := h
      unfold geoPromoteCol
      by_cases hl : l = lvl
      · subst hl
        simp only [beq_self_eq_true, ↓reduceIte, evalExpr, lookupCol, List.getElem?_eq_none hle]
      · have hbeq : (l == lvl) = false := by simp [hl]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, evalExpr]
    | succ k =>
      obtain ⟨_, _, hne, lv, h1, h2, hpos⟩ := h
      unfold geoPromoteCol
      by_cases hl : l = lvl
      · subst hl
        simp only [beq_self_eq_true, ↓reduceIte, evalExpr, lookupCol, h1, h2]
        rw [geoGetElem?_promoteLevel pos lv hpos p]
      · have hbeq : (l == lvl) = false := by simp [hl]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol, hne l hl]

/-- Stack relation for `sk` independent of level `lvl`: changing level `lvl` does not affect `sk`. -/
private def GeoNoLvlRel (lvl : Nat) (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧ ∀ l, l ≠ lvl → S₁[l]? = S₂[l]?

private theorem geoNoLvlRel_spec (db : Tables α) (lvl : Nat) :
    MapColsSpec db none (fun l _ _ => l != lvl) Expr.col (GeoNoLvlRel (α := α) lvl) where
  push := fun _ S₁ S₂ x ⟨hlen, hne⟩ _ => by
    refine ⟨by simp [hlen], fun l hl => ?_⟩
    by_cases hlt : l < S₁.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left (hlen ▸ hlt)]
      exact hne l hl
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
  onStop := fun _ _ _ _ h => by simp at h
  onCol := fun _ S₁ S₂ _ _ l p c ⟨_, hne⟩ _ hp => by
    simp only [evalExpr, lookupCol]
    have hne' : l ≠ lvl := by simpa using hp
    rw [hne l hne']

private theorem geoEvalItem_reach_indep (db : Tables α) (S : Stack α) (lv : Level α)
    {rItem : Item} {sk : List Expr}
    (hr : (∃ et near far tt tk, rItem = .reach et near far tt tk sk) ∨
          (∃ et near far tt tk, rItem = .minDepthReach et near far tt tk sk))
    (hsk : exprsAllCols none (fun l _ _ => l != S.length) 0 sk = true) :
    evalItem db S lv rItem = evalItem db S [] rItem := by
  have hrel : GeoNoLvlRel (α := α) S.length 0 (S ++ [lv]) (S ++ [[]]) := by
    refine ⟨by simp, fun l hl => ?_⟩
    by_cases hlt : l < S.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have hvals := evalValues_mapCols (geoNoLvlRel_spec db S.length) hrel .nil sk hsk
  simp only [exprsMapCols_id] at hvals
  rcases hr with ⟨et, near, far, tt, tk, rfl⟩ | ⟨et, near, far, tt, tk, rfl⟩
  · simp only [evalItem, hvals]
  · simp only [evalItem, hvals]

private theorem geoPromoteLevel_append (pos : Nat) (lv : Level α) (ext : List (Row α))
    (hlt : pos < lv.length) :
    geoPromoteLevel pos (lv ++ ext) = geoPromoteLevel pos lv ++ ext := by
  have hdrop1 : lv.drop pos = lv[pos] :: lv.drop (pos + 1) := List.drop_eq_getElem_cons hlt
  have hdrop2 : (lv ++ ext).drop pos = lv[pos] :: (lv.drop (pos + 1) ++ ext) := by
    rw [List.drop_append_of_le_length (Nat.le_of_lt hlt), hdrop1]; rfl
  have htake : (lv ++ ext).take pos = lv.take pos := List.take_append_of_le_length (Nat.le_of_lt hlt)
  simp only [geoPromoteLevel, hdrop1, hdrop2, htake, List.cons_append, List.append_assoc]

private theorem geoEvalFroms_promote (db : Tables α) (S : Stack α) (pos : Nat) :
    ∀ (post : List From) (acc : List (Level α)),
      (∀ lv ∈ acc, pos < lv.length) →
      evalFroms db S (fromsMapCols (some 0) (geoPromoteCol S.length pos) 0 post)
        (acc.map (geoPromoteLevel pos)) =
      (evalFroms db S post acc).map (geoPromoteLevel pos)
  | [], acc, _ => rfl
  | .item i :: rest, acc, hacc => by
    simp only [fromsMapCols, evalFroms]
    have hstep :
        ((acc.map (geoPromoteLevel pos)).flatMap fun lv =>
          (evalItem db S lv (i.mapCols (some 0) (geoPromoteCol S.length pos) 0)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]).map
          (geoPromoteLevel pos) := by
      rw [List.flatMap_map, List.map_flatMap]
      apply geoFlatMap_congr_left
      intro lv hlv
      have hpos := hacc lv hlv
      have hrel : GeoPromoteRel (α := α) S.length pos 1 (S ++ [lv]) (S ++ [geoPromoteLevel pos lv]) := by
        refine ⟨by simp, by simp, fun l hl => ?_, lv, ?_, ?_, hpos⟩
        · by_cases hlt : l < S.length
          · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
        · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hitem := evalItem_mapCols (d := 0) (geoPromoteRel_spec db S.length pos)
        ⟨rfl, Nat.le_refl _⟩ hrel i (geoItem_allCols_true (some 0) 0 i)
      rw [hitem, List.map_map]
      apply List.map_congr_left
      intro row _
      exact (geoPromoteLevel_append pos lv [row] hpos).symm
    rw [hstep]
    apply geoEvalFroms_promote db S pos rest
    intro lv' hlv'
    obtain ⟨lv, hlv, hmem⟩ := List.mem_flatMap.mp hlv'
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp hmem
    have := hacc lv hlv
    simp; omega
  | .leftJoin is on :: rest, acc, hacc => by
    simp only [fromsMapCols, nextDepth, evalFroms]
    have hcross : ∀ (is' : List Item) (a : List (Level α)),
        (∀ lv ∈ a, pos < lv.length) →
        crossItems db S (itemListMapCols (some 0) (geoPromoteCol S.length pos) 0 is')
          (a.map (geoPromoteLevel pos)) =
        (crossItems db S is' a).map (geoPromoteLevel pos) := by
      intro is'
      induction is' with
      | nil => intro _ _; rfl
      | cons i' irest ihi =>
        intro a ha
        simp only [itemListMapCols, crossItems]
        have hs :
            ((a.map (geoPromoteLevel pos)).flatMap fun lv =>
              (evalItem db S lv (i'.mapCols (some 0) (geoPromoteCol S.length pos) 0)).map
                fun row => lv ++ [row]) =
            (a.flatMap fun lv => (evalItem db S lv i').map fun row => lv ++ [row]).map
              (geoPromoteLevel pos) := by
          rw [List.flatMap_map, List.map_flatMap]
          apply geoFlatMap_congr_left
          intro lv hlv
          have hpos := ha lv hlv
          have hrel : GeoPromoteRel (α := α) S.length pos 1 (S ++ [lv]) (S ++ [geoPromoteLevel pos lv]) := by
            refine ⟨by simp, by simp, fun l hl => ?_, lv, ?_, ?_, hpos⟩
            · by_cases hlt : l < S.length
              · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
              · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
            · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
            · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          have hitem := evalItem_mapCols (d := 0) (geoPromoteRel_spec db S.length pos)
            ⟨rfl, Nat.le_refl _⟩ hrel i' (geoItem_allCols_true (some 0) 0 i')
          rw [hitem, List.map_map]
          apply List.map_congr_left
          intro row _
          exact (geoPromoteLevel_append pos lv [row] hpos).symm
        rw [hs]
        apply ihi
        intro lv' hlv'
        obtain ⟨lv, hlv, hmem⟩ := List.mem_flatMap.mp hlv'
        obtain ⟨row, _, rfl⟩ := List.mem_map.mp hmem
        have := ha lv hlv; simp; omega
    have hnull_eq : ∀ (is' : List Item),
        (itemListMapCols (some 0) (geoPromoteCol S.length pos) 0 is').map (fun _ => nullRow (α := α)) =
        is'.map (fun _ => nullRow (α := α)) := by
      intro is'; induction is' with
      | nil => rfl
      | cons _ _ ih => simp [itemListMapCols, ih]
    have hstep :
        ((acc.map (geoPromoteLevel pos)).flatMap fun lv =>
          let ms := (crossItems db S (itemListMapCols (some 0) (geoPromoteCol S.length pos) 0 is) [lv]).filter
            fun lv' => isTrue (evalExpr db (S ++ [lv']) [] (on.mapCols (some 0) (geoPromoteCol S.length pos) 1))
          if ms.isEmpty then [lv ++ (itemListMapCols (some 0) (geoPromoteCol S.length pos) 0 is).map fun _ => nullRow]
          else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms).map (geoPromoteLevel pos) := by
      rw [List.flatMap_map, List.map_flatMap]
      apply geoFlatMap_congr_left
      intro lv hlv
      have hpos := hacc lv hlv
      have hc := hcross is [lv] (by intro x hx; simp at hx; subst hx; exact hpos)
      simp only [List.map_singleton] at hc
      rw [hc, List.filter_map]
      have hf : List.filter
          ((fun lv' => isTrue (evalExpr db (S ++ [lv']) [] (on.mapCols (some 0) (geoPromoteCol S.length pos) 1))) ∘
            geoPromoteLevel pos) (crossItems db S is [lv]) =
          (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on) := by
        apply List.filter_congr
        intro lv' hlv'
        obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S is lv lv' hlv'
        have hpos' : pos < (lv ++ ext).length := by simp; omega
        have hrel : GeoPromoteRel (α := α) S.length pos 1 (S ++ [lv ++ ext])
            (S ++ [geoPromoteLevel pos (lv ++ ext)]) := by
          refine ⟨by simp, by simp, fun l hl => ?_, lv ++ ext, ?_, ?_, hpos'⟩
          · by_cases hlt : l < S.length
            · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        exact congrArg isTrue
          (evalExpr_mapCols (geoPromoteRel_spec db S.length pos) hrel .nil on
            (geoExpr_allCols_true (some 0) 1 on))
      rw [hf]
      have hmap : ∀ {β γ : Type} (f : β → γ) (xs : List β), (xs.map f).isEmpty = xs.isEmpty :=
        fun _ xs => by cases xs <;> rfl
      simp only [hmap]
      split
      · simp only [List.map_singleton, hnull_eq]
        exact congrArg (fun x => [x]) (geoPromoteLevel_append pos lv _ hpos).symm
      · rfl
    rw [hstep]
    apply geoEvalFroms_promote db S pos rest
    intro lv' hlv'
    obtain ⟨lv, hlv, hmem⟩ := List.mem_flatMap.mp hlv'
    have hpos := hacc lv hlv
    dsimp only at hmem
    split at hmem
    · simp at hmem; subst hmem; simp; omega
    · obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S is lv lv' (List.mem_filter.mp hmem).1
      simp; omega

private theorem geoPreRows_promoteSelect_mk (db : Tables α) (S : Stack α) (allowOrdLim : Bool)
    (d : Bool) (items : List (Expr × String)) (froms : List From) (filter : List Expr)
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat) :
    (preRows db S (geoPromoteSelect allowOrdLim S.length (.mk d items froms filter none ord off lim))).Perm
      (preRows db S (.mk d items froms filter none ord off lim)) := by
  simp only [geoPromoteSelect]
  by_cases hok : (if allowOrdLim = true then off == 0 && lim != some 0 else ord.isEmpty && off == 0 && lim.isNone) = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hf : geoFindAnchoredReach S.length filter [] froms with
    | none => exact .refl _
    | some p =>
      obtain ⟨ts, rItem, post⟩ := p
      obtain ⟨hfroms, hts_pos, sk, hr, hsk⟩ :=
        geoFindAnchoredReach_spec S.length filter [] froms ts rItem post hf
      simp only [List.reverse_nil, tableFroms, List.map_nil, List.nil_append] at hfroms
      subst hfroms
      let pos := ts.length
      -- Prefix permutation: `([.item rItem] ++ tableFroms ts)` is a Perm of `(tableFroms ts ++ [.item rItem]).map (geoPromoteLevel pos)`
      have hpre_perm :
          (evalFroms db S ([.item rItem] ++ tableFroms ts) [[]]).Perm
            ((evalFroms db S (tableFroms ts ++ [.item rItem]) [[]]).map (geoPromoteLevel pos)) := by
        simp only [evalFroms_append, evalFroms, evalFroms_tableFroms, List.flatMap_singleton,
          List.nil_append, List.map_id', List.map_flatMap, List.flatMap_map, List.map_map]
        have hindep :
            ((tableProduct db ts).flatMap fun lv =>
              (evalItem db S lv rItem).map (geoPromoteLevel pos ∘ fun row => lv ++ [row])) =
            ((tableProduct db ts).flatMap fun lv =>
              (evalItem db S [] rItem).map fun row => row :: lv) := by
          apply geoFlatMap_congr_left
          intro lv hlv
          have hlen := length_of_mem_tableProduct db ts lv hlv
          rw [geoEvalItem_reach_indep db S lv hr hsk]
          apply List.map_congr_left
          intro row _
          simp only [Function.comp_apply, geoPromoteLevel, pos]
          rw [← hlen, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length,
              List.nil_append, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
          dsimp only
          rw [List.append_nil]
        rw [hindep]
        have hleft :
            ((evalItem db S [] rItem).flatMap fun row =>
              (tableProduct db ts).map fun lv => [row] ++ lv) =
            ((evalItem db S [] rItem).flatMap fun row =>
              (tableProduct db ts).map fun lv => row :: lv) := rfl
        have hcomm := geoPerm_flatMap_comm (fun row lv => [row :: lv]) (evalItem db S [] rItem) (tableProduct db ts)
        have hmap_eq : ∀ {β γ : Type} (xs : List β) (f : β → γ),
            xs.flatMap (fun x => [f x]) = xs.map f := by
          intro β γ xs f; induction xs with
          | nil => rfl
          | cons _ _ ih => simp [ih]
        simpa [hleft, hmap_eq] using hcomm
      -- Extend through `post`
      have hpre_len : ∀ lv ∈ evalFroms db S (tableFroms ts ++ [.item rItem]) [[]], pos < lv.length := by
        intro lv hlv
        have hl := evalFroms_width_eq db S (tableFroms ts ++ [.item rItem]) 0 [[]] (by simp) lv hlv
        have hw : ∀ xs : List String, width (tableFroms xs) = xs.length := by
          intro xs; induction xs with
          | nil => rfl
          | cons _ xs' ih =>
            change 1 + width (tableFroms xs') = xs'.length + 1
            omega
        rw [width_append, hw ts] at hl
        simp only [width, From.width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hl
        omega
      have hfull_perm :
          (evalFroms db S ([.item rItem] ++ tableFroms ts ++
              fromsMapCols (some 0) (geoPromoteCol S.length pos) 0 post) [[]]).Perm
            ((evalFroms db S (tableFroms ts ++ [.item rItem] ++ post) [[]]).map (geoPromoteLevel pos)) := by
        have hL := evalFroms_append db S ([From.item rItem] ++ tableFroms ts)
          (fromsMapCols (some 0) (geoPromoteCol S.length pos) 0 post) [[]]
        have hR := evalFroms_append db S (tableFroms ts ++ [From.item rItem]) post [[]]
        rw [hL, hR]
        have hp1 := hpre_perm.flatMap_right (fun lv =>
          evalFroms db S (fromsMapCols (some 0) (geoPromoteCol S.length pos) 0 post) [lv])
        rw [← evalFroms_flatMap, ← evalFroms_flatMap] at hp1
        rw [geoEvalFroms_promote db S pos post _ hpre_len] at hp1
        exact hp1
      have hfull_len : ∀ lv ∈ evalFroms db S (tableFroms ts ++ [.item rItem] ++ post) [[]],
          pos < lv.length := by
        intro lv hlv
        rw [evalFroms_append] at hlv
        obtain ⟨a, ha, ext, rfl, _⟩ := evalFroms_prefix_acc db S post _ lv hlv
        have := hpre_len a ha
        simp; omega
      have hrel : ∀ lv ∈ evalFroms db S (tableFroms ts ++ [.item rItem] ++ post) [[]],
          GeoPromoteRel (α := α) S.length pos 1 (S ++ [lv]) (S ++ [geoPromoteLevel pos lv]) := by
        intro lv hlv
        refine ⟨by simp, by simp, fun l hl => ?_, lv, ?_, ?_, hfull_len lv hlv⟩
        · by_cases hlt : l < S.length
          · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
        · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hfilt : ∀ lv ∈ evalFroms db S (tableFroms ts ++ [.item rItem] ++ post) [[]],
          holdsAll db (S ++ [geoPromoteLevel pos lv])
            (exprsMapCols (some 0) (geoPromoteCol S.length pos) 1 filter) =
          holdsAll db (S ++ [lv]) filter := by
        intro lv hlv
        rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
        exact congrArg (·.all isTrue)
          (evalValues_mapCols (geoPromoteRel_spec db S.length pos) (hrel lv hlv) .nil
            filter (geoExprs_allCols_true (some 0) 1 filter))
      have hitem : ∀ lv ∈ evalFroms db S (tableFroms ts ++ [.item rItem] ++ post) [[]],
          evalItems db (S ++ [geoPromoteLevel pos lv]) [geoPromoteLevel pos lv]
            (itemsMapCols (some 0) (geoPromoteCol S.length pos) 1 items) =
          evalItems db (S ++ [lv]) [lv] items := by
        intro lv hlv
        have hgrp : Forall2 (fun l1 l2 => GeoPromoteRel (α := α) S.length pos 1
            ((S ++ [lv]).dropLast ++ [l1]) ((S ++ [geoPromoteLevel pos lv]).dropLast ++ [l2]))
            [lv] [geoPromoteLevel pos lv] := by
          simp only [List.dropLast_concat]; exact .cons (hrel lv hlv) .nil
        exact evalItems_mapCols (geoPromoteRel_spec db S.length pos) (hrel lv hlv) hgrp
          items (geoItems_allCols_true (some 0) 1 items)
      have hkept := hfull_perm.filter (fun lv =>
        holdsAll db (S ++ [lv]) (exprsMapCols (some 0) (geoPromoteCol S.length pos) 1 filter))
      rw [List.filter_map] at hkept
      have hout := hkept.map (fun lv =>
        evalItems db (S ++ [lv]) [lv] (itemsMapCols (some 0) (geoPromoteCol S.length pos) 1 items))
      rw [List.map_map] at hout
      have heq :
          List.map
            ((fun lv => evalItems db (S ++ [lv]) [lv]
              (itemsMapCols (some 0) (geoPromoteCol S.length pos) 1 items)) ∘ geoPromoteLevel pos)
            (List.filter
              ((fun lv => holdsAll db (S ++ [lv])
                (exprsMapCols (some 0) (geoPromoteCol S.length pos) 1 filter)) ∘ geoPromoteLevel pos)
              (evalFroms db S (tableFroms ts ++ [.item rItem] ++ post) [[]])) =
          ((evalFroms db S (tableFroms ts ++ [.item rItem] ++ post) [[]]).filter
            fun lv => holdsAll db (S ++ [lv]) filter).map
            fun lv => evalItems db (S ++ [lv]) [lv] items := by
        rw [List.filter_congr (fun lv hlv => by simp only [Function.comp_apply]; exact hfilt lv hlv)]
        apply List.map_congr_left
        intro lv hlv
        exact hitem lv (List.mem_filter.mp hlv).1
      rw [heq] at hout
      simp only [preRows, List.map_map]
      cases d
      · simpa only [Function.comp_def, Bool.false_eq_true, ↓reduceIte] using hout
      · simpa only [Function.comp_def, ↓reduceIte] using uniqueBy_id_perm hout
  · have hokf : (if allowOrdLim = true then off == 0 && lim != some 0 else ord.isEmpty && off == 0 && lim.isNone) = false :=
      Bool.eq_false_iff.mpr hok
    simp only [hokf, Bool.not_false, ↓reduceIte]
    exact .refl _

private theorem geoEvalSelect_promoteSelect_perm (db : Tables α) (S : Stack α) :
    ∀ q : Select, (evalSelect db S (geoPromoteSelect false S.length q)).Perm (evalSelect db S q)
  | .unionAll names a b => by
    simp only [geoPromoteSelect, Bool.false_eq_true, ↓reduceIte, evalSelect]
    exact ((geoEvalSelect_promoteSelect_perm db S a).map _).append
      ((geoEvalSelect_promoteSelect_perm db S b).map _)
  | q@(.mk d items froms filter grp ord off lim) => by
    cases grp with
    | some _ => exact .refl _
    | none =>
      by_cases hok : ord.isEmpty && off == 0 && lim.isNone
      · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, Option.isNone_iff_eq_none] at hok
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hok
        have hp := geoPreRows_promoteSelect_mk db S false d items froms filter [] 0 none
        have hf1 := finishRows_preRows db S (geoPromoteSelect false S.length (.mk d items froms filter none [] 0 none))
        have hf2 := finishRows_preRows db S (.mk d items froms filter none [] 0 none)
        rw [← hf1, ← hf2]
        have hfin : finishRows (geoPromoteSelect false S.length (.mk d items froms filter none [] 0 none))
            (preRows db S (geoPromoteSelect false S.length (.mk d items froms filter none [] 0 none))) =
            preRows db S (geoPromoteSelect false S.length (.mk d items froms filter none [] 0 none)) := by
          simp only [geoPromoteSelect, List.isEmpty_nil, beq_self_eq_true, Option.isNone_none,
            Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases geoFindAnchoredReach S.length filter [] froms <;>
            simp [finishRows, orderRows_nil, window]
        rw [hfin]
        simpa [finishRows, orderRows_nil, window] using hp
      · simp only [geoPromoteSelect, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', hok]
        exact .refl _

/-- **`varlenAnchorPromote_perm`**: promoting an anchored variable-length `reach` / `minDepthReach`
item to position 0 preserves exact multiset semantics (`List.Perm` on `evalQuery`). -/
theorem varlenAnchorPromote_perm (db : Tables α) (q : Query) :
    (evalQuery db (varlenAnchorPromote q)).Perm (evalQuery db q) :=
  geoEvalSelect_promoteSelect_perm db [] q

private theorem geoEvalSelect_promoteSelectExists_isEmpty (db : Tables α) (S : Stack α) (q : Select) :
    (evalSelect db S (geoPromoteSelect true S.length q)).isEmpty = (evalSelect db S q).isEmpty := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      have hp := geoPreRows_promoteSelect_mk db S true d items froms filter ord off lim
      have hfin : finishRows (geoPromoteSelect true S.length (.mk d items froms filter none ord off lim))
          (preRows db S (geoPromoteSelect true S.length (.mk d items froms filter none ord off lim))) =
          finishRows (.mk d items froms filter none ord off lim)
          (preRows db S (geoPromoteSelect true S.length (.mk d items froms filter none ord off lim))) := by
        simp only [geoPromoteSelect, ↓reduceIte]
        split
        · rfl
        · cases geoFindAnchoredReach S.length filter [] froms <;> rfl
      rw [← finishRows_preRows db S (geoPromoteSelect true S.length _),
          ← finishRows_preRows db S (.mk d items froms filter none ord off lim), hfin]
      simp only [finishRows, isEmpty_window, orderRows, length_sortBy, hp.length_eq]

/-- **`varlenAnchorPromoteExists_sound`**: promoting anchored variable-length `reach` /
`minDepthReach` items inside `EXISTS` subqueries preserves `evalQuery` identically. -/
theorem varlenAnchorPromoteExists_sound (db : Tables α) (q : Query) :
    evalQuery db (varlenAnchorPromoteExists q) = evalQuery db q :=
  geoRewriteExistsPass_sound db (geoPromoteSelect true) (fun _ s => s)
    (geoEvalSelect_promoteSelectExists_isEmpty db) (fun _ _ => rfl) q

end PromoteSound

end CypherLean.Sql
