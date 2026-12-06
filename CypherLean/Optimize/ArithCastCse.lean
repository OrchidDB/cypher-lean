import CypherLean.Sql.Traverse
import CypherLean.Optimize.ExprSimplify

/-!
# Arithmetic, Cast, Prefix-Range, and CSE Optimization Passes

Four verified, semantics-preserving SQL IR optimization passes:

1. **`cseQuery` (`expr.cse`):** Common subexpression elimination across the
   `SELECT` projection list of an ungrouped `Select`. When a non-trivial pure
   scalar subexpression `e` (size ≥ 2, no aggregates or subqueries) appears at
   least twice across `items`, lifts `e` into a derived table computing
   `(e, "__cse_0")` alongside the referenced base columns and rewrites all
   occurrences of `e` to `.col lvl 0 "__cse_0"`. Proved sound unconditionally.

2. **`arithSimplify` (`expr.arith-simplify`):** Bottom-up algebraic
   simplification (`e + 0 → e`, `0 + e → e`, `e - 0 → e`, `e * 1 → e`,
   `1 * e → e`, `abs(abs(e)) → abs(e)`). Proved sound under `ArithLaws α`.

3. **`castSimplify` (`expr.cast-simplify`):** Bottom-up elimination of
   redundant nested casts `.fn "__pg_cast" [.fn "__pg_cast" [e, t1], t2]`
   when `t1` and `t2` are syntactically identical. Proved sound under
   `CastIdem α`.

4. **`likePrefixToRange` (`expr.like-range`):** Rewrites ASCII prefix
   predicates `.strPred .startsWith e (.lit (.string pfx))` in predicate
   positions (`WHERE`, `LEFT JOIN ON`, `CASE WHEN` conditions, and inside
   `AND`/`OR` in predicate positions) into range bounds
   `e >= pfx AND e < hi` where `nextPrefix pfx = some hi`. Proved sound
   under `PrefixRangeLaws α`.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Shared Generic Bottom-Up Expression Transformer -/

mutual
/-- Apply `f` bottom-up to every `Expr` node throughout an `Expr`. -/
def Expr.mapBottomUp (f : Expr → Expr) : Expr → Expr
  | .col l p c => f (.col l p c)
  | .lit v => f (.lit v)
  | .countStar => f .countStar
  | .cmp op a b => f (.cmp op (a.mapBottomUp f) (b.mapBottomUp f))
  | .arith op a b => f (.arith op (a.mapBottomUp f) (b.mapBottomUp f))
  | .and a b => f (.and (a.mapBottomUp f) (b.mapBottomUp f))
  | .or a b => f (.or (a.mapBottomUp f) (b.mapBottomUp f))
  | .not a => f (.not (a.mapBottomUp f))
  | .isNull a => f (.isNull (a.mapBottomUp f))
  | .isNotNull a => f (.isNotNull (a.mapBottomUp f))
  | .caseWhen arms d => f (.caseWhen (armsMapBottomUp f arms) (d.mapBottomUp f))
  | .size a => f (.size (a.mapBottomUp f))
  | .abs a => f (.abs (a.mapBottomUp f))
  | .strPred op a b => f (.strPred op (a.mapBottomUp f) (b.mapBottomUp f))
  | .fn name xs => f (.fn name (exprsMapBottomUp f xs))
  | .agg fn a => f (.agg fn (a.mapBottomUp f))
  | .exists q => f (.exists (q.mapBottomUp f))
  | .sub q => f (.sub (q.mapBottomUp f))
  | .array xs => f (.array (exprsMapBottomUp f xs))

def armsMapBottomUp (f : Expr → Expr) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (c.mapBottomUp f, v.mapBottomUp f) :: armsMapBottomUp f rest

def exprsMapBottomUp (f : Expr → Expr) : List Expr → List Expr
  | [] => []
  | e :: rest => e.mapBottomUp f :: exprsMapBottomUp f rest

def exprListsMapBottomUp (f : Expr → Expr) : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => exprsMapBottomUp f xs :: exprListsMapBottomUp f rest

def namedExprsMapBottomUp (f : Expr → Expr) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, e.mapBottomUp f) :: namedExprsMapBottomUp f rest

def keyFiltersMapBottomUp (f : Expr → Expr) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, e.mapBottomUp f) :: keyFiltersMapBottomUp f rest

def itemsMapBottomUp (f : Expr → Expr) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (e.mapBottomUp f, n) :: itemsMapBottomUp f rest

def Item.mapBottomUp (f : Expr → Expr) : Item → Item
  | .table n => .table n
  | .windowAgg tbl pc wf wa => .windowAgg tbl pc wf wa
  | .derived q => .derived (q.mapBottomUp f)
  | .lateral q => .lateral (q.mapBottomUp f)
  | .unnest e => .unnest (e.mapBottomUp f)
  | .reach et near far tt tk sk => .reach et near far tt tk (exprsMapBottomUp f sk)
  | .minDepthReach et near far tt tk sk => .minDepthReach et near far tt tk (exprsMapBottomUp f sk)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (exprsMapBottomUp f sk) (namedExprsMapBottomUp f sc)
      (exprListsMapBottomUp f prior) (keyFiltersMapBottomUp f kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail (seed.mapBottomUp f) et near far eid tt tk tc md (keyFiltersMapBottomUp f kf)

def itemListMapBottomUp (f : Expr → Expr) : List Item → List Item
  | [] => []
  | i :: rest => i.mapBottomUp f :: itemListMapBottomUp f rest

def fromsMapBottomUp (f : Expr → Expr) : List From → List From
  | [] => []
  | .item i :: rest => .item (i.mapBottomUp f) :: fromsMapBottomUp f rest
  | .leftJoin is on :: rest =>
    .leftJoin (itemListMapBottomUp f is) (on.mapBottomUp f) :: fromsMapBottomUp f rest

def optExprsMapBottomUp (f : Expr → Expr) : Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (exprsMapBottomUp f ks)

/-- Apply `f` bottom-up to every `Expr` inside a `Select`. -/
def Select.mapBottomUp (f : Expr → Expr) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d (itemsMapBottomUp f items) (fromsMapBottomUp f froms)
      (exprsMapBottomUp f filter) (optExprsMapBottomUp f grp) ord off lim
  | .unionAll names a b => .unionAll names (a.mapBottomUp f) (b.mapBottomUp f)
end

private theorem itemsMapBottomUp_names (f : Expr → Expr) :
    ∀ its : List (Expr × String), (itemsMapBottomUp f its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [itemsMapBottomUp, itemsMapBottomUp_names f rest]

private theorem itemListMapBottomUp_map_nullRow {α : Type} (f : Expr → Expr) :
    ∀ is : List Item,
      (itemListMapBottomUp f is).map (fun _ => nullRow (α := α)) =
        is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | _ :: rest => by simp [itemListMapBottomUp, itemListMapBottomUp_map_nullRow f rest]

theorem Select.mapBottomUp_outputNames (f : Expr → Expr) :
    ∀ q : Select, (q.mapBottomUp f).outputNames = q.outputNames
  | .mk .. => by simp [Select.mapBottomUp, Select.outputNames, itemsMapBottomUp_names]
  | .unionAll .. => by simp [Select.mapBottomUp, Select.outputNames]

section MapBottomUpSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
theorem evalExpr_mapBottomUp {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp (e.mapBottomUp f) = evalExpr db S grp e
  | .col .. | .lit _ | .countStar => hf S grp _
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp only [Expr.mapBottomUp, hf, evalExpr,
      evalExpr_mapBottomUp hf S grp a, evalExpr_mapBottomUp hf S grp b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => by
    simp only [Expr.mapBottomUp, hf, evalExpr, evalExpr_mapBottomUp hf S grp a]
  | .caseWhen arms d => by
    simp only [Expr.mapBottomUp, hf, evalExpr,
      evalArms_mapBottomUp hf S grp arms, evalExpr_mapBottomUp hf S grp d]
  | .fn _ xs | .array xs => by
    simp only [Expr.mapBottomUp, hf, evalExpr, evalValues_mapBottomUp hf S grp xs]
  | .agg fn a => by
    simp only [Expr.mapBottomUp, hf, evalExpr]
    congr 1
    exact List.map_congr_left fun lv _ => evalExpr_mapBottomUp hf (S.dropLast ++ [lv]) [] a
  | .exists q => by
    simp only [Expr.mapBottomUp, hf, evalExpr, evalSelect_mapBottomUp hf S q]
  | .sub q => by
    simp only [Expr.mapBottomUp, hf, evalExpr, evalSelect_mapBottomUp hf S q]

theorem evalArms_mapBottomUp {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Expr × Expr), evalArms db S grp (armsMapBottomUp f arms) = evalArms db S grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [armsMapBottomUp, evalArms,
      evalExpr_mapBottomUp hf S grp c, evalExpr_mapBottomUp hf S grp v,
      evalArms_mapBottomUp hf S grp rest]

theorem evalValues_mapBottomUp {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, evalValues db S grp (exprsMapBottomUp f xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [exprsMapBottomUp, evalValues,
      evalExpr_mapBottomUp hf S grp e, evalValues_mapBottomUp hf S grp rest]

theorem evalValueLists_mapBottomUp {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ xss : List (List Expr), evalValueLists db S grp (exprListsMapBottomUp f xss) = evalValueLists db S grp xss
  | [] => rfl
  | xs :: rest => by
    simp only [exprListsMapBottomUp, evalValueLists,
      evalValues_mapBottomUp hf S grp xs, evalValueLists_mapBottomUp hf S grp rest]

theorem evalNamedExprs_mapBottomUp {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List (String × Expr), evalNamedExprs db S grp (namedExprsMapBottomUp f xs) = evalNamedExprs db S grp xs
  | [] => rfl
  | (_, e) :: rest => by
    simp only [namedExprsMapBottomUp, evalNamedExprs,
      evalExpr_mapBottomUp hf S grp e, evalNamedExprs_mapBottomUp hf S grp rest]

theorem evalKeyFilters_mapBottomUp {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ kf : List (Nat × Expr), evalKeyFilters db S grp (keyFiltersMapBottomUp f kf) = evalKeyFilters db S grp kf
  | [] => rfl
  | (_, e) :: rest => by
    simp only [keyFiltersMapBottomUp, evalKeyFilters,
      evalExpr_mapBottomUp hf S grp e, evalKeyFilters_mapBottomUp hf S grp rest]

theorem evalItems_mapBottomUp {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ its : List (Expr × String), evalItems db S grp (itemsMapBottomUp f its) = evalItems db S grp its
  | [] => rfl
  | (e, _) :: rest => by
    simp only [itemsMapBottomUp, evalItems,
      evalExpr_mapBottomUp hf S grp e, evalItems_mapBottomUp hf S grp rest]

theorem evalItem_mapBottomUp {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (cur : Level α) :
    ∀ it : Item, evalItem db S cur (it.mapBottomUp f) = evalItem db S cur it
  | .table _ | .windowAgg .. => rfl
  | .derived q => by simp only [Item.mapBottomUp, evalItem, evalSelect_mapBottomUp hf S q]
  | .lateral q => by simp only [Item.mapBottomUp, evalItem, evalSelect_mapBottomUp hf (S ++ [cur]) q]
  | .unnest e => by simp only [Item.mapBottomUp, evalItem, evalExpr_mapBottomUp hf (S ++ [cur]) [] e]
  | .reach _ _ _ _ _ sk => by simp only [Item.mapBottomUp, evalItem, evalValues_mapBottomUp hf (S ++ [cur]) [] sk]
  | .minDepthReach _ _ _ _ _ sk => by simp only [Item.mapBottomUp, evalItem, evalValues_mapBottomUp hf (S ++ [cur]) [] sk]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
    simp only [Item.mapBottomUp, evalItem,
      evalValues_mapBottomUp hf (S ++ [cur]) [] sk,
      evalNamedExprs_mapBottomUp hf (S ++ [cur]) [] sc,
      evalValueLists_mapBottomUp hf (S ++ [cur]) [] prior,
      evalKeyFilters_mapBottomUp hf (S ++ [cur]) [] kf]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf => by
    simp only [Item.mapBottomUp, evalItem,
      evalSelect_mapBottomUp hf S seed,
      evalKeyFilters_mapBottomUp hf S [] kf]

theorem crossItems_mapBottomUp {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)),
      crossItems db S (itemListMapBottomUp f is) acc = crossItems db S is acc
  | [], _ => rfl
  | i :: rest, acc => by
    simp only [itemListMapBottomUp, crossItems]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv (i.mapBottomUp f)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_mapBottomUp hf S lv i]
    rw [hstep]
    exact crossItems_mapBottomUp hf S rest _

theorem evalFroms_mapBottomUp {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (fromsMapBottomUp f fs) acc = evalFroms db S fs acc
  | [], _ => rfl
  | .item i :: rest, acc => by
    simp only [fromsMapBottomUp, evalFroms]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv (i.mapBottomUp f)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_mapBottomUp hf S lv i]
    rw [hstep]
    exact evalFroms_mapBottomUp hf S rest _
  | .leftJoin is on :: rest, acc => by
    simp only [fromsMapBottomUp, evalFroms]
    have hstep : (acc.flatMap fun lv =>
          let ms := (crossItems db S (itemListMapBottomUp f is) [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (on.mapBottomUp f))
          if ms.isEmpty then [lv ++ (itemListMapBottomUp f is).map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [crossItems_mapBottomUp hf S is [lv], itemListMapBottomUp_map_nullRow]
      have hfilt : ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (on.mapBottomUp f))) =
          ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ => congrArg isTrue (evalExpr_mapBottomUp hf (S ++ [lv']) [] on)
      rw [hfilt]
    rw [hstep]
    exact evalFroms_mapBottomUp hf S rest _

theorem evalSelect_mapBottomUp {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) :
    ∀ q : Select, evalSelect db S (q.mapBottomUp f) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    unfold Select.mapBottomUp
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ ?_ ?_
    · rw [evalFroms_mapBottomUp hf S froms [[]]]
      apply List.filter_congr; intro cur _
      rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
        evalValues_mapBottomUp hf (S ++ [cur]) [] filter]
    · intro kept
      cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | nil => rfl
        | cons k ks' =>
          simp only [optExprsMapBottomUp, exprsMapBottomUp]
          have hkeys : (fun cur => evalKeys db (S ++ [cur]) (k.mapBottomUp f :: exprsMapBottomUp f ks')) =
              (fun cur => evalKeys db (S ++ [cur]) (k :: ks')) := by
            funext cur
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
            exact evalValues_mapBottomUp hf (S ++ [cur]) [] (k :: ks')
          rw [hkeys]
    · intro pr
      exact evalItems_mapBottomUp hf (S ++ [pr.1]) pr.2 items
  | .unionAll names a b => by
    simp only [Select.mapBottomUp, evalSelect,
      evalSelect_mapBottomUp hf S a, evalSelect_mapBottomUp hf S b]
end

end MapBottomUpSound

/-! ## Pass 1: Common Subexpression Elimination (`expr.cse`) -/

/-- Whether an expression is pure scalar (no aggregates, no subqueries). -/
abbrev Expr.isPureScalar (e : Expr) : Bool := e.flatAll .reject (fun _ _ _ => true)

mutual
/-- AST size of a flat expression (subqueries count as 1). -/
def exprSize : Expr → Nat
  | .col .. | .lit _ | .countStar | .exists _ | .sub _ => 1
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => 1 + exprSize a + exprSize b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => 1 + exprSize a
  | .caseWhen arms d => 1 + armsSize arms + exprSize d
  | .fn _ xs | .array xs => 1 + exprsSize xs

def armsSize : List (Expr × Expr) → Nat
  | [] => 0
  | (c, v) :: rest => exprSize c + exprSize v + armsSize rest

def exprsSize : List Expr → Nat
  | [] => 0
  | e :: rest => exprSize e + exprsSize rest
end

mutual
/-- Collect all subexpressions of a flat expression. -/
def exprSubexprs : Expr → List Expr
  | e@(.col ..) | e@(.lit _) | e@(.countStar) | e@(.exists _) | e@(.sub _) => [e]
  | e@(.cmp _ a b) | e@(.arith _ a b) | e@(.and a b) | e@(.or a b) | e@(.strPred _ a b) =>
    e :: (exprSubexprs a ++ exprSubexprs b)
  | e@(.not a) | e@(.isNull a) | e@(.isNotNull a) | e@(.size a) | e@(.abs a) | e@(.agg _ a) =>
    e :: exprSubexprs a
  | e@(.caseWhen arms d) => e :: (armsSubexprs arms ++ exprSubexprs d)
  | e@(.fn _ xs) | e@(.array xs) => e :: exprsSubexprs xs

def armsSubexprs : List (Expr × Expr) → List Expr
  | [] => []
  | (c, v) :: rest => exprSubexprs c ++ exprSubexprs v ++ armsSubexprs rest

def exprsSubexprs : List Expr → List Expr
  | [] => []
  | e :: rest => exprSubexprs e ++ exprsSubexprs rest
end

/-- Find the first pure scalar subexpression of size ≥ 2 occurring at least twice across `items`. -/
def findCseTarget (items : List (Expr × String)) : Option Expr :=
  let all := exprsSubexprs (items.map Prod.fst)
  all.find? fun e =>
    e.isPureScalar && exprSize e ≥ 2 &&
      (all.filter (fun x => exprSynEq x e)).length ≥ 2

/-- Column name assigned to the `i`-th lifted base column in the CSE derived table. -/
def cseBaseName (i : Nat) : String := "__b" ++ toString i

/-- Look up the index of `(pos, col)` in `baseCols`. -/
def findBaseColIdx (pos : Nat) (col : String) (baseCols : List (Nat × String)) : Option Nat :=
  (baseCols.zipIdx.find? fun p => p.1 == (pos, col)).map Prod.snd

mutual
/-- Rewrite a pure scalar expression over the CSE derived table, replacing any
subexpression syntactically equal to `target` with `.col lvl 0 "__cse_0"` and
any level-`lvl` column `(lvl, pos, c)` with `.col lvl 0 (cseBaseName i)`. -/
def rewriteCseExpr (lvl : Nat) (target : Expr) (baseCols : List (Nat × String)) (e : Expr) : Expr :=
  if exprSynEq e target then .col lvl 0 "__cse_0"
  else match e with
  | .col l pos c =>
    if l == lvl then
      match findBaseColIdx pos c baseCols with
      | some i => .col lvl 0 (cseBaseName i)
      | none => .col l pos c
    else .col l pos c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (rewriteCseExpr lvl target baseCols a) (rewriteCseExpr lvl target baseCols b)
  | .arith op a b => .arith op (rewriteCseExpr lvl target baseCols a) (rewriteCseExpr lvl target baseCols b)
  | .and a b => .and (rewriteCseExpr lvl target baseCols a) (rewriteCseExpr lvl target baseCols b)
  | .or a b => .or (rewriteCseExpr lvl target baseCols a) (rewriteCseExpr lvl target baseCols b)
  | .not a => .not (rewriteCseExpr lvl target baseCols a)
  | .isNull a => .isNull (rewriteCseExpr lvl target baseCols a)
  | .isNotNull a => .isNotNull (rewriteCseExpr lvl target baseCols a)
  | .caseWhen arms d =>
    .caseWhen (rewriteCseArms lvl target baseCols arms) (rewriteCseExpr lvl target baseCols d)
  | .size a => .size (rewriteCseExpr lvl target baseCols a)
  | .abs a => .abs (rewriteCseExpr lvl target baseCols a)
  | .strPred op a b =>
    .strPred op (rewriteCseExpr lvl target baseCols a) (rewriteCseExpr lvl target baseCols b)
  | .fn name xs => .fn name (rewriteCseExprs lvl target baseCols xs)
  | .agg fn a => .agg fn a
  | .exists q => .exists q
  | .sub q => .sub q
  | .array xs => .array (rewriteCseExprs lvl target baseCols xs)

def rewriteCseArms (lvl : Nat) (target : Expr) (baseCols : List (Nat × String)) :
    List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
    (rewriteCseExpr lvl target baseCols c, rewriteCseExpr lvl target baseCols v) ::
      rewriteCseArms lvl target baseCols rest

def rewriteCseExprs (lvl : Nat) (target : Expr) (baseCols : List (Nat × String)) :
    List Expr → List Expr
  | [] => []
  | e :: rest => rewriteCseExpr lvl target baseCols e :: rewriteCseExprs lvl target baseCols rest
end

/-- Decidable `Nodup` check for lists of strings. -/
private def strListNodup : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && strListNodup xs

private theorem strListNodup_imp : ∀ {xs : List String}, strListNodup xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [strListNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, strListNodup_imp h.2⟩
    have hc : xs.contains x = true := List.elem_eq_true_of_mem hm
    rw [hc] at h
    cases h.1

/-- Local CSE rewrite on an ungrouped `Select` at nesting depth `lvl`. -/
def cseSelect (lvl : Nat) : Select → Select
  | q@(.mk d items froms filter none ord off lim) =>
    if items.all (fun p => p.1.isPureScalar) then
      match findCseTarget items with
      | none => q
      | some target =>
        let baseCols : List (Nat × String) :=
          uniqueBy id ((exprsFlatCols (items.map Prod.fst)).filterMap fun (l, pos, c) =>
            if l == lvl then some (pos, c) else none)
        let innerItems : List (Expr × String) :=
          (target, "__cse_0") :: baseCols.zipIdx.map fun ((pos, c), i) => (.col lvl pos c, cseBaseName i)
        if strListNodup (innerItems.map Prod.snd) then
          let inner := Select.mk false innerItems froms filter none [] 0 none
          let outerItems := items.map fun (e, nm) => (rewriteCseExpr lvl target baseCols e, nm)
          Select.mk d outerItems [.item (.derived inner)] [] none ord off lim
        else q
    else q
  | q => q

/-- `expr.cse`: bottom-up common subexpression elimination on `Query`. -/
def cseQuery (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) cseSelect 0

private theorem cseSelect_outputNames (lvl : Nat) (q : Select) :
    (cseSelect lvl q).outputNames = q.outputNames := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      dsimp only [cseSelect]
      split
      · cases findCseTarget items with
        | none => rfl
        | some _ =>
          dsimp only
          split
          · simp [Select.outputNames]
          · rfl
      · rfl

theorem cseQuery_outputNames (q : Query) : (cseQuery q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ cseSelect_outputNames 0 q

section CseSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem findBaseColIdx_spec {pos : Nat} {c : String} {baseCols : List (Nat × String)}
    (hmem : (pos, c) ∈ baseCols) :
    ∃ i, findBaseColIdx pos c baseCols = some i ∧ ((pos, c), i) ∈ baseCols.zipIdx := by
  unfold findBaseColIdx
  have hex : ∃ p ∈ baseCols.zipIdx, (p.1 == (pos, c)) = true := by
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨(baseCols[k], k), ?_, by simp [hget]⟩
    have hlen : (baseCols.zipIdx).length = baseCols.length := List.length_zipIdx
    exact List.mem_iff_getElem.mpr ⟨k, by omega, by simp [List.getElem_zipIdx]⟩
  cases hf : baseCols.zipIdx.find? (fun p => p.1 == (pos, c)) with
  | none =>
    obtain ⟨p, hp, hpred⟩ := hex
    have := List.find?_eq_none.mp hf p hp
    rw [hpred] at this
    exact absurd rfl this
  | some p =>
    have hpmem := List.mem_of_find?_eq_some hf
    have hppred := List.find?_some hf
    simp only [beq_iff_eq] at hppred
    refine ⟨p.2, rfl, ?_⟩
    cases p with
    | mk fst snd =>
      simp only at hppred
      subst hppred
      exact hpmem

private theorem lookupCol_push_ne (S : Stack α) (lv1 lv2 : Level α) (l pos : Nat) (c : String)
    (hne : l ≠ S.length) :
    lookupCol (S ++ [lv2]) l pos c = lookupCol (S ++ [lv1]) l pos c := by
  unfold lookupCol
  by_cases hlt : l < S.length
  · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · have hge : S.length + 1 ≤ l := by omega
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem lookupCol_push_eq (S : Stack α) (r : Row α) (c : String) :
    lookupCol (S ++ [[r]]) S.length 0 c = r c := by
  simp [lookupCol]

mutual
private theorem evalExpr_rewriteCse (db : Tables α) (S : Stack α) (lv : Level α)
    (target : Expr) (baseCols : List (Nat × String))
    (outRow : OutRow α)
    (h_cse : lookupCell outRow "__cse_0" = evalExpr db (S ++ [lv]) [lv] target)
    (h_base : ∀ pos c i, ((pos, c), i) ∈ baseCols.zipIdx →
      lookupCell outRow (cseBaseName i) = lookupCol (S ++ [lv]) S.length pos c) :
    ∀ e : Expr, e.isPureScalar = true →
      (∀ pos c, (S.length, pos, c) ∈ e.flatCols → (pos, c) ∈ baseCols) →
      evalExpr db (S ++ [[lookupCell outRow]]) [[lookupCell outRow]] (rewriteCseExpr S.length target baseCols e) =
        evalExpr db (S ++ [lv]) [lv] e := by
  intro e hp hcols
  unfold rewriteCseExpr
  split
  · rename_i heq
    rw [exprSynEq_eq e target heq]
    simp only [evalExpr, lookupCol_push_eq, h_cse]
  · cases e with
    | col l pos c =>
      by_cases hl : l = S.length
      · subst hl
        simp only [beq_self_eq_true, ↓reduceIte]
        have hmem : (pos, c) ∈ baseCols := hcols pos c (by simp [Expr.flatCols, Expr.flatCollect])
        obtain ⟨i, hfind, hzip⟩ := findBaseColIdx_spec hmem
        rw [hfind]
        simp only [evalExpr, lookupCol_push_eq, h_base pos c i hzip]
      · have hbeq : (l == S.length) = false := by simp [hl]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, evalExpr]
        exact lookupCol_push_ne S lv [lookupCell outRow] l pos c hl
    | lit _ => rfl
    | countStar => simp [Expr.isPureScalar, Expr.flatAll] at hp
    | agg _ _ => simp [Expr.isPureScalar, Expr.flatAll] at hp
    | «exists» _ => simp [Expr.isPureScalar, Expr.flatAll] at hp
    | sub _ => simp [Expr.isPureScalar, Expr.flatAll] at hp
    | cmp op a b =>
      simp only [Expr.isPureScalar, Expr.flatAll, Bool.and_eq_true] at hp
      simp only [evalExpr,
        evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base a hp.1
          (fun p c hm => hcols p c (by simp [Expr.flatCols, Expr.flatCollect, hm])),
        evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base b hp.2
          (fun p c hm => hcols p c (by simp [Expr.flatCols, Expr.flatCollect, hm]))]
    | arith op a b =>
      simp only [Expr.isPureScalar, Expr.flatAll, Bool.and_eq_true] at hp
      simp only [evalExpr,
        evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base a hp.1
          (fun p c hm => hcols p c (by simp [Expr.flatCols, Expr.flatCollect, hm])),
        evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base b hp.2
          (fun p c hm => hcols p c (by simp [Expr.flatCols, Expr.flatCollect, hm]))]
    | and a b =>
      simp only [Expr.isPureScalar, Expr.flatAll, Bool.and_eq_true] at hp
      simp only [evalExpr,
        evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base a hp.1
          (fun p c hm => hcols p c (by simp [Expr.flatCols, Expr.flatCollect, hm])),
        evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base b hp.2
          (fun p c hm => hcols p c (by simp [Expr.flatCols, Expr.flatCollect, hm]))]
    | or a b =>
      simp only [Expr.isPureScalar, Expr.flatAll, Bool.and_eq_true] at hp
      simp only [evalExpr,
        evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base a hp.1
          (fun p c hm => hcols p c (by simp [Expr.flatCols, Expr.flatCollect, hm])),
        evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base b hp.2
          (fun p c hm => hcols p c (by simp [Expr.flatCols, Expr.flatCollect, hm]))]
    | strPred op a b =>
      simp only [Expr.isPureScalar, Expr.flatAll, Bool.and_eq_true] at hp
      simp only [evalExpr,
        evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base a hp.1
          (fun p c hm => hcols p c (by simp [Expr.flatCols, Expr.flatCollect, hm])),
        evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base b hp.2
          (fun p c hm => hcols p c (by simp [Expr.flatCols, Expr.flatCollect, hm]))]
    | not a =>
      simp only [Expr.isPureScalar, Expr.flatAll] at hp
      simp only [evalExpr, evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base a hp hcols]
    | isNull a =>
      simp only [Expr.isPureScalar, Expr.flatAll] at hp
      simp only [evalExpr, evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base a hp hcols]
    | isNotNull a =>
      simp only [Expr.isPureScalar, Expr.flatAll] at hp
      simp only [evalExpr, evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base a hp hcols]
    | size a =>
      simp only [Expr.isPureScalar, Expr.flatAll] at hp
      simp only [evalExpr, evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base a hp hcols]
    | abs a =>
      simp only [Expr.isPureScalar, Expr.flatAll] at hp
      simp only [evalExpr, evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base a hp hcols]
    | caseWhen arms d =>
      simp only [Expr.isPureScalar, Expr.flatAll, Bool.and_eq_true] at hp
      simp only [evalExpr,
        evalArms_rewriteCse db S lv target baseCols outRow h_cse h_base arms hp.1
          (fun p c hm => hcols p c (by simp [Expr.flatCols, Expr.flatCollect, hm])),
        evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base d hp.2
          (fun p c hm => hcols p c (by simp [Expr.flatCols, Expr.flatCollect, hm]))]
    | fn name xs =>
      simp only [Expr.isPureScalar, Expr.flatAll] at hp
      simp only [evalExpr, evalValues_rewriteCse db S lv target baseCols outRow h_cse h_base xs hp hcols]
    | array xs =>
      simp only [Expr.isPureScalar, Expr.flatAll] at hp
      simp only [evalExpr, evalValues_rewriteCse db S lv target baseCols outRow h_cse h_base xs hp hcols]

private theorem evalArms_rewriteCse (db : Tables α) (S : Stack α) (lv : Level α)
    (target : Expr) (baseCols : List (Nat × String))
    (outRow : OutRow α)
    (h_cse : lookupCell outRow "__cse_0" = evalExpr db (S ++ [lv]) [lv] target)
    (h_base : ∀ pos c i, ((pos, c), i) ∈ baseCols.zipIdx →
      lookupCell outRow (cseBaseName i) = lookupCol (S ++ [lv]) S.length pos c) :
    ∀ arms : List (Expr × Expr), armsFlatAll .reject (fun _ _ _ => true) arms = true →
      (∀ pos c, (S.length, pos, c) ∈ armsFlatCols arms → (pos, c) ∈ baseCols) →
      evalArms db (S ++ [[lookupCell outRow]]) [[lookupCell outRow]] (rewriteCseArms S.length target baseCols arms) =
        evalArms db (S ++ [lv]) [lv] arms
  | [], _, _ => rfl
  | (c, v) :: rest, hp, hcols => by
    simp only [armsFlatAll, Bool.and_eq_true] at hp
    simp only [rewriteCseArms, evalArms,
      evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base c hp.1.1
        (fun p col hm => hcols p col (by simp [armsFlatCols, armsFlatCollect, hm])),
      evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base v hp.1.2
        (fun p col hm => hcols p col (by simp [armsFlatCols, armsFlatCollect, hm])),
      evalArms_rewriteCse db S lv target baseCols outRow h_cse h_base rest hp.2
        (fun p col hm => hcols p col (by simp [armsFlatCols, armsFlatCollect, hm]))]

private theorem evalValues_rewriteCse (db : Tables α) (S : Stack α) (lv : Level α)
    (target : Expr) (baseCols : List (Nat × String))
    (outRow : OutRow α)
    (h_cse : lookupCell outRow "__cse_0" = evalExpr db (S ++ [lv]) [lv] target)
    (h_base : ∀ pos c i, ((pos, c), i) ∈ baseCols.zipIdx →
      lookupCell outRow (cseBaseName i) = lookupCol (S ++ [lv]) S.length pos c) :
    ∀ xs : List Expr, exprsFlatAll .reject (fun _ _ _ => true) xs = true →
      (∀ pos c, (S.length, pos, c) ∈ exprsFlatCols xs → (pos, c) ∈ baseCols) →
      evalValues db (S ++ [[lookupCell outRow]]) [[lookupCell outRow]] (rewriteCseExprs S.length target baseCols xs) =
        evalValues db (S ++ [lv]) [lv] xs
  | [], _, _ => rfl
  | e :: rest, hp, hcols => by
    simp only [exprsFlatAll, Bool.and_eq_true] at hp
    simp only [rewriteCseExprs, evalValues,
      evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base e hp.1
        (fun p col hm => hcols p col (by simp [exprsFlatCols, exprsFlatCollect, hm])),
      evalValues_rewriteCse db S lv target baseCols outRow h_cse h_base rest hp.2
        (fun p col hm => hcols p col (by simp [exprsFlatCols, exprsFlatCollect, hm]))]
end

private theorem mem_exprsFlatCols_of_mem {e : Expr} {es : List Expr} {x : Nat × Nat × String}
    (he : e ∈ es) (hx : x ∈ e.flatCols) : x ∈ exprsFlatCols es := by
  induction es with
  | nil => cases he
  | cons a rest ih =>
    simp only [exprsFlatCols, exprsFlatCollect, List.mem_append]
    rcases List.mem_cons.mp he with rfl | hrest
    · exact .inl hx
    · exact .inr (ih hrest)

private theorem evalSelect_cseSelect (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (cseSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      dsimp only [cseSelect]
      split
      · rename_i hpure
        cases hfind : findCseTarget items with
        | none => rfl
        | some target =>
          dsimp only
          split
          · rename_i hnd_b
            have hfilt_true : ∀ xs : List (Level α), xs.filter (fun _ => true) = xs := by
              intro xs; induction xs with | nil => rfl | cons x xs ih => simp [List.filter_cons, ih]
            let baseCols : List (Nat × String) :=
              uniqueBy id ((exprsFlatCols (items.map Prod.fst)).filterMap fun (l, pos, c) =>
                if l == S.length then some (pos, c) else none)
            let innerItems : List (Expr × String) :=
              (target, "__cse_0") :: baseCols.zipIdx.map fun ((pos, c), i) => (.col S.length pos c, cseBaseName i)
            let inner := Select.mk false innerItems froms filter none [] 0 none
            let outerItems := items.map fun (e, nm) => (rewriteCseExpr S.length target baseCols e, nm)
            have hkept_eq :
                (evalFroms db S [.item (.derived inner)] [[]]).filter (fun lv => holdsAll db (S ++ [lv]) []) =
                ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map
                  fun lv => [lookupCell (evalItems db (S ++ [lv]) [lv] innerItems)] := by
              simp only [evalFroms, evalItem, evalSelect, inner, holdsAll, orderRows_nil, window,
                List.drop_zero, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.nil_append, hfilt_true, List.map_map]
              rfl
            unfold evalSelect
            rw [hkept_eq]
            apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
            rw [List.map_map, List.map_map, List.map_map]
            apply List.map_congr_left; intro lv _
            simp only [Function.comp]
            let outRow : OutRow α := evalItems db (S ++ [lv]) [lv] innerItems
            have hnd : (outRow.map Prod.fst).Nodup := by
              rw [evalItems_map_fst]
              exact strListNodup_imp hnd_b
            have h_cse : lookupCell outRow "__cse_0" = evalExpr db (S ++ [lv]) [lv] target := by
              simp [outRow, innerItems, evalItems, lookupCell]
            have h_base : ∀ pos c i, ((pos, c), i) ∈ baseCols.zipIdx →
                lookupCell outRow (cseBaseName i) = lookupCol (S ++ [lv]) S.length pos c := by
              intro pos c i hzip
              apply lookupCell_nodup_mem hnd
              dsimp only [outRow]
              rw [evalItems_eq]
              apply List.mem_map.mpr
              refine ⟨(.col S.length pos c, cseBaseName i), ?_, rfl⟩
              exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨((pos, c), i), hzip, rfl⟩)
            rw [evalItems_eq db (S ++ [[lookupCell outRow]]) [[lookupCell outRow]],
                evalItems_eq db (S ++ [lv]) [lv] items, List.map_map]
            apply List.map_congr_left; intro item hitem
            simp only [Function.comp]
            congr 1
            have hitem_pure : item.1.isPureScalar = true := List.all_eq_true.mp hpure item hitem
            apply evalExpr_rewriteCse db S lv target baseCols outRow h_cse h_base item.1 hitem_pure
            intro pos c hcol
            rw [mem_uniqueBy_id]
            apply List.mem_filterMap.mpr
            refine ⟨(S.length, pos, c), ?_, by simp⟩
            exact mem_exprsFlatCols_of_mem (List.mem_map.mpr ⟨item, hitem, rfl⟩) hcol
          · rfl
      · rfl

/-- Soundness of `expr.cse`: unconditionally preserves exact query semantics. -/
theorem cseQuery_sound (db : Tables α) (q : Query) :
    evalQuery db (cseQuery q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (evalSelect_cseSelect db) [] q

end CseSound

/-! ## Pass 2: Arithmetic Simplification (`expr.arith-simplify`) -/

/-- Algebraic identities on `Scalar` arithmetic and `abs`. -/
structure ArithLaws (α : Type) [Scalar α] : Prop where
  add_zero : ∀ x : α, Scalar.arith .add x (Scalar.ofNat 0) = some x
  zero_add : ∀ x : α, Scalar.arith .add (Scalar.ofNat 0) x = some x
  sub_zero : ∀ x : α, Scalar.arith .sub x (Scalar.ofNat 0) = some x
  mul_one  : ∀ x : α, Scalar.arith .mul x (Scalar.ofNat 1) = some x
  one_mul  : ∀ x : α, Scalar.arith .mul (Scalar.ofNat 1) x = some x
  abs_idem : ∀ x : α, (Scalar.abs x).bind Scalar.abs = Scalar.abs x

/-- Local algebraic simplification step on an `Expr` whose children are already simplified. -/
def arithSimplifyStep : Expr → Expr
  | .arith .add e (.lit (.int 0)) => e
  | .arith .add (.lit (.int 0)) e => e
  | .arith .sub e (.lit (.int 0)) => e
  | .arith .mul e (.lit (.int 1)) => e
  | .arith .mul (.lit (.int 1)) e => e
  | .abs (.abs e) => .abs e
  | e => e

/-- `expr.arith-simplify`: bottom-up arithmetic and `abs` simplification on `Query`. -/
def arithSimplify (q : Query) : Query :=
  q.mapBottomUp arithSimplifyStep

theorem arithSimplify_outputNames (q : Query) :
    (arithSimplify q).outputNames = q.outputNames :=
  Select.mapBottomUp_outputNames arithSimplifyStep q

section ArithSimplifySound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem evalExpr_arithSimplifyStep (h : ArithLaws α) (db : Tables α)
    (S : Stack α) (grp : List (Level α)) (e : Expr) :
    evalExpr db S grp (arithSimplifyStep e) = evalExpr db S grp e := by
  unfold arithSimplifyStep
  split
  · rename_i a
    simp only [evalExpr, Scalar.ofLit_zero]
    cases evalExpr db S grp a with
    | none => rfl
    | some x => simp [arithCell, h.add_zero]
  · rename_i a _
    simp only [evalExpr, Scalar.ofLit_zero]
    cases evalExpr db S grp a with
    | none => rfl
    | some x => simp [arithCell, h.zero_add]
  · rename_i a
    simp only [evalExpr, Scalar.ofLit_zero]
    cases evalExpr db S grp a with
    | none => rfl
    | some x => simp [arithCell, h.sub_zero]
  · rename_i a
    simp only [evalExpr, Scalar.ofLit_one]
    cases evalExpr db S grp a with
    | none => rfl
    | some x => simp [arithCell, h.mul_one]
  · rename_i a _
    simp only [evalExpr, Scalar.ofLit_one]
    cases evalExpr db S grp a with
    | none => rfl
    | some x => simp [arithCell, h.one_mul]
  · rename_i a
    simp only [evalExpr]
    cases evalExpr db S grp a with
    | none => rfl
    | some x => simp [h.abs_idem]
  · rfl

/-- Soundness of `expr.arith-simplify` under `ArithLaws α`. -/
theorem arithSimplify_sound (h : ArithLaws α) (db : Tables α) (q : Query) :
    evalQuery db (arithSimplify q) = evalQuery db q :=
  evalSelect_mapBottomUp (evalExpr_arithSimplifyStep h db) [] q

end ArithSimplifySound

/-! ## Pass 3: Redundant Cast Elimination (`expr.cast-simplify`) -/

/-- Idempotence of PostgreSQL type casts (`CAST(CAST(x AS t) AS t) = CAST(x AS t)`). -/
structure CastIdem (α : Type) [Scalar α] : Prop where
  cast_idem : ∀ (x t : Option α),
    Scalar.evalFn "__pg_cast" [Scalar.evalFn "__pg_cast" [x, t], t] =
      Scalar.evalFn "__pg_cast" [x, t]

/-- Local cast-simplification step eliminating redundant nested `__pg_cast` calls. -/
def castSimplifyStep : Expr → Expr
  | .fn "__pg_cast" [.fn "__pg_cast" [e, t1], t2] =>
    if exprSynEq t1 t2 then .fn "__pg_cast" [e, t1]
    else .fn "__pg_cast" [.fn "__pg_cast" [e, t1], t2]
  | e => e

/-- `expr.cast-simplify`: bottom-up redundant cast elimination on `Query`. -/
def castSimplify (q : Query) : Query :=
  q.mapBottomUp castSimplifyStep

theorem castSimplify_outputNames (q : Query) :
    (castSimplify q).outputNames = q.outputNames :=
  Select.mapBottomUp_outputNames castSimplifyStep q

section CastSimplifySound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem evalExpr_castSimplifyStep (h : CastIdem α) (db : Tables α)
    (S : Stack α) (grp : List (Level α)) (e : Expr) :
    evalExpr db S grp (castSimplifyStep e) = evalExpr db S grp e := by
  unfold castSimplifyStep
  split
  · rename_i a t1 t2
    split
    · rename_i heq
      rw [exprSynEq_eq t1 t2 heq]
      simp [evalExpr, evalValues, h.cast_idem]
    · rfl
  · rfl

/-- Soundness of `expr.cast-simplify` under `CastIdem α`. -/
theorem castSimplify_sound (h : CastIdem α) (db : Tables α) (q : Query) :
    evalQuery db (castSimplify q) = evalQuery db q :=
  evalSelect_mapBottomUp (evalExpr_castSimplifyStep h db) [] q

end CastSimplifySound

/-! ## Pass 4: Prefix `STARTS WITH` to Range Bound (`expr.like-range`) -/

/-- Increment the first ASCII character `< 0x7f` in a reversed character list. -/
def nextPrefixRev : List Char → Option (List Char)
  | [] => none
  | c :: rest =>
    if c.toNat < 0x7f then some (Char.ofNat (c.toNat + 1) :: rest)
    else nextPrefixRev rest

/-- Compute the tightest lexicographic ASCII upper bound for a non-empty ASCII
prefix string (incrementing the last byte `< 0x7f`). Returns `none` for empty,
non-ASCII, or all-`0x7f` strings. -/
def nextPrefix (s : String) : Option String :=
  if s.data.isEmpty || !s.data.all (fun c => c.toNat < 0x80) then none
  else (nextPrefixRev s.data.reverse).map fun cs => String.mk cs.reverse

/-- Semantic law relating `startsWith` on a valid ASCII prefix `pfx` with
`nextPrefix pfx = some hi` to the half-open range `[pfx, hi)`. -/
structure PrefixRangeLaws (α : Type) [Scalar α] [DecidableEq α] : Prop where
  startsWith_range : ∀ (x : Option α) (pfx hi : String),
    nextPrefix pfx = some hi →
    isTrue (strPredCell "startsWith" x (Scalar.ofLit (.string pfx))) =
      (isTrue (cmpCell .ge x (Scalar.ofLit (.string pfx))) &&
       isTrue (cmpCell .lt x (Scalar.ofLit (.string hi))))

/-- Rewrite `.strPred .startsWith e (.lit (.string pfx))` in predicate position
(and recursively through `.and` / `.or` in predicate position). -/
def likePrefixPred : Expr → Expr
  | .strPred .startsWith e (.lit (.string pfx)) =>
    match nextPrefix pfx with
    | some hi => .and (.cmp .ge e (.lit (.string pfx))) (.cmp .lt e (.lit (.string hi)))
    | none => .strPred .startsWith e (.lit (.string pfx))
  | .and a b => .and (likePrefixPred a) (likePrefixPred b)
  | .or a b => .or (likePrefixPred a) (likePrefixPred b)
  | e => e

mutual
/-- Descend through value-position expressions, rewriting only inside nested
predicate positions (`CASE WHEN` conditions, subqueries). -/
def Expr.likePrefixExpr : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op a.likePrefixExpr b.likePrefixExpr
  | .arith op a b => .arith op a.likePrefixExpr b.likePrefixExpr
  | .and a b => .and a.likePrefixExpr b.likePrefixExpr
  | .or a b => .or a.likePrefixExpr b.likePrefixExpr
  | .not a => .not a.likePrefixExpr
  | .isNull a => .isNull a.likePrefixExpr
  | .isNotNull a => .isNotNull a.likePrefixExpr
  | .caseWhen arms d => .caseWhen (armsLikePrefix arms) d.likePrefixExpr
  | .size a => .size a.likePrefixExpr
  | .abs a => .abs a.likePrefixExpr
  | .strPred op a b => .strPred op a.likePrefixExpr b.likePrefixExpr
  | .fn name xs => .fn name (exprsLikePrefix xs)
  | .agg fn a => .agg fn a.likePrefixExpr
  | .exists q => .exists q.likePrefixToRange
  | .sub q => .sub q.likePrefixToRange
  | .array xs => .array (exprsLikePrefix xs)

def armsLikePrefix : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (likePrefixPred c.likePrefixExpr, v.likePrefixExpr) :: armsLikePrefix rest

def exprsLikePrefix : List Expr → List Expr
  | [] => []
  | e :: rest => e.likePrefixExpr :: exprsLikePrefix rest

def predsLikePrefix : List Expr → List Expr
  | [] => []
  | e :: rest => likePrefixPred e.likePrefixExpr :: predsLikePrefix rest

def exprListsLikePrefix : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => exprsLikePrefix xs :: exprListsLikePrefix rest

def namedExprsLikePrefix : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, e.likePrefixExpr) :: namedExprsLikePrefix rest

def keyFiltersLikePrefix : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, e.likePrefixExpr) :: keyFiltersLikePrefix rest

def itemsLikePrefix : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (e.likePrefixExpr, n) :: itemsLikePrefix rest

def Item.likePrefix : Item → Item
  | .table n => .table n
  | .windowAgg tbl pc wf wa => .windowAgg tbl pc wf wa
  | .derived q => .derived q.likePrefixToRange
  | .lateral q => .lateral q.likePrefixToRange
  | .unnest e => .unnest e.likePrefixExpr
  | .reach et near far tt tk sk => .reach et near far tt tk (exprsLikePrefix sk)
  | .minDepthReach et near far tt tk sk => .minDepthReach et near far tt tk (exprsLikePrefix sk)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (exprsLikePrefix sk) (namedExprsLikePrefix sc)
      (exprListsLikePrefix prior) (keyFiltersLikePrefix kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail seed.likePrefixToRange et near far eid tt tk tc md (keyFiltersLikePrefix kf)

def itemListLikePrefix : List Item → List Item
  | [] => []
  | i :: rest => i.likePrefix :: itemListLikePrefix rest

def fromsLikePrefix : List From → List From
  | [] => []
  | .item i :: rest => .item i.likePrefix :: fromsLikePrefix rest
  | .leftJoin is on :: rest =>
    .leftJoin (itemListLikePrefix is) (likePrefixPred on.likePrefixExpr) :: fromsLikePrefix rest

def optExprsLikePrefix : Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (exprsLikePrefix ks)

/-- Rewrite `startsWith` prefix predicates to range bounds throughout a `Select`. -/
def Select.likePrefixToRange : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d (itemsLikePrefix items) (fromsLikePrefix froms)
      (predsLikePrefix filter) (optExprsLikePrefix grp) ord off lim
  | .unionAll names a b => .unionAll names a.likePrefixToRange b.likePrefixToRange
end

/-- `expr.like-range`: rewrite ASCII prefix `STARTS WITH` predicates into range bounds. -/
def likePrefixToRange (q : Query) : Query := q.likePrefixToRange

private theorem itemsLikePrefix_names :
    ∀ its : List (Expr × String), (itemsLikePrefix its).map Prod.snd = its.map Prod.snd
  | [] => by simp [itemsLikePrefix]
  | (_, _) :: rest => by simp [itemsLikePrefix, itemsLikePrefix_names rest]

private theorem itemListLikePrefix_map_nullRow {α : Type} :
    ∀ is : List Item,
      (itemListLikePrefix is).map (fun _ => nullRow (α := α)) =
        is.map (fun _ => nullRow (α := α))
  | [] => by simp [itemListLikePrefix]
  | _ :: rest => by simp [itemListLikePrefix, itemListLikePrefix_map_nullRow rest]

theorem likePrefixToRange_outputNames :
    ∀ q : Query, (likePrefixToRange q).outputNames = q.outputNames
  | .mk .. => by simp [likePrefixToRange, Select.likePrefixToRange, Select.outputNames, itemsLikePrefix_names]
  | .unionAll .. => by simp [likePrefixToRange, Select.likePrefixToRange, Select.outputNames]

section LikePrefixSound
variable {α : Type} [Scalar α] [DecidableEq α]

omit [DecidableEq α] in
private theorem isTrue_andCell' (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  unfold isTrue andCell boolCell truthOf
  cases a.bind Scalar.truth with
  | none =>
    cases b.bind Scalar.truth with
    | none => rfl
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]
  | some x =>
    cases x <;> cases b.bind Scalar.truth with
    | none => simp [and3, Scalar.truth_ofBool]
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]

omit [DecidableEq α] in
private theorem isTrue_orCell' (a b : Option α) :
    isTrue (orCell a b) = (isTrue a || isTrue b) := by
  unfold isTrue orCell boolCell truthOf
  cases a.bind Scalar.truth with
  | none =>
    cases b.bind Scalar.truth with
    | none => rfl
    | some y => cases y <;> simp [or3, Scalar.truth_ofBool]
  | some x =>
    cases x <;> cases b.bind Scalar.truth with
    | none => simp [or3, Scalar.truth_ofBool]
    | some y => cases y <;> simp [or3, Scalar.truth_ofBool]

private theorem isTrue_evalExpr_likePrefixPred (h : PrefixRangeLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, isTrue (evalExpr db S grp (likePrefixPred e)) = isTrue (evalExpr db S grp e)
  | .strPred .startsWith a (.lit (.string pfx)) => by
    simp only [likePrefixPred]
    cases hnp : nextPrefix pfx with
    | none => rfl
    | some hi =>
      simp only [evalExpr, isTrue_andCell']
      exact (h.startsWith_range (evalExpr db S grp a) pfx hi hnp).symm
  | .and a b => by
    simp only [likePrefixPred, evalExpr, isTrue_andCell',
      isTrue_evalExpr_likePrefixPred h db S grp a,
      isTrue_evalExpr_likePrefixPred h db S grp b]
  | .or a b => by
    simp only [likePrefixPred, evalExpr, isTrue_orCell',
      isTrue_evalExpr_likePrefixPred h db S grp a,
      isTrue_evalExpr_likePrefixPred h db S grp b]
  | .col .. | .lit _ | .countStar | .cmp .. | .arith .. | .not _
  | .isNull _ | .isNotNull _ | .caseWhen .. | .size _ | .abs _
  | .strPred .endsWith _ _ | .strPred .contains _ _
  | .strPred .startsWith _ (.col ..) | .strPred .startsWith _ (.lit (.int _))
  | .strPred .startsWith _ (.lit (.float _)) | .strPred .startsWith _ (.lit (.bool _))
  | .strPred .startsWith _ (.lit .null)
  | .strPred .startsWith _ (.cmp ..) | .strPred .startsWith _ (.arith ..)
  | .strPred .startsWith _ (.and ..) | .strPred .startsWith _ (.or ..)
  | .strPred .startsWith _ (.not _) | .strPred .startsWith _ (.isNull _)
  | .strPred .startsWith _ (.isNotNull _) | .strPred .startsWith _ (.caseWhen ..)
  | .strPred .startsWith _ (.size _) | .strPred .startsWith _ (.abs _)
  | .strPred .startsWith _ (.strPred ..) | .strPred .startsWith _ (.fn ..)
  | .strPred .startsWith _ .countStar | .strPred .startsWith _ (.agg ..)
  | .strPred .startsWith _ (.exists _) | .strPred .startsWith _ (.sub _)
  | .strPred .startsWith _ (.array _)
  | .fn .. | .agg .. | .exists _ | .sub _ | .array _ => rfl

mutual
private theorem evalExpr_likePrefixExpr (h : PrefixRangeLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp e.likePrefixExpr = evalExpr db S grp e
  | .col .. | .lit _ | .countStar => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp only [Expr.likePrefixExpr, evalExpr,
      evalExpr_likePrefixExpr h db S grp a, evalExpr_likePrefixExpr h db S grp b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => by
    simp only [Expr.likePrefixExpr, evalExpr, evalExpr_likePrefixExpr h db S grp a]
  | .caseWhen arms d => by
    simp only [Expr.likePrefixExpr, evalExpr,
      evalExpr_likePrefixExpr h db S grp d]
    exact caseCell_armsLikePrefix h db S grp arms (evalExpr db S grp d)
  | .fn _ xs | .array xs => by
    simp only [Expr.likePrefixExpr, evalExpr, evalValues_likePrefix h db S grp xs]
  | .agg fn a => by
    simp only [Expr.likePrefixExpr, evalExpr]
    congr 1
    exact List.map_congr_left fun lv _ => evalExpr_likePrefixExpr h db (S.dropLast ++ [lv]) [] a
  | .exists q => by
    simp only [Expr.likePrefixExpr, evalExpr, evalSelect_likePrefixToRange h db S q]
  | .sub q => by
    simp only [Expr.likePrefixExpr, evalExpr, evalSelect_likePrefixToRange h db S q]

private theorem caseCell_armsLikePrefix (h : PrefixRangeLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ (arms : List (Expr × Expr)) (d : Option α),
      caseCell (evalArms db S grp (armsLikePrefix arms)) d = caseCell (evalArms db S grp arms) d
  | [], _ => rfl
  | (c, v) :: rest, d => by
    simp only [armsLikePrefix, evalArms, caseCell,
      isTrue_evalExpr_likePrefixPred h db S grp c.likePrefixExpr,
      evalExpr_likePrefixExpr h db S grp c,
      evalExpr_likePrefixExpr h db S grp v,
      caseCell_armsLikePrefix h db S grp rest d]

private theorem evalValues_likePrefix (h : PrefixRangeLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, evalValues db S grp (exprsLikePrefix xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [exprsLikePrefix, evalValues,
      evalExpr_likePrefixExpr h db S grp e, evalValues_likePrefix h db S grp rest]

private theorem holdsAll_predsLikePrefix (h : PrefixRangeLaws α)
    (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S (predsLikePrefix fs) = holdsAll db S fs
  | [] => rfl
  | e :: rest => by
    simp only [predsLikePrefix, holdsAll,
      isTrue_evalExpr_likePrefixPred h db S [] e.likePrefixExpr,
      evalExpr_likePrefixExpr h db S [] e,
      holdsAll_predsLikePrefix h db S rest]

private theorem evalValueLists_likePrefix (h : PrefixRangeLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xss : List (List Expr), evalValueLists db S grp (exprListsLikePrefix xss) = evalValueLists db S grp xss
  | [] => by simp [exprListsLikePrefix]
  | xs :: rest => by
    simp only [exprListsLikePrefix, evalValueLists,
      evalValues_likePrefix h db S grp xs, evalValueLists_likePrefix h db S grp rest]

private theorem evalNamedExprs_likePrefix (h : PrefixRangeLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List (String × Expr), evalNamedExprs db S grp (namedExprsLikePrefix xs) = evalNamedExprs db S grp xs
  | [] => by simp [namedExprsLikePrefix]
  | (_, e) :: rest => by
    simp only [namedExprsLikePrefix, evalNamedExprs,
      evalExpr_likePrefixExpr h db S grp e, evalNamedExprs_likePrefix h db S grp rest]

private theorem evalKeyFilters_likePrefix (h : PrefixRangeLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ kf : List (Nat × Expr), evalKeyFilters db S grp (keyFiltersLikePrefix kf) = evalKeyFilters db S grp kf
  | [] => by simp [keyFiltersLikePrefix]
  | (_, e) :: rest => by
    simp only [keyFiltersLikePrefix, evalKeyFilters,
      evalExpr_likePrefixExpr h db S grp e, evalKeyFilters_likePrefix h db S grp rest]

private theorem evalItems_likePrefix (h : PrefixRangeLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ its : List (Expr × String), evalItems db S grp (itemsLikePrefix its) = evalItems db S grp its
  | [] => by simp [itemsLikePrefix]
  | (e, _) :: rest => by
    simp only [itemsLikePrefix, evalItems,
      evalExpr_likePrefixExpr h db S grp e, evalItems_likePrefix h db S grp rest]

private theorem evalItem_likePrefix (h : PrefixRangeLaws α)
    (db : Tables α) (S : Stack α) (cur : Level α) :
    ∀ it : Item, evalItem db S cur it.likePrefix = evalItem db S cur it
  | .table _ | .windowAgg .. => by simp [Item.likePrefix]
  | .derived q => by simp only [Item.likePrefix, evalItem, evalSelect_likePrefixToRange h db S q]
  | .lateral q => by simp only [Item.likePrefix, evalItem, evalSelect_likePrefixToRange h db (S ++ [cur]) q]
  | .unnest e => by simp only [Item.likePrefix, evalItem, evalExpr_likePrefixExpr h db (S ++ [cur]) [] e]
  | .reach _ _ _ _ _ sk => by simp only [Item.likePrefix, evalItem, evalValues_likePrefix h db (S ++ [cur]) [] sk]
  | .minDepthReach _ _ _ _ _ sk => by simp only [Item.likePrefix, evalItem, evalValues_likePrefix h db (S ++ [cur]) [] sk]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
    simp only [Item.likePrefix, evalItem,
      evalValues_likePrefix h db (S ++ [cur]) [] sk,
      evalNamedExprs_likePrefix h db (S ++ [cur]) [] sc,
      evalValueLists_likePrefix h db (S ++ [cur]) [] prior,
      evalKeyFilters_likePrefix h db (S ++ [cur]) [] kf]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf => by
    simp only [Item.likePrefix, evalItem,
      evalSelect_likePrefixToRange h db S seed,
      evalKeyFilters_likePrefix h db S [] kf]

private theorem crossItems_likePrefix (h : PrefixRangeLaws α)
    (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)),
      crossItems db S (itemListLikePrefix is) acc = crossItems db S is acc
  | [], _ => by simp [itemListLikePrefix]
  | i :: rest, acc => by
    simp only [itemListLikePrefix, crossItems]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv i.likePrefix).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_likePrefix h db S lv i]
    rw [hstep]
    exact crossItems_likePrefix h db S rest _

private theorem evalFroms_likePrefix (h : PrefixRangeLaws α)
    (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (fromsLikePrefix fs) acc = evalFroms db S fs acc
  | [], _ => by simp [fromsLikePrefix]
  | .item i :: rest, acc => by
    simp only [fromsLikePrefix, evalFroms]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv i.likePrefix).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_likePrefix h db S lv i]
    rw [hstep]
    exact evalFroms_likePrefix h db S rest _
  | .leftJoin is on :: rest, acc => by
    simp only [fromsLikePrefix, evalFroms]
    have hstep : (acc.flatMap fun lv =>
          let ms := (crossItems db S (itemListLikePrefix is) [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (likePrefixPred on.likePrefixExpr))
          if ms.isEmpty then [lv ++ (itemListLikePrefix is).map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [crossItems_likePrefix h db S is [lv], itemListLikePrefix_map_nullRow]
      have hfilt : ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (likePrefixPred on.likePrefixExpr))) =
          ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ => by
          rw [isTrue_evalExpr_likePrefixPred h db (S ++ [lv']) [] on.likePrefixExpr,
              evalExpr_likePrefixExpr h db (S ++ [lv']) [] on]
      rw [hfilt]
    rw [hstep]
    exact evalFroms_likePrefix h db S rest _

private theorem evalSelect_likePrefixToRange (h : PrefixRangeLaws α)
    (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S q.likePrefixToRange = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    unfold Select.likePrefixToRange
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ ?_ ?_
    · rw [evalFroms_likePrefix h db S froms [[]]]
      apply List.filter_congr; intro cur _
      exact holdsAll_predsLikePrefix h db (S ++ [cur]) filter
    · intro kept
      cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | nil => rfl
        | cons k ks' =>
          simp only [optExprsLikePrefix, exprsLikePrefix]
          have hkeys : (fun cur => evalKeys db (S ++ [cur]) (k.likePrefixExpr :: exprsLikePrefix ks')) =
              (fun cur => evalKeys db (S ++ [cur]) (k :: ks')) := by
            funext cur
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
            exact evalValues_likePrefix h db (S ++ [cur]) [] (k :: ks')
          rw [hkeys]
    · intro pr
      exact evalItems_likePrefix h db (S ++ [pr.1]) pr.2 items
  | .unionAll names a b => by
    simp only [Select.likePrefixToRange, evalSelect,
      evalSelect_likePrefixToRange h db S a, evalSelect_likePrefixToRange h db S b]
end

/-- Soundness of `expr.like-range` under `PrefixRangeLaws α`. -/
theorem likePrefixToRange_sound (h : PrefixRangeLaws α) (db : Tables α) (q : Query) :
    evalQuery db (likePrefixToRange q) = evalQuery db q :=
  evalSelect_likePrefixToRange h db [] q

end LikePrefixSound

end CypherLean.Sql
