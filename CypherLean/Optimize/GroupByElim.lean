import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Proof.WellFormed
import CypherLean.Optimize.DistinctTopK

/-!
# Verified Constant `GROUP BY` Key Drop & Primary-Key `GROUP BY` Elimination

Two verified passes:

1. **`dropConstGroupByKeys`** (`agg.const-keys`):
   Removes literal expressions (`.lit _`) from `GROUP BY` lists when at least one
   non-literal key remains (or collapses an all-literal list to a single key so an
   empty input still produces 0 rows instead of turning into a global aggregate).
   Preserves `evalQuery db` row-for-row (`dropConstGroupByKeys_sound`).

2. **`groupByElim`** (`agg.groupby-elim`):
   When a `SELECT` scans a single mapped node table (`froms = [.item (.table nm.table)]`),
   every primary-key column of `nm.key` appears in `GROUP BY` as `.col lvl 0 c`, and
   every output expression either contains no aggregates or only singleton-rewritable
   aggregates (`.countStar`, `.agg .count`, `.agg .countDistinct`, `.agg .collectList`),
   drops `GROUP BY` (`some ks → none`) and rewrites each singleton aggregate into its
   equivalent scalar expression.
   Preserves `evalQuery db` row-for-row on valid databases (`groupByElim_sound`).
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Part 1: Drop constant `GROUP BY` keys (`agg.const-keys`) -/

def isLitExpr : Expr → Bool
  | .lit _ => true
  | _ => false

/-- Drop literal keys from a `GROUP BY` key list. If all keys are literals and the
list is non-empty, keep the first one so an empty input stays empty. -/
def dropConstKeys : List Expr → List Expr
  | [] => []
  | k :: rest =>
    let nonConst := (k :: rest).filter (fun e => !isLitExpr e)
    if nonConst.isEmpty then [k] else nonConst

def dropConstGroupBySelect (_lvl : Nat) : Select → Select
  | .mk d items froms filter (some ks) ord off lim =>
    .mk d items froms filter (some (dropConstKeys ks)) ord off lim
  | q => q

def dropConstGroupByKeys (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) dropConstGroupBySelect 0

theorem dropConstGroupBySelect_outputNames (lvl : Nat) :
    ∀ q : Select, (dropConstGroupBySelect lvl q).outputNames = q.outputNames
  | .mk _ _ _ _ (some _) _ _ _ => rfl
  | .mk _ _ _ _ none _ _ _ => rfl
  | .unionAll .. => rfl

theorem dropConstGroupByKeys_outputNames (q : Query) :
    (dropConstGroupByKeys q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ dropConstGroupBySelect_outputNames 0 q

section DropConstSoundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem groupBy_congr_equiv {β₁ β₂ γ : Type} [DecidableEq β₁] [DecidableEq β₂]
    (f : γ → β₁) (g : γ → β₂)
    (heq : ∀ x y, f x = f y ↔ g x = g y) :
    ∀ xs : List γ, groupBy f xs = groupBy g xs := by
  suffices ∀ (n : Nat) (xs : List γ), xs.length ≤ n → groupBy f xs = groupBy g xs by
    intro xs; exact this xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hlen
    cases xs with
    | nil => simp [groupBy]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro xs hlen
    cases xs with
    | nil => simp [groupBy]
    | cons x rest =>
      simp only [groupBy]
      have hsame : rest.filter (fun y => decide (f y = f x)) = rest.filter (fun y => decide (g y = g x)) :=
        List.filter_congr fun y _ => by simp [heq y x]
      have hdiff : rest.filter (fun y => !decide (f y = f x)) = rest.filter (fun y => !decide (g y = g x)) :=
        List.filter_congr fun y _ => by simp [heq y x]
      rw [hsame, hdiff]
      congr 1
      exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega))

private theorem evalExpr_lit_const (db : Tables α) (S₁ S₂ : Stack α) (e : Expr)
    (hlit : isLitExpr e = true) :
    evalExpr db S₁ [] e = evalExpr db S₂ [] e := by
  cases e with
  | lit v => rfl
  | _ => simp [isLitExpr] at hlit

private theorem evalKeys_eq_iff_filter_nonLit (db : Tables α) (S₁ S₂ : Stack α) :
    ∀ ks : List Expr,
      (evalKeys db S₁ ks = evalKeys db S₂ ks) ↔
      (evalKeys db S₁ (ks.filter (fun e => !isLitExpr e)) =
       evalKeys db S₂ (ks.filter (fun e => !isLitExpr e)))
  | [] => by simp [evalKeys]
  | k :: rest => by
    have ih := evalKeys_eq_iff_filter_nonLit db S₁ S₂ rest
    cases h : isLitExpr k with
    | true =>
      have hk := evalExpr_lit_const db S₁ S₂ k h
      simp [evalKeys, h, hk, ih]
    | false =>
      simp [evalKeys, h, ih]

private theorem evalKeys_all_lit_eq (db : Tables α) (S₁ S₂ : Stack α) :
    ∀ ks : List Expr, (ks.filter (fun e => !isLitExpr e)).isEmpty = true →
      evalKeys db S₁ ks = evalKeys db S₂ ks
  | [], _ => rfl
  | k :: rest, h => by
    cases hk : isLitExpr k with
    | false => simp [hk] at h
    | true =>
      simp only [List.filter_cons, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp [evalKeys, evalExpr_lit_const db S₁ S₂ k hk, evalKeys_all_lit_eq db S₁ S₂ rest h]

private theorem evalKeys_dropConstKeys_iff (db : Tables α) (S : Stack α)
    (ks : List Expr) (x y : Level α) :
    evalKeys db (S ++ [x]) (dropConstKeys ks) = evalKeys db (S ++ [y]) (dropConstKeys ks) ↔
    evalKeys db (S ++ [x]) ks = evalKeys db (S ++ [y]) ks := by
  cases ks with
  | nil => simp [dropConstKeys]
  | cons k rest =>
    simp only [dropConstKeys]
    split
    · rename_i hemp
      have h1 := evalKeys_all_lit_eq db (S ++ [x]) (S ++ [y]) (k :: rest) hemp
      have hklit : isLitExpr k = true := by
        cases hk : isLitExpr k with
        | true => rfl
        | false => simp [hk] at hemp
      have h2 : evalKeys db (S ++ [x]) [k] = evalKeys db (S ++ [y]) [k] := by
        simp [evalKeys, evalExpr_lit_const db (S ++ [x]) (S ++ [y]) k hklit]
      simp [h1, h2]
    · exact (evalKeys_eq_iff_filter_nonLit db (S ++ [x]) (S ++ [y]) (k :: rest)).symm

theorem dropConstGroupBySelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (dropConstGroupBySelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | none => rfl
    | some ks =>
      cases ks with
      | nil => rfl
      | cons k rest =>
        simp only [dropConstGroupBySelect]
        have hne : dropConstKeys (k :: rest) ≠ [] := by
          simp only [dropConstKeys]
          split
          · simp
          · rename_i h; exact fun he => h (by simp [he])
        cases hdk : dropConstKeys (k :: rest) with
        | nil => exact absurd hdk hne
        | cons k' rest' =>
          apply evalSelect_mk_congr db S S d items items froms froms filter filter
            (some (k' :: rest')) (some (k :: rest)) ord off lim rfl _ (fun _ => rfl)
          intro kept
          dsimp only
          congr 1
          apply groupBy_congr_equiv
          intro x y
          rw [← hdk]
          exact evalKeys_dropConstKeys_iff db S (k :: rest) x y

theorem dropConstGroupByKeys_sound (db : Tables α) (q : Query) :
    evalQuery db (dropConstGroupByKeys q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => dropConstGroupBySelect_sound db S q) [] q

end DropConstSoundness

/-! ## Part 2: Primary-key `GROUP BY` elimination (`agg.groupby-elim`) -/

/- Whether an expression contains no aggregate calls (`.countStar` or `.agg`). -/
mutual
def Expr.hasNoAgg : Expr → Bool
  | .col _ _ _ | .lit _ => true
  | .countStar | .agg _ _ => false
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    a.hasNoAgg && b.hasNoAgg
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => a.hasNoAgg
  | .caseWhen arms d => armsHasNoAgg arms && d.hasNoAgg
  | .fn _ xs | .array xs => exprsHasNoAgg xs
  | .exists _ | .sub _ => true

def armsHasNoAgg : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => c.hasNoAgg && v.hasNoAgg && armsHasNoAgg rest

def exprsHasNoAgg : List Expr → Bool
  | [] => true
  | e :: rest => e.hasNoAgg && exprsHasNoAgg rest
end

/- Rewrite singleton-group aggregates in an expression into scalar expressions.
Returns `none` if an unsupported aggregate (e.g. `sum`, `avg`, `min`, `max`) appears. -/
mutual
def rewriteSingletonAgg : Expr → Option Expr
  | e@(.col _ _ _) => some e
  | e@(.lit _) => some e
  | .countStar => some (.lit (.int 1))
  | .agg .count a =>
    if a.hasNoAgg then some (.caseWhen [(.isNull a, .lit (.int 0))] (.lit (.int 1))) else none
  | .agg .countDistinct a =>
    if a.hasNoAgg then some (.caseWhen [(.isNull a, .lit (.int 0))] (.lit (.int 1))) else none
  | .agg .collectList a =>
    if a.hasNoAgg then some (.array [a]) else none
  | .agg _ _ => none
  | .cmp op a b => do
    let a' ← rewriteSingletonAgg a
    let b' ← rewriteSingletonAgg b
    some (.cmp op a' b')
  | .arith op a b => do
    let a' ← rewriteSingletonAgg a
    let b' ← rewriteSingletonAgg b
    some (.arith op a' b')
  | .and a b => do
    let a' ← rewriteSingletonAgg a
    let b' ← rewriteSingletonAgg b
    some (.and a' b')
  | .or a b => do
    let a' ← rewriteSingletonAgg a
    let b' ← rewriteSingletonAgg b
    some (.or a' b')
  | .not a => (.not ·) <$> rewriteSingletonAgg a
  | .isNull a => (.isNull ·) <$> rewriteSingletonAgg a
  | .isNotNull a => (.isNotNull ·) <$> rewriteSingletonAgg a
  | .size a => (.size ·) <$> rewriteSingletonAgg a
  | .abs a => (.abs ·) <$> rewriteSingletonAgg a
  | .strPred op a b => do
    let a' ← rewriteSingletonAgg a
    let b' ← rewriteSingletonAgg b
    some (.strPred op a' b')
  | .caseWhen arms d => do
    let arms' ← rewriteSingletonAggArms arms
    let d' ← rewriteSingletonAgg d
    some (.caseWhen arms' d')
  | .fn name xs => (.fn name ·) <$> rewriteSingletonAggList xs
  | .array xs => .array <$> rewriteSingletonAggList xs
  | e@(.exists _) => some e
  | e@(.sub _) => some e

def rewriteSingletonAggArms : List (Expr × Expr) → Option (List (Expr × Expr))
  | [] => some []
  | (c, v) :: rest => do
    let c' ← rewriteSingletonAgg c
    let v' ← rewriteSingletonAgg v
    let rest' ← rewriteSingletonAggArms rest
    some ((c', v') :: rest')

def rewriteSingletonAggList : List Expr → Option (List Expr)
  | [] => some []
  | e :: rest => do
    let e' ← rewriteSingletonAgg e
    let rest' ← rewriteSingletonAggList rest
    some (e' :: rest')
end

def rewriteSingletonAggItems : List (Expr × String) → Option (List (Expr × String))
  | [] => some []
  | (e, n) :: rest => do
    let e' ← rewriteSingletonAgg e
    let rest' ← rewriteSingletonAggItems rest
    some ((e', n) :: rest')

/-- Whether `ks` contains `.col lvl pos col`. -/
def keysContainCol (lvl pos : Nat) (col : String) (ks : List Expr) : Bool :=
  ks.any fun e =>
    match e with
    | .col l p c => l == lvl && p == pos && c == col
    | _ => false

/-- Whether `froms` is a single mapped node-table scan whose full primary key is in `ks`. -/
def isGroupByPkUnique (m : Mapping) (lvl : Nat) (froms : List From) (ks : List Expr) : Bool :=
  match froms with
  | [.item (.table tbl)] =>
    m.nodes.any fun nm =>
      nm.table == tbl && !nm.key.isEmpty &&
      nm.key.all fun k => keysContainCol lvl 0 k ks
  | _ => false

/-- Drop `GROUP BY` on a single `Select` when its input is already PK-unique on `ks`
and all output aggregates can be rewritten to singleton-group scalar expressions. -/
def groupByElimSelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk d items froms filter (some ks) ord off lim =>
    if !ks.isEmpty && isGroupByPkUnique m lvl froms ks then
      match rewriteSingletonAggItems items with
      | some items' => .mk d items' froms filter none ord off lim
      | none => .mk d items froms filter (some ks) ord off lim
    else
      .mk d items froms filter (some ks) ord off lim
  | q => q

/-- Bottom-up primary-key `GROUP BY` elimination across a full SQL query. -/
def groupByElim (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (groupByElimSelect m) 0

private theorem rewriteSingletonAggItems_names :
    ∀ {items items' : List (Expr × String)},
      rewriteSingletonAggItems items = some items' →
      items'.map Prod.snd = items.map Prod.snd
  | [], _, h => by cases h; rfl
  | (e, n) :: rest, items', h => by
    simp only [rewriteSingletonAggItems, Option.bind_eq_bind] at h
    cases he : rewriteSingletonAgg e with
    | none => simp [he] at h
    | some e' =>
      rw [he] at h
      cases hr : rewriteSingletonAggItems rest with
      | none => simp [hr] at h
      | some rest' =>
        rw [hr] at h
        cases h
        exact congrArg (n :: ·) (rewriteSingletonAggItems_names hr)

theorem groupByElimSelect_outputNames (m : Mapping) (lvl : Nat) :
    ∀ q : Select, (groupByElimSelect m lvl q).outputNames = q.outputNames
  | .mk d items froms filter (some ks) ord off lim => by
    simp only [groupByElimSelect]
    split
    · cases h : rewriteSingletonAggItems items with
      | none => rfl
      | some items' =>
        simp only [Select.outputNames]
        exact rewriteSingletonAggItems_names h
    · rfl
  | .mk _ _ _ _ none _ _ _ => rfl
  | .unionAll .. => rfl

theorem groupByElim_outputNames (m : Mapping) (q : Query) :
    (groupByElim m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (groupByElimSelect_outputNames m) 0 q

section GroupByElimSoundness
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem evalExpr_hasNoAgg_grp_irrel (db : Tables α) (S : Stack α)
    (g₁ g₂ : List (Level α)) :
    ∀ e : Expr, e.hasNoAgg = true → evalExpr db S g₁ e = evalExpr db S g₂ e
  | .col _ _ _, _ | .lit _, _ | .exists _, _ | .sub _, _ => rfl
  | .countStar, h | .agg _ _, h => by simp [Expr.hasNoAgg] at h
  | .cmp op a b, h => by
    simp only [Expr.hasNoAgg, Bool.and_eq_true] at h
    simp [evalExpr, evalExpr_hasNoAgg_grp_irrel db S g₁ g₂ a h.1,
      evalExpr_hasNoAgg_grp_irrel db S g₁ g₂ b h.2]
  | .arith op a b, h => by
    simp only [Expr.hasNoAgg, Bool.and_eq_true] at h
    simp [evalExpr, evalExpr_hasNoAgg_grp_irrel db S g₁ g₂ a h.1,
      evalExpr_hasNoAgg_grp_irrel db S g₁ g₂ b h.2]
  | .and a b, h => by
    simp only [Expr.hasNoAgg, Bool.and_eq_true] at h
    simp [evalExpr, evalExpr_hasNoAgg_grp_irrel db S g₁ g₂ a h.1,
      evalExpr_hasNoAgg_grp_irrel db S g₁ g₂ b h.2]
  | .or a b, h => by
    simp only [Expr.hasNoAgg, Bool.and_eq_true] at h
    simp [evalExpr, evalExpr_hasNoAgg_grp_irrel db S g₁ g₂ a h.1,
      evalExpr_hasNoAgg_grp_irrel db S g₁ g₂ b h.2]
  | .strPred op a b, h => by
    simp only [Expr.hasNoAgg, Bool.and_eq_true] at h
    simp [evalExpr, evalExpr_hasNoAgg_grp_irrel db S g₁ g₂ a h.1,
      evalExpr_hasNoAgg_grp_irrel db S g₁ g₂ b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp [evalExpr, evalExpr_hasNoAgg_grp_irrel db S g₁ g₂ a h]
  | .caseWhen arms d, h => by
    simp only [Expr.hasNoAgg, Bool.and_eq_true] at h
    simp [evalExpr, evalArms_hasNoAgg_grp_irrel db S g₁ g₂ arms h.1,
      evalExpr_hasNoAgg_grp_irrel db S g₁ g₂ d h.2]
  | .fn name xs, h | .array xs, h => by
    simp [evalExpr, evalValues_hasNoAgg_grp_irrel db S g₁ g₂ xs h]

private theorem evalArms_hasNoAgg_grp_irrel (db : Tables α) (S : Stack α)
    (g₁ g₂ : List (Level α)) :
    ∀ arms : List (Expr × Expr), armsHasNoAgg arms = true →
      evalArms db S g₁ arms = evalArms db S g₂ arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [armsHasNoAgg, Bool.and_eq_true] at h
    simp [evalArms, evalExpr_hasNoAgg_grp_irrel db S g₁ g₂ c h.1.1,
      evalExpr_hasNoAgg_grp_irrel db S g₁ g₂ v h.1.2,
      evalArms_hasNoAgg_grp_irrel db S g₁ g₂ rest h.2]

private theorem evalValues_hasNoAgg_grp_irrel (db : Tables α) (S : Stack α)
    (g₁ g₂ : List (Level α)) :
    ∀ xs : List Expr, exprsHasNoAgg xs = true →
      evalValues db S g₁ xs = evalValues db S g₂ xs
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsHasNoAgg, Bool.and_eq_true] at h
    simp [evalValues, evalExpr_hasNoAgg_grp_irrel db S g₁ g₂ e h.1,
      evalValues_hasNoAgg_grp_irrel db S g₁ g₂ rest h.2]
end

private theorem dropLast_append_singleton {β : Type} (xs : List β) (x : β) :
    (xs ++ [x]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons z zs =>
      simp only [List.cons_append, List.dropLast]
      exact congrArg (y :: ·) ih

mutual
private theorem evalExpr_rewriteSingletonAgg (db : Tables α) (S : Stack α) (lv : Level α) :
    ∀ {e e' : Expr}, rewriteSingletonAgg e = some e' →
      evalExpr db (S ++ [lv]) [lv] e' = evalExpr db (S ++ [lv]) [lv] e
  | .col _ _ _, _, h | .lit _, _, h | .exists _, _, h | .sub _, _, h => by
    cases h; rfl
  | .countStar, _, h => by
    cases h
    simp [evalExpr, Scalar.ofLit_one]
  | .agg .count a, _, h => by
    simp only [rewriteSingletonAgg] at h
    split at h
    · rename_i hno
      cases h
      have ha : evalExpr db ((S ++ [lv]).dropLast ++ [lv]) [] a =
          evalExpr db (S ++ [lv]) [lv] a := by
        rw [dropLast_append_singleton]
        exact evalExpr_hasNoAgg_grp_irrel db (S ++ [lv]) [] [lv] a hno
      simp only [evalExpr, evalArms, caseCell, List.map_cons, List.map_nil, ha]
      cases evalExpr db (S ++ [lv]) [lv] a with
      | none =>
        simp [isTrue, truthOf, Scalar.truth_ofBool, Scalar.ofLit_zero, aggCells]
      | some x =>
        simp [isTrue, truthOf, Scalar.truth_ofBool, Scalar.ofLit_one, aggCells]
    · cases h
  | .agg .countDistinct a, _, h => by
    simp only [rewriteSingletonAgg] at h
    split at h
    · rename_i hno
      cases h
      have ha : evalExpr db ((S ++ [lv]).dropLast ++ [lv]) [] a =
          evalExpr db (S ++ [lv]) [lv] a := by
        rw [dropLast_append_singleton]
        exact evalExpr_hasNoAgg_grp_irrel db (S ++ [lv]) [] [lv] a hno
      simp only [evalExpr, evalArms, caseCell, List.map_cons, List.map_nil, ha]
      cases evalExpr db (S ++ [lv]) [lv] a with
      | none =>
        simp [isTrue, truthOf, Scalar.truth_ofBool, Scalar.ofLit_zero, aggCells, uniqueBy]
      | some x =>
        simp [isTrue, truthOf, Scalar.truth_ofBool, Scalar.ofLit_one, aggCells, uniqueBy]
    · cases h
  | .agg .collectList a, _, h => by
    simp only [rewriteSingletonAgg] at h
    split at h
    · rename_i hno
      cases h
      have ha : evalExpr db ((S ++ [lv]).dropLast ++ [lv]) [] a =
          evalExpr db (S ++ [lv]) [lv] a := by
        rw [dropLast_append_singleton]
        exact evalExpr_hasNoAgg_grp_irrel db (S ++ [lv]) [] [lv] a hno
      simp only [evalExpr, evalValues, aggCells, List.map_cons, List.map_nil, ha]
    · cases h
  | .agg .countStar _, _, h | .agg .sum _, _, h | .agg .avg _, _, h
  | .agg .min _, _, h | .agg .max _, _, h | .agg .collect _, _, h
  | .agg .collectDistinct _, _, h => by
    simp [rewriteSingletonAgg] at h
  | .cmp op a b, _, h => by
    simp only [rewriteSingletonAgg, Option.bind_eq_bind] at h
    cases ha : rewriteSingletonAgg a with
    | none => simp [ha] at h
    | some a' =>
      rw [ha] at h
      cases hb : rewriteSingletonAgg b with
      | none => simp [hb] at h
      | some b' =>
        rw [hb] at h; cases h
        simp [evalExpr, evalExpr_rewriteSingletonAgg db S lv ha,
          evalExpr_rewriteSingletonAgg db S lv hb]
  | .arith op a b, _, h => by
    simp only [rewriteSingletonAgg, Option.bind_eq_bind] at h
    cases ha : rewriteSingletonAgg a with
    | none => simp [ha] at h
    | some a' =>
      rw [ha] at h
      cases hb : rewriteSingletonAgg b with
      | none => simp [hb] at h
      | some b' =>
        rw [hb] at h; cases h
        simp [evalExpr, evalExpr_rewriteSingletonAgg db S lv ha,
          evalExpr_rewriteSingletonAgg db S lv hb]
  | .and a b, _, h => by
    simp only [rewriteSingletonAgg, Option.bind_eq_bind] at h
    cases ha : rewriteSingletonAgg a with
    | none => simp [ha] at h
    | some a' =>
      rw [ha] at h
      cases hb : rewriteSingletonAgg b with
      | none => simp [hb] at h
      | some b' =>
        rw [hb] at h; cases h
        simp [evalExpr, evalExpr_rewriteSingletonAgg db S lv ha,
          evalExpr_rewriteSingletonAgg db S lv hb]
  | .or a b, _, h => by
    simp only [rewriteSingletonAgg, Option.bind_eq_bind] at h
    cases ha : rewriteSingletonAgg a with
    | none => simp [ha] at h
    | some a' =>
      rw [ha] at h
      cases hb : rewriteSingletonAgg b with
      | none => simp [hb] at h
      | some b' =>
        rw [hb] at h; cases h
        simp [evalExpr, evalExpr_rewriteSingletonAgg db S lv ha,
          evalExpr_rewriteSingletonAgg db S lv hb]
  | .strPred op a b, _, h => by
    simp only [rewriteSingletonAgg, Option.bind_eq_bind] at h
    cases ha : rewriteSingletonAgg a with
    | none => simp [ha] at h
    | some a' =>
      rw [ha] at h
      cases hb : rewriteSingletonAgg b with
      | none => simp [hb] at h
      | some b' =>
        rw [hb] at h; cases h
        simp [evalExpr, evalExpr_rewriteSingletonAgg db S lv ha,
          evalExpr_rewriteSingletonAgg db S lv hb]
  | .not a, _, h => by
    simp only [rewriteSingletonAgg, Option.map_eq_map] at h
    cases ha : rewriteSingletonAgg a with
    | none => simp [ha] at h
    | some a' => rw [ha] at h; cases h; simp [evalExpr, evalExpr_rewriteSingletonAgg db S lv ha]
  | .isNull a, _, h => by
    simp only [rewriteSingletonAgg, Option.map_eq_map] at h
    cases ha : rewriteSingletonAgg a with
    | none => simp [ha] at h
    | some a' => rw [ha] at h; cases h; simp [evalExpr, evalExpr_rewriteSingletonAgg db S lv ha]
  | .isNotNull a, _, h => by
    simp only [rewriteSingletonAgg, Option.map_eq_map] at h
    cases ha : rewriteSingletonAgg a with
    | none => simp [ha] at h
    | some a' => rw [ha] at h; cases h; simp [evalExpr, evalExpr_rewriteSingletonAgg db S lv ha]
  | .size a, _, h => by
    simp only [rewriteSingletonAgg, Option.map_eq_map] at h
    cases ha : rewriteSingletonAgg a with
    | none => simp [ha] at h
    | some a' => rw [ha] at h; cases h; simp [evalExpr, evalExpr_rewriteSingletonAgg db S lv ha]
  | .abs a, _, h => by
    simp only [rewriteSingletonAgg, Option.map_eq_map] at h
    cases ha : rewriteSingletonAgg a with
    | none => simp [ha] at h
    | some a' => rw [ha] at h; cases h; simp [evalExpr, evalExpr_rewriteSingletonAgg db S lv ha]
  | .caseWhen arms d, _, h => by
    simp only [rewriteSingletonAgg, Option.bind_eq_bind] at h
    cases ha : rewriteSingletonAggArms arms with
    | none => simp [ha] at h
    | some arms' =>
      rw [ha] at h
      cases hd : rewriteSingletonAgg d with
      | none => simp [hd] at h
      | some d' =>
        rw [hd] at h; cases h
        simp [evalExpr, evalArms_rewriteSingletonAgg db S lv ha,
          evalExpr_rewriteSingletonAgg db S lv hd]
  | .fn name xs, _, h => by
    simp only [rewriteSingletonAgg, Option.map_eq_map] at h
    cases hxs : rewriteSingletonAggList xs with
    | none => simp [hxs] at h
    | some xs' =>
      rw [hxs] at h; cases h
      simp [evalExpr, evalValues_rewriteSingletonAgg db S lv hxs]
  | .array xs, _, h => by
    simp only [rewriteSingletonAgg, Option.map_eq_map] at h
    cases hxs : rewriteSingletonAggList xs with
    | none => simp [hxs] at h
    | some xs' =>
      rw [hxs] at h; cases h
      simp [evalExpr, evalValues_rewriteSingletonAgg db S lv hxs]

private theorem evalArms_rewriteSingletonAgg (db : Tables α) (S : Stack α) (lv : Level α) :
    ∀ {arms arms' : List (Expr × Expr)}, rewriteSingletonAggArms arms = some arms' →
      evalArms db (S ++ [lv]) [lv] arms' = evalArms db (S ++ [lv]) [lv] arms
  | [], _, h => by cases h; rfl
  | (c, v) :: rest, _, h => by
    simp only [rewriteSingletonAggArms, Option.bind_eq_bind] at h
    cases hc : rewriteSingletonAgg c with
    | none => simp [hc] at h
    | some c' =>
      rw [hc] at h
      cases hv : rewriteSingletonAgg v with
      | none => simp [hv] at h
      | some v' =>
        rw [hv] at h
        cases hr : rewriteSingletonAggArms rest with
        | none => simp [hr] at h
        | some rest' =>
          rw [hr] at h; cases h
          simp [evalArms, evalExpr_rewriteSingletonAgg db S lv hc,
            evalExpr_rewriteSingletonAgg db S lv hv,
            evalArms_rewriteSingletonAgg db S lv hr]

private theorem evalValues_rewriteSingletonAgg (db : Tables α) (S : Stack α) (lv : Level α) :
    ∀ {xs xs' : List Expr}, rewriteSingletonAggList xs = some xs' →
      evalValues db (S ++ [lv]) [lv] xs' = evalValues db (S ++ [lv]) [lv] xs
  | [], _, h => by cases h; rfl
  | e :: rest, _, h => by
    simp only [rewriteSingletonAggList, Option.bind_eq_bind] at h
    cases he : rewriteSingletonAgg e with
    | none => simp [he] at h
    | some e' =>
      rw [he] at h
      cases hr : rewriteSingletonAggList rest with
      | none => simp [hr] at h
      | some rest' =>
        rw [hr] at h; cases h
        simp [evalValues, evalExpr_rewriteSingletonAgg db S lv he,
          evalValues_rewriteSingletonAgg db S lv hr]
end

private theorem evalItems_rewriteSingletonAgg (db : Tables α) (S : Stack α) (lv : Level α) :
    ∀ {items items' : List (Expr × String)}, rewriteSingletonAggItems items = some items' →
      evalItems db (S ++ [lv]) [lv] items' = evalItems db (S ++ [lv]) [lv] items
  | [], _, h => by cases h; rfl
  | (e, n) :: rest, _, h => by
    simp only [rewriteSingletonAggItems, Option.bind_eq_bind] at h
    cases he : rewriteSingletonAgg e with
    | none => simp [he] at h
    | some e' =>
      rw [he] at h
      cases hr : rewriteSingletonAggItems rest with
      | none => simp [hr] at h
      | some rest' =>
        rw [hr] at h; cases h
        simp [evalItems, evalExpr_rewriteSingletonAgg db S lv he,
          evalItems_rewriteSingletonAgg db S lv hr]

private theorem groupBy_of_nodup {β γ : Type} [DecidableEq β] (key : γ → β) :
    ∀ xs : List γ, (xs.map key).Nodup → groupBy key xs = xs.map fun x => [x]
  | [], _ => by simp [groupBy]
  | x :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hx, hrest⟩ := hnd
    have hnone : ∀ y ∈ rest, decide (key y = key x) = false := by
      intro y hy
      cases h : decide (key y = key x) with
      | false => rfl
      | true =>
        exfalso
        have heq : key y = key x := of_decide_eq_true h
        exact hx (List.mem_map.mpr ⟨y, hy, heq⟩)
    have hsame : rest.filter (fun y => decide (key y = key x)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy; simp [hnone y hy]
    have hdiff : rest.filter (fun y => !decide (key y = key x)) = rest := by
      apply List.filter_eq_self.mpr
      intro y hy; simp [hnone y hy]
    simp only [groupBy, hsame, hdiff, List.map_cons]
    exact congrArg ([x] :: ·) (groupBy_of_nodup key rest hrest)

private theorem evalKeys_eq_implies_lookupCol {db : Tables α} {S₁ S₂ : Stack α}
    {l p : Nat} {c : String} :
    ∀ {ks : List Expr}, keysContainCol l p c ks = true →
      evalKeys db S₁ ks = evalKeys db S₂ ks →
      lookupCol S₁ l p c = lookupCol S₂ l p c
  | [], h, _ => by simp [keysContainCol] at h
  | k :: rest, h, heq => by
    simp only [evalKeys, List.cons.injEq] at heq
    simp only [keysContainCol, List.any_cons, Bool.or_eq_true] at h
    rcases h with hk | hrest
    · cases k with
      | col l' p' c' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
        simpa [evalExpr] using heq.1
      | _ => simp at hk
    · exact evalKeys_eq_implies_lookupCol hrest heq.2

private theorem lookupCol_last_zero (S : Stack α) (row : Row α) (c : String) :
    lookupCol (S ++ [[row]]) S.length 0 c = row c := by
  simp [lookupCol]

private theorem map_nodup_of_key_inj {β γ : Type} (f : Row α → β) (g : Row α → γ)
    (h : ∀ r₁ r₂, f r₁ = f r₂ → g r₁ = g r₂) :
    ∀ {rows : List (Row α)}, (rows.map g).Nodup → (rows.map f).Nodup
  | [], _ => .nil
  | r :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨?_, map_nodup_of_key_inj f g h hnd.2⟩
    intro hmem
    obtain ⟨r', hr', heq⟩ := List.mem_map.mp hmem
    exact hnd.1 (List.mem_map.mpr ⟨r', hr', h r' r heq⟩)

private theorem filter_nodup_map {β γ : Type} (f : β → γ) (p : β → Bool) :
    ∀ {xs : List β}, (xs.map f).Nodup → ((xs.filter p).map f).Nodup
  | [], _ => .nil
  | x :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, filter_nodup_map f p hnd.2⟩
      intro hmem
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
      exact hnd.1 (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, heq⟩)
    · exact filter_nodup_map f p hnd.2

theorem groupByElimSelect_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) (q : Select) :
    evalSelect db S (groupByElimSelect m S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | none => rfl
    | some ks =>
      simp only [groupByElimSelect]
      split
      · rename_i hcond
        cases hrew : rewriteSingletonAggItems items with
        | none => rfl
        | some items' =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          obtain ⟨hksne, huniq⟩ := hcond
          cases froms with
          | nil => simp [isGroupByPkUnique] at huniq
          | cons f rest =>
            cases rest with
            | cons _ _ => simp [isGroupByPkUnique] at huniq
            | nil =>
              cases f with
              | leftJoin _ _ => simp [isGroupByPkUnique] at huniq
              | item it =>
                cases it with
                | table tbl =>
                  simp only [isGroupByPkUnique, List.any_eq_true, Bool.and_eq_true,
                    beq_iff_eq, Bool.not_eq_true'] at huniq
                  obtain ⟨nm, hnm, ⟨htbl, hkne⟩, hallk⟩ := huniq
                  subst htbl
                  have hrows_nd : ((db nm.table).map (fun r => nm.key.map r)).Nodup :=
                    List.pairwise_map.mpr (hv.1 nm hnm).2
                  have hfroms : evalFroms db S [.item (.table nm.table)] [[]] =
                      (db nm.table).map (fun r => [r]) := by
                    simp [evalFroms, evalItem]
                  have hkeys_inj : ∀ r₁ r₂ : Row α,
                      evalKeys db (S ++ [[r₁]]) ks = evalKeys db (S ++ [[r₂]]) ks →
                      nm.key.map r₁ = nm.key.map r₂ := by
                    intro r₁ r₂ heq
                    apply List.map_congr_left
                    intro c hc
                    have hkc : keysContainCol S.length 0 c ks = true :=
                      List.all_eq_true.mp hallk c hc
                    have hl := evalKeys_eq_implies_lookupCol hkc heq
                    simpa [lookupCol_last_zero] using hl
                  have hmap_nd : ((db nm.table).map (fun r => evalKeys db (S ++ [[r]]) ks)).Nodup :=
                    map_nodup_of_key_inj _ _ hkeys_inj hrows_nd
                  have hkept_nd : (((evalFroms db S [.item (.table nm.table)] [[]]).filter
                      (fun lv => holdsAll db (S ++ [lv]) filter)).map
                      (fun lv => evalKeys db (S ++ [lv]) ks)).Nodup := by
                    rw [hfroms, List.filter_map, List.map_map]
                    exact filter_nodup_map (fun r => evalKeys db (S ++ [[r]]) ks) _ hmap_nd
                  cases ks with
                  | nil => simp at hksne
                  | cons k krest =>
                    unfold evalSelect
                    apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
                    dsimp only
                    rw [groupBy_of_nodup _ _ hkept_nd, List.map_map, List.map_map, List.map_map]
                    apply List.map_congr_left
                    intro lv _
                    exact evalItems_rewriteSingletonAgg db S lv hrew
                | _ => simp [isGroupByPkUnique] at huniq
      · rfl

theorem groupByElim_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db) (q : Query) :
    evalQuery db (groupByElim m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => groupByElimSelect_sound hv S q) [] q

end GroupByElimSoundness

end CypherLean.Sql

