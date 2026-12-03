import CypherLean.Sql.Traverse

/-!
# Formally Verified LATERAL Join Decorrelation

Proves two exact, bag-preserving, order-preserving decorrelation
transformations on `Sql.Select`:

1. **Uncorrelated `LATERAL` → Plain Derived Table (`evalItem_lateral_to_derived`,
   `decorrelateSql_sound`)**:
   Whenever a `LATERAL` subquery `q` at nesting depth `k` never references level `k`
   (`q.noLevel k = true`), shifting all references above `k` down by 1 (`q.shiftDown k`)
   yields a plain `.derived` table with identical evaluation at every stack depth.

2. **Correlated Filter-Pull-Up Decorrelation (`evalFroms_lateral_filter_pullup`)**:
   Pulls a correlated predicate out of a plain `CROSS JOIN LATERAL` into the
   enclosing `WHERE`.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Level-independence (`noLevel`) and level shifting (`shiftDown`) -/

abbrev noLevelPred (k : Nat) : Nat → Nat → String → Bool := fun l _ _ => l != k
abbrev shiftDownFn (k : Nat) : Nat → Nat → String → Expr :=
  fun l p c => .col (if k < l then l - 1 else l) p c

abbrev Expr.noLevel (k : Nat) (e : Expr) : Bool := e.allCols none (noLevelPred k) 0
abbrev exprsNoLevel (k : Nat) (xs : List Expr) : Bool := exprsAllCols none (noLevelPred k) 0 xs
abbrev itemsNoLevel (k : Nat) (its : List (Expr × String)) : Bool := itemsAllCols none (noLevelPred k) 0 its
abbrev Item.noLevel (k : Nat) (i : Item) : Bool := i.allCols none (noLevelPred k) 0
abbrev fromsNoLevel (k : Nat) (fs : List From) : Bool := fromsAllCols none (noLevelPred k) 0 fs
abbrev optExprsNoLevel (k : Nat) (opt : Option (List Expr)) : Bool := optExprsAllCols none (noLevelPred k) 0 opt
abbrev Select.noLevel (k : Nat) (q : Select) : Bool := q.allCols none (noLevelPred k) 0

abbrev Expr.shiftDown (k : Nat) (e : Expr) : Expr := e.mapCols none (shiftDownFn k) 0
abbrev Item.shiftDown (k : Nat) (i : Item) : Item := i.mapCols none (shiftDownFn k) 0
abbrev Select.shiftDown (k : Nat) (q : Select) : Select := q.mapCols none (shiftDownFn k) 0

/-! ## Soundness of `shiftDown` under `noLevel` -/

section ShiftSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem lookupCol_shiftDown (S₁ S₂ : Stack α) (lv : Level α) (l pos : Nat) (c : String)
    (hne : (l != S₁.length) = true) :
    lookupCol (S₁ ++ lv :: S₂) l pos c =
      lookupCol (S₁ ++ S₂) (if S₁.length < l then l - 1 else l) pos c := by
  have hne' : l ≠ S₁.length := by simpa using hne
  unfold lookupCol
  by_cases hlt : l < S₁.length
  · have hng : ¬ S₁.length < l := by omega
    rw [if_neg hng, List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · have hgt : S₁.length < l := by omega
    rw [if_pos hgt]
    have h1 : (S₁ ++ lv :: S₂)[l]? = (lv :: S₂)[l - S₁.length]? :=
      List.getElem?_append_right (by omega)
    have h2 : (S₁ ++ S₂)[l - 1]? = S₂[l - 1 - S₁.length]? :=
      List.getElem?_append_right (by omega)
    rw [h1, h2]
    cases hm : l - S₁.length with
    | zero => omega
    | succ m =>
      have hm' : l - 1 - S₁.length = m := by omega
      rw [hm']
      rfl

private def ShiftRel (k : Nat) : Nat → Stack α → Stack α → Prop :=
  fun _ S1 S2 => ∃ S₁ S₂ lv, S₁.length = k ∧ S1 = S₁ ++ lv :: S₂ ∧ S2 = S₁ ++ S₂

private theorem shiftDown_spec (db : Tables α) (k : Nat) :
    MapColsSpec db none (noLevelPred k) (shiftDownFn k) (ShiftRel (α := α) k) where
  push _ _ _ x h _ := by
    obtain ⟨S₁, S₂, lv, hk, rfl, rfl⟩ := h
    exact ⟨S₁, S₂ ++ [x], lv, hk, by simp [List.append_assoc], by simp [List.append_assoc]⟩
  onStop _ _ _ _ hst := by simp at hst
  onCol _ _ _ _ _ l pos c h _ hno := by
    obtain ⟨S₁, S₂, lv, rfl, rfl, rfl⟩ := h
    simp only [shiftDownFn, evalExpr]
    exact (lookupCol_shiftDown S₁ S₂ lv l pos c hno).symm

/-- Removing level `S₁.length` from a stack preserves `evalSelect` after `shiftDown`. -/
theorem evalSelect_shiftDown (db : Tables α) (q : Select) (S₁ S₂ : Stack α) (lv : Level α)
    (hno : q.noLevel S₁.length = true) :
    evalSelect db (S₁ ++ lv :: S₂) q = evalSelect db (S₁ ++ S₂) (q.shiftDown S₁.length) :=
  (evalSelect_mapCols (shiftDown_spec db S₁.length) ⟨S₁, S₂, lv, rfl, rfl, rfl⟩ q hno).symm

/-- **Theorem 1 (Uncorrelated `LATERAL` Decorrelation):**
When a `LATERAL` subquery `q` does not reference its enclosing level `S.length`,
replacing `.lateral q` with `.derived (q.shiftDown S.length)` is **identically**
equivalent in bag semantics, multiplicities, NULL handling, and row order. -/
theorem evalItem_lateral_to_derived (db : Tables α) (S : Stack α) (lv : Level α) (q : Select)
    (hno : q.noLevel S.length = true) :
    evalItem db S lv (.lateral q) = evalItem db S lv (.derived (q.shiftDown S.length)) := by
  simp only [evalItem]
  have h := evalSelect_shiftDown db q S [] lv hno
  simpa using congrArg (List.map lookupCell) h

/-- **Theorem 2 (Correlated Filter-Pull-Up Decorrelation):**
For a correlated `CROSS JOIN LATERAL (SELECT items FROM R_froms WHERE R_local ++ R_corr)`
with `distinct = false`, `groupBy = none`, `orderBy = []`, `offset = 0`, `limit = none`,
where `items`, `R_froms`, and `R_local` do not reference the outer level `S.length`,
and `R_corr` is captured on the joined row by `lifted`:
replacing `.lateral` with an uncorrelated `.derived` table and filtering by `lifted`
preserves bag semantics, multiplicities, NULL handling, and exact row order. -/
theorem evalFroms_lateral_filter_pullup (db : Tables α) (S : Stack α)
    (L : List From) (items : List (Expr × String)) (R_froms : List From)
    (R_local R_corr outerFilter lifted : List Expr)
    (hitems : itemsNoLevel S.length items = true)
    (hfroms : fromsNoLevel S.length R_froms = true)
    (hlocal : exprsNoLevel S.length R_local = true)
    (hlift : ∀ (lv : Level α) (cur : Level α),
      holdsAll db ((S ++ [lv]) ++ [cur]) R_corr =
      holdsAll db (S ++ [lv ++ [lookupCell (evalItems db ((S ++ [lv]) ++ [cur]) [cur] items)]]) lifted) :
    let qLat := Select.mk false items R_froms (R_local ++ R_corr) none [] 0 none
    let qDer := (Select.mk false items R_froms R_local none [] 0 none).shiftDown S.length
    (evalFroms db S (L ++ [.item (.lateral qLat)]) [[]]).filter
      (fun lv => holdsAll db (S ++ [lv]) outerFilter) =
    (evalFroms db S (L ++ [.item (.derived qDer)]) [[]]).filter
      (fun lv => holdsAll db (S ++ [lv]) (lifted ++ outerFilter)) := by
  intro qLat qDer
  rw [evalFroms_append, evalFroms_append]
  simp only [evalFroms, List.filter_flatMap]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro lv _
  have hbase : evalSelect db (S ++ [lv]) (Select.mk false items R_froms R_local none [] 0 none) =
      evalSelect db S qDer := by
    have h := evalSelect_shiftDown db (Select.mk false items R_froms R_local none [] 0 none) S [] lv
      (by simp only [Select.noLevel, Select.allCols, optExprsAllCols,
            show itemsAllCols none (noLevelPred S.length) 0 items = true from hitems,
            show fromsAllCols none (noLevelPred S.length) 0 R_froms = true from hfroms,
            show exprsAllCols none (noLevelPred S.length) 0 R_local = true from hlocal]; rfl)
    simpa only [List.append_nil] using h
  simp only [evalItem]
  rw [← hbase]
  simp only [qLat, evalSelect, orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte,
    List.map_map, Function.comp_def, List.filter_map]
  rw [List.filter_filter, List.filter_filter]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro cur _
  rw [holdsAll_append, holdsAll_append, hlift lv cur]
  generalize holdsAll db ((S ++ [lv]) ++ [cur]) R_local = a
  generalize holdsAll db (S ++ [lv ++ [lookupCell (evalItems db ((S ++ [lv]) ++ [cur]) [cur] items)]]) lifted = b
  generalize holdsAll db (S ++ [lv ++ [lookupCell (evalItems db ((S ++ [lv]) ++ [cur]) [cur] items)]]) outerFilter = c
  cases a <;> cases b <;> cases c <;> rfl

end ShiftSound

/-! ## Bottom-Up Uncorrelated LATERAL Decorrelation Pass -/

private def decorrelateItem (lvl : Nat) : Item → Item
  | .lateral q => if q.noLevel lvl then .derived (q.shiftDown lvl) else .lateral q
  | i => i

def Select.decorrelate (lvl : Nat) (q : Select) : Select :=
  q.transformBottomUp decorrelateItem (fun _ s => s) lvl

/-- Top-level uncorrelated LATERAL decorrelation pass. -/
def decorrelateSql (q : Query) : Query := q.decorrelate 0

theorem Select.decorrelate_outputNames (lvl : Nat) (q : Select) :
    (q.decorrelate lvl).outputNames = q.outputNames :=
  q.transformBottomUp_outputNames decorrelateItem (fun _ s => s) (fun _ _ => rfl) lvl

theorem decorrelateSql_outputNames (q : Query) : (decorrelateSql q).outputNames = q.outputNames :=
  Select.decorrelate_outputNames 0 q

/-- **`decorrelateSql_sound`**: bottom-up uncorrelated `LATERAL` decorrelation
preserves exact SQL evaluation (rows, multiplicities, NULLs, and order) on every database. -/
theorem decorrelateSql_sound {α : Type} [Scalar α] [DecidableEq α] (db : Tables α) (q : Query) :
    evalQuery db (decorrelateSql q) = evalQuery db q := by
  unfold evalQuery decorrelateSql Select.decorrelate
  refine evalSelect_transformBottomUp (fun S cur it => ?_) (fun _ _ => rfl) [] q
  cases it with
  | lateral q' =>
    simp only [decorrelateItem]
    split
    · rename_i hno
      exact (evalItem_lateral_to_derived db S cur q' hno).symm
    · rfl
  | _ => rfl

end CypherLean.Sql
