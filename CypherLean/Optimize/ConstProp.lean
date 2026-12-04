import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Optimize.Rewrite

/-!
# Verified Equivalence-Class Constant Propagation & Contradiction Elimination

Given a `WHERE` filter list `fs`:
1. Normalizes `fs` by flattening `AND` and dropping `WHERE TRUE` (`simplifyFilters`).
2. Extracts column-to-column equalities (`col₁ = col₂`) and column-to-literal equalities
   (`col = lit` or `lit = col`), and propagates constants across equality equivalence classes
   so every joined table directly receives constant predicates (enabling indexes, `MagicSets`,
   `RecPushdown`, and `Cost`).
3. Eliminates redundant `col IS NOT NULL` conjuncts whenever `col` already participates in
   a `WHERE` equality `col = e` or `e = col`.
4. Short-circuits contradictory filters (`FALSE`, `NULL`, `e = NULL`, or a column equated to
   two conflicting literals such as `a.id = 1 AND a.id = 2` or conflicting single-column
   subtype discriminators) to `[WHERE FALSE]`.

Main theorems:
- `holdsAll_constPropFilter`: exact `holdsAll` preservation for every `db` and `S`.
- `rewritesTo_constPropSelect`: certified `RewritesTo` derivation via `filterEquiv`.
- `constProp_sound`: exact `evalQuery db` preservation for the bottom-up `constProp` pass.
- `constProp_outputNames`: declared output column names are unchanged.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-- A positional column reference `(lvl, pos, col)`. -/
abbrev ColRef := Nat × Nat × String

def ColRef.toExpr (r : ColRef) : Expr := .col r.1 r.2.1 r.2.2

/-- Extract all column-to-column equalities `col₁ = col₂` from a filter list. -/
def extractColEqs : List Expr → List (ColRef × ColRef)
  | [] => []
  | .cmp .eq (.col l₁ p₁ c₁) (.col l₂ p₂ c₂) :: rest =>
    ((l₁, p₁, c₁), (l₂, p₂, c₂)) :: extractColEqs rest
  | _ :: rest => extractColEqs rest

/-- Extract all column-to-literal equalities `col = lit` or `lit = col` from a filter list. -/
def extractColConsts : List Expr → List (ColRef × Lit)
  | [] => []
  | .cmp .eq (.col l p c) (.lit v) :: rest => ((l, p, c), v) :: extractColConsts rest
  | .cmp .eq (.lit v) (.col l p c) :: rest => ((l, p, c), v) :: extractColConsts rest
  | _ :: rest => extractColConsts rest

/-- One pass of constant propagation across `eqs`. -/
def propagateStep (eqs : List (ColRef × ColRef)) (consts : List (ColRef × Lit)) :
    List (ColRef × Lit) :=
  eqs.foldl (fun acc (r₁, r₂) =>
    let from1 := acc.filterMap fun (r, v) =>
      if r == r₁ && !acc.contains (r₂, v) then some (r₂, v) else none
    let acc1 := acc ++ from1
    let from2 := acc1.filterMap fun (r, v) =>
      if r == r₂ && !acc1.contains (r₁, v) then some (r₁, v) else none
    acc1 ++ from2) consts

/-- Bounded fixpoint of constant propagation across equality chains. -/
def propagateLoop (eqs : List (ColRef × ColRef)) : Nat → List (ColRef × Lit) → List (ColRef × Lit)
  | 0, consts => consts
  | n + 1, consts =>
    let next := propagateStep eqs consts
    if next.length == consts.length then consts
    else propagateLoop eqs n next

/-- Two literals that cannot evaluate to the same non-NULL scalar. -/
def litsConflict : Lit → Lit → Bool
  | .int i₁, .int i₂ => i₁ != i₂
  | .string s₁, .string s₂ => s₁ != s₂
  | .bool b₁, .bool b₂ => b₁ != b₂
  | _, _ => false

/-- Whether a single conjunct is unconditionally false/null. -/
def exprIsAlwaysFalse : Expr → Bool
  | .lit (.bool false) => true
  | .lit .null => true
  | .cmp .eq _ (.lit .null) => true
  | .cmp .eq (.lit .null) _ => true
  | _ => false

/-- Whether the filter list or its propagated constant bindings contain a contradiction. -/
def hasContradiction (fs : List Expr) (consts : List (ColRef × Lit)) : Bool :=
  fs.any exprIsAlwaysFalse ||
  consts.any fun (r₁, v₁) =>
    consts.any fun (r₂, v₂) => r₁ == r₂ && litsConflict v₁ v₂

/-- Whether `r` is guaranteed non-NULL because it appears in an equality conjunct of `fs`. -/
def knownNotNull (fs : List Expr) (r : ColRef) : Bool :=
  fs.any fun
    | .cmp .eq (.col l p c) _ => (l, p, c) == r
    | .cmp .eq _ (.col l p c) => (l, p, c) == r
    | _ => false

/-- Drop `col IS NOT NULL` conjuncts already implied by an equality in `fs`. -/
def dropRedundantNotNull (fs : List Expr) : List Expr :=
  fs.filter fun
    | .isNotNull (.col l p c) => !knownNotNull fs (l, p, c)
    | _ => true

/-- Deduplicate `(ColRef × Lit)` pairs keeping first occurrence. -/
def dedupConsts : List (ColRef × Lit) → List (ColRef × Lit)
  | [] => []
  | p :: rest => if rest.contains p then dedupConsts rest else p :: dedupConsts rest

/-- Equivalence-class constant propagation, redundant `IS NOT NULL` removal, and
contradiction elimination on a `WHERE` filter list. -/
def constPropFilter (fs : List Expr) : List Expr :=
  let flat := simplifyFilters fs
  let eqs := extractColEqs flat
  let init := extractColConsts flat
  let allConsts := propagateLoop eqs eqs.length init
  if hasContradiction flat allConsts then
    [.lit (.bool false)]
  else
    let cleaned := dropRedundantNotNull flat
    let added := (dedupConsts allConsts).filterMap fun (r, v) =>
      if v != .null && !init.contains (r, v) then some (.cmp .eq r.toExpr (.lit v)) else none
    cleaned ++ added

/-- Apply `constPropFilter` to a `Select` node. -/
def constPropSelect : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (constPropFilter filter) grp ord off lim
  | q => q

/-- Bottom-up equivalence-class constant propagation and contradiction elimination. -/
def constProp (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (fun _ s => constPropSelect s) 0

theorem constPropSelect_outputNames : ∀ q : Select, (constPropSelect q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem constProp_outputNames (q : Query) : (constProp q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ s => constPropSelect_outputNames s) 0 q

/-! ## Soundness proofs -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem holdsAll_mem {db : Tables α} {S : Stack α} {fs : List Expr}
    (h : holdsAll db S fs = true) {e : Expr} (he : e ∈ fs) :
    isTrue (evalExpr db S [] e) = true := by
  induction fs with
  | nil => cases he
  | cons x xs ih =>
    simp only [holdsAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | hmem
    · exact h.1
    · exact ih h.2 hmem

/-- Every `(r₁, r₂) ∈ extractColEqs fs` holds whenever `holdsAll db S fs = true`. -/
private theorem extractColEqs_sound {db : Tables α} {S : Stack α} :
    ∀ {fs : List Expr} {r₁ r₂ : ColRef},
      (r₁, r₂) ∈ extractColEqs fs →
      holdsAll db S fs = true →
      isTrue (evalExpr db S [] (.cmp .eq r₁.toExpr r₂.toExpr)) = true
  | [], _, _, h, _ => by cases h
  | e :: rest, r₁, r₂, h, hf => by
    simp only [holdsAll, Bool.and_eq_true] at hf
    cases e with
    | cmp op a b =>
      cases op with
      | eq =>
        cases a with
        | col l₁ p₁ c₁ =>
          cases b with
          | col l₂ p₂ c₂ =>
            simp only [extractColEqs, List.mem_cons] at h
            rcases h with heq | hmem
            · cases heq; exact hf.1
            · exact extractColEqs_sound hmem hf.2
          | _ => simp only [extractColEqs] at h; exact extractColEqs_sound h hf.2
        | _ => simp only [extractColEqs] at h; exact extractColEqs_sound h hf.2
      | _ => simp only [extractColEqs] at h; exact extractColEqs_sound h hf.2
    | _ => simp only [extractColEqs] at h; exact extractColEqs_sound h hf.2

/-- Every `(r, v) ∈ extractColConsts fs` holds whenever `holdsAll db S fs = true`. -/
private theorem extractColConsts_sound {db : Tables α} {S : Stack α} :
    ∀ {fs : List Expr} {r : ColRef} {v : Lit},
      (r, v) ∈ extractColConsts fs →
      holdsAll db S fs = true →
      isTrue (evalExpr db S [] (.cmp .eq r.toExpr (.lit v))) = true
  | [], _, _, h, _ => by cases h
  | e :: rest, r, v, h, hf => by
    simp only [holdsAll, Bool.and_eq_true] at hf
    cases e with
    | cmp op a b =>
      cases op with
      | eq =>
        cases a with
        | col l p c =>
          cases b with
          | lit w =>
            simp only [extractColConsts, List.mem_cons] at h
            rcases h with heq | hmem
            · cases heq; exact hf.1
            · exact extractColConsts_sound hmem hf.2
          | _ => simp only [extractColConsts] at h; exact extractColConsts_sound h hf.2
        | lit w =>
          cases b with
          | col l p c =>
            simp only [extractColConsts, List.mem_cons] at h
            rcases h with heq | hmem
            · cases heq
              simp only [ColRef.toExpr, evalExpr] at hf ⊢
              rw [cmpCell_eq_comm]
              exact hf.1
            · exact extractColConsts_sound hmem hf.2
          | _ => simp only [extractColConsts] at h; exact extractColConsts_sound h hf.2
        | _ => simp only [extractColConsts] at h; exact extractColConsts_sound h hf.2
      | _ => simp only [extractColConsts] at h; exact extractColConsts_sound h hf.2
    | _ => simp only [extractColConsts] at h; exact extractColConsts_sound h hf.2

/-- Transitivity of `cmp .eq` on non-NULL evaluations. -/
private theorem eq_trans_const {db : Tables α} {S : Stack α} {a b c : Expr}
    (hab : isTrue (evalExpr db S [] (.cmp .eq a b)) = true)
    (hac : isTrue (evalExpr db S [] (.cmp .eq a c)) = true) :
    isTrue (evalExpr db S [] (.cmp .eq b c)) = true := by
  simp only [evalExpr] at hab hac ⊢
  obtain ⟨x, ha₁, hb⟩ := (isTrue_cmpCell_eq_iff _ _).mp hab
  obtain ⟨y, ha₂, hc⟩ := (isTrue_cmpCell_eq_iff _ _).mp hac
  rw [ha₁] at ha₂
  cases ha₂
  exact (isTrue_cmpCell_eq_iff _ _).mpr ⟨x, hb, hc⟩

private theorem eq_symm {db : Tables α} {S : Stack α} {a b : Expr}
    (h : isTrue (evalExpr db S [] (.cmp .eq a b)) = true) :
    isTrue (evalExpr db S [] (.cmp .eq b a)) = true := by
  simp only [evalExpr] at h ⊢
  rw [cmpCell_eq_comm]
  exact h

/-- Soundness invariant for a list of derived `(ColRef, Lit)` bindings. -/
def ValidConsts (db : Tables α) (S : Stack α) (fs : List Expr) (consts : List (ColRef × Lit)) : Prop :=
  ∀ r v, (r, v) ∈ consts → holdsAll db S fs = true →
    isTrue (evalExpr db S [] (.cmp .eq r.toExpr (.lit v))) = true

private theorem propagateStep_valid {db : Tables α} {S : Stack α} {fs : List Expr}
    {eqs : List (ColRef × ColRef)}
    (heqs : ∀ p ∈ eqs, holdsAll db S fs = true →
      isTrue (evalExpr db S [] (.cmp .eq p.1.toExpr p.2.toExpr)) = true)
    {consts : List (ColRef × Lit)} (hc : ValidConsts db S fs consts) :
    ValidConsts db S fs (propagateStep eqs consts) := by
  unfold propagateStep
  induction eqs generalizing consts with
  | nil => exact hc
  | cons eq rest ih =>
    simp only [List.foldl_cons]
    apply ih (fun p hp => heqs p (List.mem_cons_of_mem _ hp))
    intro r v hmem hf
    have heq_holds := heqs eq (List.mem_cons_self ..) hf
    rcases List.mem_append.mp hmem with h1 | h2
    · rcases List.mem_append.mp h1 with hinit | hfrom1
      · exact hc r v hinit hf
      · obtain ⟨⟨r', v'⟩, hr', hopt⟩ := List.mem_filterMap.mp hfrom1
        split at hopt
        · rename_i hcond
          cases hopt
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨rfl, _⟩ := hcond
          exact eq_trans_const heq_holds (hc eq.1 v' hr' hf)
        · cases hopt
    · obtain ⟨⟨r', v'⟩, hr', hopt⟩ := List.mem_filterMap.mp h2
      split at hopt
      · rename_i hcond
        cases hopt
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨rfl, _⟩ := hcond
        have hvalid1 : isTrue (evalExpr db S [] (.cmp .eq eq.2.toExpr (.lit v'))) = true := by
          rcases List.mem_append.mp hr' with hinit | hfrom1
          · exact hc eq.2 v' hinit hf
          · obtain ⟨⟨r'', v''⟩, hr'', hopt''⟩ := List.mem_filterMap.mp hfrom1
            split at hopt''
            · rename_i hcond''
              cases hopt''
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond''
              obtain ⟨rfl, _⟩ := hcond''
              exact eq_trans_const heq_holds (hc eq.1 v'' hr'' hf)
            · cases hopt''
        exact eq_trans_const (eq_symm heq_holds) hvalid1
      · cases hopt

private theorem propagateLoop_valid {db : Tables α} {S : Stack α} {fs : List Expr}
    {eqs : List (ColRef × ColRef)}
    (heqs : ∀ p ∈ eqs, holdsAll db S fs = true →
      isTrue (evalExpr db S [] (.cmp .eq p.1.toExpr p.2.toExpr)) = true) :
    ∀ (n : Nat) (consts : List (ColRef × Lit)),
      ValidConsts db S fs consts →
      ValidConsts db S fs (propagateLoop eqs n consts)
  | 0, _, hc => hc
  | n + 1, consts, hc => by
    unfold propagateLoop
    dsimp only
    split
    · exact hc
    · exact propagateLoop_valid heqs n _ (propagateStep_valid heqs hc)

private theorem litsConflict_sound {v₁ v₂ : Lit} {x : α}
    (h : litsConflict v₁ v₂ = true)
    (h₁ : Scalar.ofLit v₁ = some x) (h₂ : Scalar.ofLit v₂ = some x) : False := by
  cases v₁ <;> cases v₂ <;> simp [litsConflict] at h
  · rw [Scalar.ofLit_bool] at h₁ h₂
    cases h₁
    have htb : Scalar.truth (Scalar.ofBool _ : α) = Scalar.truth (Scalar.ofBool _ : α) :=
      congrArg Scalar.truth (Option.some.inj h₂)
    rw [Scalar.truth_ofBool, Scalar.truth_ofBool] at htb
    exact h (Option.some.inj htb).symm
  · exact h (Scalar.ofLit_int_inj _ _ _ h₁ h₂)
  · exact h (Scalar.ofLit_string_inj _ _ _ h₁ h₂)

private theorem exprIsAlwaysFalse_sound {db : Tables α} {S : Stack α} {e : Expr}
    (h : exprIsAlwaysFalse e = true) :
    isTrue (evalExpr db S [] e) = false := by
  cases e with
  | lit v =>
    cases v with
    | bool b =>
      cases b with
      | true => simp [exprIsAlwaysFalse] at h
      | false => simp [evalExpr, Scalar.ofLit_bool, isTrue_ofBool]
    | null => simp [evalExpr, Scalar.ofLit_null, isTrue, truthOf]
    | _ => simp [exprIsAlwaysFalse] at h
  | cmp op a b =>
    cases op with
    | eq =>
      cases b with
      | lit v =>
        cases v with
        | null => simp [evalExpr, Scalar.ofLit_null, cmpCell, isTrue, truthOf]
        | _ =>
          cases a with
          | lit w =>
            cases w with
            | null => simp [evalExpr, Scalar.ofLit_null, cmpCell, isTrue, truthOf]
            | _ => simp [exprIsAlwaysFalse] at h
          | _ => simp [exprIsAlwaysFalse] at h
      | _ =>
        cases a with
        | lit w =>
          cases w with
          | null => simp [evalExpr, Scalar.ofLit_null, cmpCell, isTrue, truthOf]
          | _ => simp [exprIsAlwaysFalse] at h
        | _ => simp [exprIsAlwaysFalse] at h
    | _ => simp [exprIsAlwaysFalse] at h
  | _ => simp [exprIsAlwaysFalse] at h

private theorem hasContradiction_sound {db : Tables α} {S : Stack α} {fs : List Expr}
    {consts : List (ColRef × Lit)}
    (hc : ValidConsts db S fs consts)
    (hcontra : hasContradiction fs consts = true) :
    holdsAll db S fs = false := by
  cases hf : holdsAll db S fs with
  | false => rfl
  | true =>
    exfalso
    simp only [hasContradiction, Bool.or_eq_true, List.any_eq_true] at hcontra
    rcases hcontra with ⟨e, he, hfalse⟩ | ⟨⟨r₁, v₁⟩, h1, ⟨r₂, v₂⟩, h2, hcond⟩
    · have ht := holdsAll_mem hf he
      rw [exprIsAlwaysFalse_sound hfalse] at ht
      cases ht
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, hconf⟩ := hcond
      have hv1 := hc r₁ v₁ h1 hf
      have hv2 := hc r₁ v₂ h2 hf
      simp only [evalExpr] at hv1 hv2
      obtain ⟨x, hr1, hl1⟩ := (isTrue_cmpCell_eq_iff _ _).mp hv1
      obtain ⟨y, hr2, hl2⟩ := (isTrue_cmpCell_eq_iff _ _).mp hv2
      rw [hr1] at hr2
      cases hr2
      exact litsConflict_sound hconf hl1 hl2

private theorem knownNotNull_sound {db : Tables α} {S : Stack α} {fs : List Expr}
    {r : ColRef} (hk : knownNotNull fs r = true) (hf : holdsAll db S fs = true) :
    isTrue (evalExpr db S [] (.isNotNull r.toExpr)) = true := by
  simp only [knownNotNull, List.any_eq_true] at hk
  obtain ⟨e, he, hp⟩ := hk
  have ht := holdsAll_mem hf he
  cases e with
  | cmp op a b =>
    cases op with
    | eq =>
      simp only [evalExpr] at ht
      obtain ⟨x, ha, hb⟩ := (isTrue_cmpCell_eq_iff _ _).mp ht
      cases a with
      | col l p c =>
        simp only [beq_iff_eq] at hp
        subst hp
        simp only [ColRef.toExpr, evalExpr] at ha ⊢
        rw [ha]
        simp [isTrue_ofBool]
      | _ =>
        cases b with
        | col l p c =>
          simp only [beq_iff_eq] at hp
          subst hp
          simp only [ColRef.toExpr, evalExpr] at hb ⊢
          rw [hb]
          simp [isTrue_ofBool]
        | _ => simp at hp
    | _ => simp at hp
  | _ => simp at hp

private theorem holdsAll_filter_of_redundant {db : Tables α} {S : Stack α}
    (p : Expr → Bool) (fs : List Expr)
    (hdrop : ∀ e ∈ fs, p e = false → holdsAll db S (fs.filter p) = true → isTrue (evalExpr db S [] e) = true) :
    holdsAll db S (fs.filter p) = holdsAll db S fs := by
  cases h : holdsAll db S (fs.filter p) with
  | true =>
    symm
    suffices ∀ xs : List Expr, (∀ e ∈ xs, e ∈ fs) → holdsAll db S xs = true by
      exact this fs (fun _ h => h)
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [holdsAll, Bool.and_eq_true]
      refine ⟨?_, ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))⟩
      have hx := hxs x (List.mem_cons_self ..)
      cases hp : p x with
      | true => exact holdsAll_mem h (List.mem_filter.mpr ⟨hx, hp⟩)
      | false => exact hdrop x hx hp h
  | false =>
    symm
    cases hf : holdsAll db S fs with
    | false => rfl
    | true =>
      exfalso
      have hall : ∀ xs : List Expr, (∀ e ∈ xs, e ∈ fs) → holdsAll db S xs = true := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons x rest ih =>
          simp only [holdsAll, Bool.and_eq_true]
          exact ⟨holdsAll_mem hf (hxs x (List.mem_cons_self ..)),
                 ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))⟩
      have htrue := hall (fs.filter p) (fun e he => (List.mem_filter.mp he).1)
      rw [h] at htrue
      cases htrue

private theorem knownNotNull_subset_dropRedundant {fs : List Expr} {r : ColRef}
    (hk : knownNotNull fs r = true) :
    knownNotNull (dropRedundantNotNull fs) r = true := by
  simp only [knownNotNull, List.any_eq_true] at hk ⊢
  obtain ⟨e, he, hp⟩ := hk
  refine ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, hp⟩
  cases e with
  | isNotNull a => simp at hp
  | _ => rfl

private theorem holdsAll_dropRedundantNotNull (db : Tables α) (S : Stack α) (fs : List Expr) :
    holdsAll db S (dropRedundantNotNull fs) = holdsAll db S fs := by
  apply holdsAll_filter_of_redundant
  intro e _ hfalse hfilt
  cases e with
  | isNotNull a =>
    cases a with
    | col l p c =>
      simp only [Bool.not_eq_false'] at hfalse
      exact knownNotNull_sound (knownNotNull_subset_dropRedundant hfalse) hfilt
    | _ => simp at hfalse
  | _ => simp at hfalse

private theorem mem_dedupConsts {p : ColRef × Lit} :
    ∀ {xs : List (ColRef × Lit)}, p ∈ dedupConsts xs → p ∈ xs
  | [], h => by cases h
  | x :: rest, h => by
    simp only [dedupConsts] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedupConsts h)
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_dedupConsts hmem)

/-- **`holdsAll_constPropFilter`**: equivalence-class constant propagation, redundant
`IS NOT NULL` elimination, and contradiction short-circuiting preserve `holdsAll` identically. -/
theorem holdsAll_constPropFilter (db : Tables α) (S : Stack α) (fs : List Expr) :
    holdsAll db S (constPropFilter fs) = holdsAll db S fs := by
  unfold constPropFilter
  dsimp only
  have hflat : holdsAll db S (simplifyFilters fs) = holdsAll db S fs :=
    holdsAll_simplifyFilters db S fs
  rw [← hflat]
  have hvalid : ValidConsts db S (simplifyFilters fs)
      (propagateLoop (extractColEqs (simplifyFilters fs))
        (extractColEqs (simplifyFilters fs)).length
        (extractColConsts (simplifyFilters fs))) :=
    propagateLoop_valid (fun p hp hf => extractColEqs_sound hp hf) _ _
      (fun r v hmem hf => extractColConsts_sound hmem hf)
  split
  · rename_i hcontra
    rw [hasContradiction_sound hvalid hcontra]
    simp [holdsAll, evalExpr, Scalar.ofLit_bool, isTrue_ofBool]
  · rw [holdsAll_append, holdsAll_dropRedundantNotNull]
    cases hf : holdsAll db S (simplifyFilters fs) with
    | false => rfl
    | true =>
      simp only [Bool.true_and]
      suffices ∀ xs : List Expr, (∀ e ∈ xs, isTrue (evalExpr db S [] e) = true) →
          holdsAll db S xs = true by
        apply this
        intro e he
        obtain ⟨⟨r, v⟩, hmem, hopt⟩ := List.mem_filterMap.mp he
        split at hopt
        · cases hopt
          exact hvalid r v (mem_dedupConsts hmem) hf
        · cases hopt
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons x rest ih =>
        simp only [holdsAll, Bool.and_eq_true]
        exact ⟨hxs x (List.mem_cons_self ..), ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))⟩

/-- Certified `RewritesTo` derivation for `constPropSelect` via `filterEquiv`. -/
theorem rewritesTo_constPropSelect : ∀ q : Select, RewritesTo q (constPropSelect q)
  | .mk d items froms filter grp ord off lim =>
    .filterEquiv d items froms filter (constPropFilter filter) grp ord off lim
      (fun db S => (holdsAll_constPropFilter db S filter).symm)
  | .unionAll _ _ _ => .refl _

theorem constPropSelect_sound (db : Tables α) (S : Stack α) :
    ∀ (q : Select), evalSelect db S (constPropSelect q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    simp only [constPropSelect]
    apply evalSelect_mk_congr db S S d items items froms froms
      (constPropFilter filter) filter grp grp ord off lim
    · apply List.filter_congr
      intro lv _
      exact holdsAll_constPropFilter db (S ++ [lv]) filter
    · intro _; rfl
    · intro _; rfl
  | .unionAll _ _ _ => rfl

/-- **`constProp_sound`**: bottom-up constant propagation and contradiction elimination
preserves `evalQuery db` row-for-row. -/
theorem constProp_sound (db : Tables α) (q : Query) :
    evalQuery db (constProp q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => constPropSelect_sound db S q) [] q

end Soundness

end CypherLean.Sql
