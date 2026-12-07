import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Optimize.ExprSimplify

/-!
# Transitive Join-Predicate Derivation (`pred.join-derive`) and Monotonic Predicate Folding (`expr.monotonic`)

Two verified, semantics-preserving SQL IR optimization passes:

1. **`joinPredDerive` (`pred.join-derive`):**
   Unconditionally sound (zero `ValidDb`, zero `OrderLaws`) equivalence-class predicate derivation
   on every `Select` node:
   - Extracts all column-to-column equalities `col₁ = col₂` from `WHERE` (including under `.and`),
     treating equality symmetrically.
   - Computes equivalence classes via bounded fixed-point BFS (`jdEquivClassOf`).
   - For every single-column literal predicate `col op lit` or `lit op col` in `WHERE`, derives
     `col' op lit` / `lit op col'` for every other `col'` in the same equivalence class.
   - Derives transitive column-to-column equalities `col₁ = col₃` whenever `col₁` and `col₃` are
     distinct columns in the same equivalence class.
   - Deduplicates derived predicates against existing `WHERE` conjuncts via `exprSynEq`.

2. **`monotonicSimplify` (`expr.monotonic`):**
   Monotonic-function and additive-shift predicate folding parameterized by `MonotonicLaws α`:
   - `ABS(e) < 0` → `FALSE`
   - `ABS(e) >= 0` → `e IS NOT NULL`
   - `(e + c) op k` and `(c + e) op k` → `e op (k - c)` (iterated across nested additions)
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Pass 1: Transitive Equivalence-Class Predicate Derivation (`pred.join-derive`) -/

/-- Positional column reference `(lvl, pos, col)` for join-predicate derivation. -/
private abbrev JdColRef := Nat × Nat × String

private def jdColToExpr (r : JdColRef) : Expr :=
  .col r.1 r.2.1 r.2.2

/-- Flatten nested `.and` conjuncts in a predicate expression. -/
private def jdFlattenAnd : Expr → List Expr
  | .and a b => jdFlattenAnd a ++ jdFlattenAnd b
  | e => [e]

private def jdFlattenFilters (fs : List Expr) : List Expr :=
  fs.flatMap jdFlattenAnd

/-- Extract all column-to-column equalities `col₁ = col₂` from a flattened filter list. -/
private def jdExtractColEqs : List Expr → List (JdColRef × JdColRef)
  | [] => []
  | .cmp .eq (.col l₁ p₁ c₁) (.col l₂ p₂ c₂) :: rest =>
    ((l₁, p₁, c₁), (l₂, p₂, c₂)) :: jdExtractColEqs rest
  | _ :: rest => jdExtractColEqs rest

/-- One symmetric BFS expansion step over `eqs`. -/
private def jdEquivStep (eqs : List (JdColRef × JdColRef)) (cls : List JdColRef) :
    List JdColRef :=
  eqs.foldl (fun acc (r₁, r₂) =>
    let acc1 := if acc.contains r₁ && !acc.contains r₂ then acc ++ [r₂] else acc
    if acc1.contains r₂ && !acc1.contains r₁ then acc1 ++ [r₁] else acc1) cls

/-- Bounded fixed-point iteration for equivalence-class closure. -/
private def jdEquivLoop (eqs : List (JdColRef × JdColRef)) :
    Nat → List JdColRef → List JdColRef
  | 0, cls => cls
  | n + 1, cls =>
    let next := jdEquivStep eqs cls
    if next.length == cls.length then cls
    else jdEquivLoop eqs n next

/-- Compute the equivalence class of `col` under the symmetric transitive closure of `eqs`. -/
def jdEquivClassOf (eqs : List (JdColRef × JdColRef)) (col : JdColRef) : List JdColRef :=
  jdEquivLoop eqs eqs.length [col]

/-- Derive single-column literal predicates across equivalence classes. -/
private def jdDeriveLitPreds (eqs : List (JdColRef × JdColRef)) (flat : List Expr) : List Expr :=
  flat.flatMap fun
    | .cmp op (.col l p c) (.lit v) =>
      let r : JdColRef := (l, p, c)
      (jdEquivClassOf eqs r).filterMap fun r' =>
        if r' == r then none else some (.cmp op (jdColToExpr r') (.lit v))
    | .cmp op (.lit v) (.col l p c) =>
      let r : JdColRef := (l, p, c)
      (jdEquivClassOf eqs r).filterMap fun r' =>
        if r' == r then none else some (.cmp op (.lit v) (jdColToExpr r'))
    | _ => []

/-- Derive transitive column-to-column equalities across equivalence classes. -/
private def jdDeriveTransEqs (eqs : List (JdColRef × JdColRef)) : List Expr :=
  let cols := eqs.flatMap fun (r₁, r₂) => [r₁, r₂]
  cols.flatMap fun r₁ =>
    (jdEquivClassOf eqs r₁).filterMap fun r₂ =>
      if r₂ == r₁ then none else some (.cmp .eq (jdColToExpr r₁) (jdColToExpr r₂))

/-- Check whether `e` (or its symmetric equality `b = a`) is already syntactically present. -/
private def jdAlreadyPresent (existing : List Expr) (e : Expr) : Bool :=
  match e with
  | .cmp .eq a b => existing.any fun x => exprSynEq x e || exprSynEq x (.cmp .eq b a)
  | _ => existing.any fun x => exprSynEq x e

/-- Keep only candidates not already syntactically present in `seen` (or earlier in `candidates`). -/
private def jdDedupNew (seen : List Expr) (candidates : List Expr) : List Expr :=
  (candidates.foldl (fun (acc : List Expr × List Expr) e =>
    if jdAlreadyPresent acc.1 e then acc
    else (acc.1 ++ [e], acc.2 ++ [e])) (seen, [])).2

/-- Derive transitive literal predicates and column equalities for a `WHERE` filter list. -/
def jdDeriveFilter (fs : List Expr) : List Expr :=
  let flat := jdFlattenFilters fs
  let eqs := jdExtractColEqs flat
  if eqs.isEmpty then fs
  else
    let candidates := jdDeriveLitPreds eqs flat ++ jdDeriveTransEqs eqs
    let derived := jdDedupNew (fs ++ flat) candidates
    fs ++ derived

/-- Apply `jdDeriveFilter` to a single `Select` node. -/
def jdDeriveSelect : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (jdDeriveFilter filter) grp ord off lim
  | q => q

/-- `pred.join-derive`: bottom-up transitive equivalence-class predicate derivation. -/
def joinPredDerive (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (fun _ s => jdDeriveSelect s) 0

private theorem jdDeriveSelect_outputNames :
    ∀ q : Select, (jdDeriveSelect q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem joinPredDerive_outputNames (q : Query) :
    (joinPredDerive q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ s => jdDeriveSelect_outputNames s) 0 q

section JoinDeriveSound
variable {α : Type} [Scalar α] [DecidableEq α]

omit [DecidableEq α] in
private theorem jdIsTrue_andCell (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  unfold isTrue andCell boolCell truthOf
  cases ha : a.bind Scalar.truth with
  | none =>
    cases hb : b.bind Scalar.truth with
    | none => rfl
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]
  | some x =>
    cases x <;> cases hb : b.bind Scalar.truth with
    | none => simp [and3, Scalar.truth_ofBool]
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]

private theorem jdHoldsAll_mem {db : Tables α} {S : Stack α} {fs : List Expr}
    (h : holdsAll db S fs = true) {e : Expr} (he : e ∈ fs) :
    isTrue (evalExpr db S [] e) = true := by
  induction fs with
  | nil => cases he
  | cons x xs ih =>
    simp only [holdsAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | hmem
    · exact h.1
    · exact ih h.2 hmem

private theorem jdHoldsAll_of_forall {db : Tables α} {S : Stack α} :
    ∀ {xs : List Expr}, (∀ e ∈ xs, isTrue (evalExpr db S [] e) = true) →
      holdsAll db S xs = true
  | [], _ => rfl
  | x :: rest, h => by
    simp only [holdsAll, Bool.and_eq_true]
    exact ⟨h x (List.mem_cons_self ..),
      jdHoldsAll_of_forall (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

private theorem jdHoldsAll_flattenAnd (db : Tables α) (S : Stack α) :
    ∀ e : Expr, holdsAll db S (jdFlattenAnd e) = isTrue (evalExpr db S [] e)
  | .and a b => by
    rw [jdFlattenAnd, holdsAll_append, jdHoldsAll_flattenAnd db S a,
      jdHoldsAll_flattenAnd db S b]
    simp [evalExpr, jdIsTrue_andCell]
  | .col .. | .lit _ | .cmp .. | .arith .. | .or .. | .not _ | .isNull _ | .isNotNull _
  | .caseWhen .. | .size _ | .abs _ | .strPred .. | .fn .. | .countStar | .agg ..
  | .exists _ | .sub _ | .array _ => by
    simp [jdFlattenAnd, holdsAll]

private theorem jdHoldsAll_flattenFilters (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S (jdFlattenFilters fs) = holdsAll db S fs
  | [] => rfl
  | e :: rest => by
    unfold jdFlattenFilters
    simp only [List.flatMap_cons, holdsAll_append, holdsAll, jdHoldsAll_flattenAnd]
    exact congrArg (isTrue (evalExpr db S [] e) && ·) (jdHoldsAll_flattenFilters db S rest)

private theorem jdExtractColEqs_sound {db : Tables α} {S : Stack α} :
    ∀ {fs : List Expr} {r₁ r₂ : JdColRef},
      (r₁, r₂) ∈ jdExtractColEqs fs →
      holdsAll db S fs = true →
      ∃ x, lookupCol S r₁.1 r₁.2.1 r₁.2.2 = some x ∧ lookupCol S r₂.1 r₂.2.1 r₂.2.2 = some x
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
            simp only [jdExtractColEqs, List.mem_cons] at h
            rcases h with heq | hmem
            · cases heq
              exact (isTrue_cmpCell_eq_iff _ _).mp hf.1
            · exact jdExtractColEqs_sound hmem hf.2
          | _ => simp only [jdExtractColEqs] at h; exact jdExtractColEqs_sound h hf.2
        | _ => simp only [jdExtractColEqs] at h; exact jdExtractColEqs_sound h hf.2
      | _ => simp only [jdExtractColEqs] at h; exact jdExtractColEqs_sound h hf.2
    | _ => simp only [jdExtractColEqs] at h; exact jdExtractColEqs_sound h hf.2

private def JdClassValid (S : Stack α) (col : JdColRef) (cls : List JdColRef) : Prop :=
  ∀ r ∈ cls,
    lookupCol S r.1 r.2.1 r.2.2 = lookupCol S col.1 col.2.1 col.2.2 ∧
    (r ≠ col → ∃ x, lookupCol S col.1 col.2.1 col.2.2 = some x)

private theorem jdMem_of_contains {β : Type} [BEq β] [LawfulBEq β] {x : β} :
    ∀ {xs : List β}, xs.contains x = true → x ∈ xs
  | [], h => by simp at h
  | y :: rest, h => by
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hrest
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (jdMem_of_contains hrest)

private theorem jdEquivStep_valid {S : Stack α} {col : JdColRef}
    {eqs : List (JdColRef × JdColRef)}
    (heqs : ∀ p ∈ eqs,
      ∃ x, lookupCol S p.1.1 p.1.2.1 p.1.2.2 = some x ∧
           lookupCol S p.2.1 p.2.2.1 p.2.2.2 = some x)
    {cls : List JdColRef} (hcls : JdClassValid S col cls) :
    JdClassValid S col (jdEquivStep eqs cls) := by
  unfold jdEquivStep
  induction eqs generalizing cls with
  | nil => exact hcls
  | cons eq rest ih =>
    simp only [List.foldl_cons]
    apply ih (fun p hp => heqs p (List.mem_cons_of_mem _ hp))
    obtain ⟨x, hx₁, hx₂⟩ := heqs eq (List.mem_cons_self ..)
    have hacc1 : JdClassValid S col
        (if cls.contains eq.1 && !cls.contains eq.2 then cls ++ [eq.2] else cls) := by
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        have h1 := (hcls eq.1 (jdMem_of_contains hcond.1)).1
        intro r hr
        rcases List.mem_append.mp hr with hmem | hnew
        · exact hcls r hmem
        · simp only [List.mem_singleton] at hnew
          subst hnew
          refine ⟨?_, fun _ => ⟨x, h1.symm.trans hx₁⟩⟩
          rw [hx₂, ← hx₁, h1]
      · exact hcls
    generalize (if (cls.contains eq.1 && !cls.contains eq.2) = true then cls ++ [eq.2] else cls) = acc1 at hacc1 ⊢
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have h2 := (hacc1 eq.2 (jdMem_of_contains hcond.1)).1
      intro r hr
      rcases List.mem_append.mp hr with hmem | hnew
      · exact hacc1 r hmem
      · simp only [List.mem_singleton] at hnew
        subst hnew
        refine ⟨?_, fun _ => ⟨x, h2.symm.trans hx₂⟩⟩
        rw [hx₁, ← hx₂, h2]
    · exact hacc1

private theorem jdEquivLoop_valid {S : Stack α} {col : JdColRef}
    {eqs : List (JdColRef × JdColRef)}
    (heqs : ∀ p ∈ eqs,
      ∃ x, lookupCol S p.1.1 p.1.2.1 p.1.2.2 = some x ∧
           lookupCol S p.2.1 p.2.2.1 p.2.2.2 = some x) :
    ∀ (n : Nat) (cls : List JdColRef),
      JdClassValid S col cls → JdClassValid S col (jdEquivLoop eqs n cls)
  | 0, _, hcls => hcls
  | n + 1, cls, hcls => by
    unfold jdEquivLoop
    dsimp only
    split
    · exact hcls
    · exact jdEquivLoop_valid heqs n _ (jdEquivStep_valid heqs hcls)

private theorem jdEquivClassOf_valid {S : Stack α} {col : JdColRef}
    {eqs : List (JdColRef × JdColRef)}
    (heqs : ∀ p ∈ eqs,
      ∃ x, lookupCol S p.1.1 p.1.2.1 p.1.2.2 = some x ∧
           lookupCol S p.2.1 p.2.2.1 p.2.2.2 = some x) :
    JdClassValid S col (jdEquivClassOf eqs col) := by
  apply jdEquivLoop_valid heqs
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  exact ⟨rfl, fun h => absurd rfl h⟩

private theorem jdDedupNew_mem_aux :
    ∀ (cands seen out : List Expr) (e : Expr),
      e ∈ (cands.foldl (fun (acc : List Expr × List Expr) x =>
        if jdAlreadyPresent acc.1 x then acc
        else (acc.1 ++ [x], acc.2 ++ [x])) (seen, out)).2 →
      e ∈ out ∨ e ∈ cands
  | [], _, _, _, h => Or.inl h
  | c :: rest, seen, out, e, h => by
    simp only [List.foldl_cons] at h
    split at h
    · rcases jdDedupNew_mem_aux rest seen out e h with ho | hr
      · exact Or.inl ho
      · exact Or.inr (List.mem_cons_of_mem _ hr)
    · rcases jdDedupNew_mem_aux rest (seen ++ [c]) (out ++ [c]) e h with ho | hr
      · rcases List.mem_append.mp ho with ho' | hc
        · exact Or.inl ho'
        · simp only [List.mem_singleton] at hc
          subst hc
          exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ hr)

private theorem jdMem_dedupNew {seen cands : List Expr} {e : Expr}
    (h : e ∈ jdDedupNew seen cands) : e ∈ cands := by
  rcases jdDedupNew_mem_aux cands seen [] e h with hnil | hc
  · cases hnil
  · exact hc

private theorem jdDeriveLitPreds_sound {db : Tables α} {S : Stack α}
    {flat : List Expr} (hf : holdsAll db S flat = true)
    {e : Expr} (he : e ∈ jdDeriveLitPreds (jdExtractColEqs flat) flat) :
    isTrue (evalExpr db S [] e) = true := by
  have heqs : ∀ p ∈ jdExtractColEqs flat,
      ∃ x, lookupCol S p.1.1 p.1.2.1 p.1.2.2 = some x ∧
           lookupCol S p.2.1 p.2.2.1 p.2.2.2 = some x :=
    fun p hp => jdExtractColEqs_sound hp hf
  obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp he
  have hp_true := jdHoldsAll_mem hf hp
  cases p with
  | cmp op a b =>
    cases a with
    | col l p' c =>
      cases b with
      | lit v =>
        obtain ⟨r', hr', hopt⟩ := List.mem_filterMap.mp hmem
        split at hopt
        · cases hopt
        · cases hopt
          have hval := (jdEquivClassOf_valid heqs r' hr').1
          simpa only [jdColToExpr, evalExpr, hval] using hp_true
      | _ => cases hmem
    | lit v =>
      cases b with
      | col l p' c =>
        obtain ⟨r', hr', hopt⟩ := List.mem_filterMap.mp hmem
        split at hopt
        · cases hopt
        · cases hopt
          have hval := (jdEquivClassOf_valid heqs r' hr').1
          simpa only [jdColToExpr, evalExpr, hval] using hp_true
      | _ => cases hmem
    | _ => cases hmem
  | _ => cases hmem

private theorem jdDeriveTransEqs_sound {db : Tables α} {S : Stack α}
    {flat : List Expr} (hf : holdsAll db S flat = true)
    {e : Expr} (he : e ∈ jdDeriveTransEqs (jdExtractColEqs flat)) :
    isTrue (evalExpr db S [] e) = true := by
  have heqs : ∀ p ∈ jdExtractColEqs flat,
      ∃ x, lookupCol S p.1.1 p.1.2.1 p.1.2.2 = some x ∧
           lookupCol S p.2.1 p.2.2.1 p.2.2.2 = some x :=
    fun p hp => jdExtractColEqs_sound hp hf
  unfold jdDeriveTransEqs at he
  obtain ⟨r₁, _, hmem⟩ := List.mem_flatMap.mp he
  obtain ⟨r₂, hr₂, hopt⟩ := List.mem_filterMap.mp hmem
  split at hopt
  · cases hopt
  · rename_i hne
    cases hopt
    have hne' : r₂ ≠ r₁ := fun h => hne (by simp [h])
    obtain ⟨hval, hsome⟩ := jdEquivClassOf_valid heqs r₂ hr₂
    obtain ⟨x, hx⟩ := hsome hne'
    simp only [jdColToExpr, evalExpr]
    exact (isTrue_cmpCell_eq_iff _ _).mpr ⟨x, hx, hval.trans hx⟩

/-- Exact `holdsAll` preservation for `jdDeriveFilter` (unconditional). -/
theorem holdsAll_jdDeriveFilter (db : Tables α) (S : Stack α) (fs : List Expr) :
    holdsAll db S (jdDeriveFilter fs) = holdsAll db S fs := by
  unfold jdDeriveFilter
  dsimp only
  split
  · rfl
  · rw [holdsAll_append]
    cases hf : holdsAll db S fs with
    | false => rfl
    | true =>
      simp only [Bool.true_and]
      have hflat : holdsAll db S (jdFlattenFilters fs) = true := by
        rw [jdHoldsAll_flattenFilters, hf]
      apply jdHoldsAll_of_forall
      intro e he
      rcases List.mem_append.mp (jdMem_dedupNew he) with hlit | heq
      · exact jdDeriveLitPreds_sound hflat hlit
      · exact jdDeriveTransEqs_sound hflat heq

private theorem jdDeriveSelect_sound (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (jdDeriveSelect q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    simp only [jdDeriveSelect]
    apply evalSelect_mk_congr db S S d items items froms froms
      (jdDeriveFilter filter) filter grp grp ord off lim
    · apply List.filter_congr
      intro lv _
      exact holdsAll_jdDeriveFilter db (S ++ [lv]) filter
    · intro _; rfl
    · intro _; rfl
  | .unionAll _ _ _ => rfl

/-- **`joinPredDerive_sound`**: transitive equivalence-class predicate derivation preserves
`evalQuery db` row-for-row unconditionally. -/
theorem joinPredDerive_sound (db : Tables α) (q : Query) :
    evalQuery db (joinPredDerive q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => jdDeriveSelect_sound db S q) [] q

end JoinDeriveSound

/-! ## Pass 2: Monotonic-Function Predicate Folding (`expr.monotonic`) -/

/-- Algebraic and monotonicity laws on `Scalar α` justifying `monotonicSimplify`. -/
structure MonotonicLaws (α : Type) [Scalar α] [DecidableEq α] : Prop where
  abs_lt_zero : ∀ x : α,
    isTrue (cmpCell .lt (Scalar.abs x) (Scalar.ofLit (.int 0))) = false
  abs_isSome : ∀ x : α, (Scalar.abs x).isSome = true
  abs_ge_zero : ∀ x : α, (Scalar.abs x).isSome = true →
    isTrue (cmpCell .ge (Scalar.abs x) (Scalar.ofLit (.int 0))) = true
  add_shift_cmp : ∀ (op : CmpOp) (x : Option α) (c k : Int),
    isTrue (cmpCell op (arithCell .add x (Scalar.ofLit (.int c))) (Scalar.ofLit (.int k))) =
    isTrue (cmpCell op x (Scalar.ofLit (.int (k - c))))
  add_comm : ∀ x y : α, Scalar.arith .add x y = Scalar.arith .add y x

/-- Peel additive integer constants `(e + c)` or `(c + e)` from `lhs`, shifting the RHS `k` to `k - c`. -/
private def jdUnshiftAdd : Expr → Int → Expr × Int
  | .arith .add a b, k =>
    match b with
    | .lit (.int c) => jdUnshiftAdd a (k - c)
    | _ =>
      match a with
      | .lit (.int c) => jdUnshiftAdd b (k - c)
      | _ => (.arith .add a b, k)
  | e, k => (e, k)

/-- Simplify a predicate expression using monotonic-function and additive-shift identities. -/
def monotonicSimplifyPred : Expr → Expr
  | .and a b => .and (monotonicSimplifyPred a) (monotonicSimplifyPred b)
  | .or a b => .or (monotonicSimplifyPred a) (monotonicSimplifyPred b)
  | .cmp op lhs (.lit (.int k)) =>
    let (lhs', k') := jdUnshiftAdd lhs k
    match op, lhs', k' with
    | .lt, .abs _, 0 => .lit (.bool false)
    | .ge, .abs e, 0 => .isNotNull e
    | _, _, _ => .cmp op lhs' (.lit (.int k'))
  | e => e

private def jdMonotonicFroms (fs : List From) : List From :=
  fs.map fun
    | .leftJoin is on => .leftJoin is (monotonicSimplifyPred on)
    | f => f

/-- Apply `monotonicSimplifyPred` to the `WHERE` and `LEFT JOIN ON` predicates of a `Select`. -/
def jdMonotonicSelect : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items (jdMonotonicFroms froms) (filter.map monotonicSimplifyPred) grp ord off lim
  | q => q

/-- `expr.monotonic`: bottom-up monotonic-function predicate folding on `Query`. -/
def monotonicSimplify (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (fun _ s => jdMonotonicSelect s) 0

private theorem jdMonotonicSelect_outputNames :
    ∀ q : Select, (jdMonotonicSelect q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem monotonicSimplify_outputNames (q : Query) :
    (monotonicSimplify q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ s => jdMonotonicSelect_outputNames s) 0 q

section MonotonicSound
variable {α : Type} [Scalar α] [DecidableEq α]

omit [DecidableEq α] in
private theorem jdIsTrue_orCell (a b : Option α) :
    isTrue (orCell a b) = (isTrue a || isTrue b) := by
  unfold isTrue orCell boolCell truthOf
  cases ha : a.bind Scalar.truth with
  | none =>
    cases hb : b.bind Scalar.truth with
    | none => rfl
    | some y => cases y <;> simp [or3, Scalar.truth_ofBool]
  | some x =>
    cases x <;> cases hb : b.bind Scalar.truth with
    | none => simp [or3, Scalar.truth_ofBool]
    | some y => cases y <;> simp [or3, Scalar.truth_ofBool]

private theorem jdArithCell_add_comm (hl : MonotonicLaws α) (a b : Option α) :
    arithCell .add a b = arithCell .add b a := by
  cases a <;> cases b <;> simp [arithCell]
  exact hl.add_comm _ _

private theorem jdUnshiftAdd_sound (hl : MonotonicLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) (op : CmpOp) :
    ∀ (lhs : Expr) (k : Int),
      isTrue (cmpCell op (evalExpr db S grp (jdUnshiftAdd lhs k).1)
        (Scalar.ofLit (.int (jdUnshiftAdd lhs k).2))) =
      isTrue (cmpCell op (evalExpr db S grp lhs) (Scalar.ofLit (.int k)))
  | .arith .add a b, k => by
    unfold jdUnshiftAdd
    split
    · rename_i c
      rw [jdUnshiftAdd_sound hl db S grp op a (k - c)]
      simp only [evalExpr]
      exact (hl.add_shift_cmp op (evalExpr db S grp a) c k).symm
    · split
      · rename_i c
        rw [jdUnshiftAdd_sound hl db S grp op b (k - c)]
        simp only [evalExpr]
        rw [jdArithCell_add_comm hl]
        exact (hl.add_shift_cmp op (evalExpr db S grp b) c k).symm
      · rfl
  | .col .., _ | .lit _, _ | .cmp .., _ | .and .., _ | .or .., _ | .not _, _
  | .isNull _, _ | .isNotNull _, _ | .caseWhen .., _ | .size _, _ | .abs _, _
  | .strPred .., _ | .fn .., _ | .countStar, _ | .agg .., _ | .exists _, _
  | .sub _, _ | .array _, _ => rfl
  | .arith .sub _ _, _ | .arith .mul _ _, _ | .arith .div _ _, _
  | .arith .mod _ _, _ | .arith .pow _ _, _ => rfl

private theorem jdIsTrue_abs_lt_zero (hl : MonotonicLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) (e : Expr) :
    isTrue (cmpCell .lt ((evalExpr db S grp e).bind Scalar.abs) (Scalar.ofLit (.int 0))) =
    isTrue (evalExpr db S grp (.lit (.bool false))) := by
  simp only [evalExpr, Scalar.ofLit_bool, isTrue_ofBool]
  cases evalExpr db S grp e with
  | none => simp [cmpCell, isTrue, truthOf]
  | some x => exact hl.abs_lt_zero x

private theorem jdIsTrue_abs_ge_zero (hl : MonotonicLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) (e : Expr) :
    isTrue (cmpCell .ge ((evalExpr db S grp e).bind Scalar.abs) (Scalar.ofLit (.int 0))) =
    isTrue (evalExpr db S grp (.isNotNull e)) := by
  simp only [evalExpr, isTrue_ofBool]
  cases evalExpr db S grp e with
  | none => simp [cmpCell, isTrue, truthOf]
  | some x =>
    simp only [Option.bind_some, Option.isSome_some]
    exact hl.abs_ge_zero x (hl.abs_isSome x)

/-- Predicate-position soundness of `monotonicSimplifyPred` under `MonotonicLaws α`. -/
theorem isTrue_evalExpr_monotonicSimplifyPred (hl : MonotonicLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr,
      isTrue (evalExpr db S grp (monotonicSimplifyPred e)) = isTrue (evalExpr db S grp e)
  | .and a b => by
    simp only [monotonicSimplifyPred, evalExpr, jdIsTrue_andCell,
      isTrue_evalExpr_monotonicSimplifyPred hl db S grp a,
      isTrue_evalExpr_monotonicSimplifyPred hl db S grp b]
  | .or a b => by
    simp only [monotonicSimplifyPred, evalExpr, jdIsTrue_orCell,
      isTrue_evalExpr_monotonicSimplifyPred hl db S grp a,
      isTrue_evalExpr_monotonicSimplifyPred hl db S grp b]
  | .cmp op lhs (.lit (.int k)) => by
    have hunshift := jdUnshiftAdd_sound hl db S grp op lhs k
    simp only [monotonicSimplifyPred]
    generalize hpair : jdUnshiftAdd lhs k = p at hunshift ⊢
    rcases p with ⟨lhs', k'⟩
    dsimp only at hunshift ⊢
    change _ = isTrue (cmpCell op (evalExpr db S grp lhs) (Scalar.ofLit (.int k)))
    rw [← hunshift]
    cases op with
    | lt =>
      cases lhs' with
      | abs e =>
        by_cases hk : k' = 0
        · subst hk
          exact (jdIsTrue_abs_lt_zero hl db S grp e).symm
        · cases k' with
          | ofNat n =>
            cases n with
            | zero => exact absurd rfl hk
            | succ _ => rfl
          | negSucc _ => rfl
      | _ => rfl
    | ge =>
      cases lhs' with
      | abs e =>
        by_cases hk : k' = 0
        · subst hk
          exact (jdIsTrue_abs_ge_zero hl db S grp e).symm
        · cases k' with
          | ofNat n =>
            cases n with
            | zero => exact absurd rfl hk
            | succ _ => rfl
          | negSucc _ => rfl
      | _ => rfl
    | eq | ne | le | gt => rfl
  | .cmp _ _ (.lit (.bool _)) | .cmp _ _ (.lit (.float _))
  | .cmp _ _ (.lit (.string _)) | .cmp _ _ (.lit .null) => rfl
  | .cmp _ _ (.col ..) | .cmp _ _ (.cmp ..) | .cmp _ _ (.arith ..)
  | .cmp _ _ (.and ..) | .cmp _ _ (.or ..) | .cmp _ _ (.not _)
  | .cmp _ _ (.isNull _) | .cmp _ _ (.isNotNull _) | .cmp _ _ (.caseWhen ..)
  | .cmp _ _ (.size _) | .cmp _ _ (.abs _) | .cmp _ _ (.strPred ..)
  | .cmp _ _ (.fn ..) | .cmp _ _ .countStar | .cmp _ _ (.agg ..)
  | .cmp _ _ (.exists _) | .cmp _ _ (.sub _) | .cmp _ _ (.array _) => rfl
  | .col .. | .lit _ | .arith .. | .not _ | .isNull _ | .isNotNull _
  | .caseWhen .. | .size _ | .abs _ | .strPred .. | .fn .. | .countStar
  | .agg .. | .exists _ | .sub _ | .array _ => rfl

private theorem jdHoldsAll_map_monotonic (hl : MonotonicLaws α)
    (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr,
      holdsAll db S (fs.map monotonicSimplifyPred) = holdsAll db S fs
  | [] => rfl
  | e :: rest => by
    simp only [List.map_cons, holdsAll,
      isTrue_evalExpr_monotonicSimplifyPred hl db S [] e,
      jdHoldsAll_map_monotonic hl db S rest]

private theorem jdEvalFroms_monotonic (hl : MonotonicLaws α) (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (jdMonotonicFroms fs) acc = evalFroms db S fs acc
  | [], _ => rfl
  | .item i :: rest, acc => by
    simp only [jdMonotonicFroms, List.map_cons, evalFroms]
    exact jdEvalFroms_monotonic hl db S rest _
  | .leftJoin is on :: rest, acc => by
    simp only [jdMonotonicFroms, List.map_cons, evalFroms]
    have hstep :
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (monotonicSimplifyPred on))
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      have hfilt :
          ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (monotonicSimplifyPred on))) =
          ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ =>
          isTrue_evalExpr_monotonicSimplifyPred hl db (S ++ [lv']) [] on
      rw [hfilt]
    rw [hstep]
    exact jdEvalFroms_monotonic hl db S rest _

private theorem jdMonotonicSelect_sound (hl : MonotonicLaws α) (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (jdMonotonicSelect q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    simp only [jdMonotonicSelect]
    apply evalSelect_mk_congr db S S d items items (jdMonotonicFroms froms) froms
      (filter.map monotonicSimplifyPred) filter grp grp ord off lim
    · rw [jdEvalFroms_monotonic hl db S froms [[]]]
      apply List.filter_congr
      intro lv _
      exact jdHoldsAll_map_monotonic hl db (S ++ [lv]) filter
    · intro _; rfl
    · intro _; rfl
  | .unionAll _ _ _ => rfl

/-- **`monotonicSimplify_sound`**: monotonic-function predicate folding preserves
`evalQuery db` row-for-row under `MonotonicLaws α`. -/
theorem monotonicSimplify_sound (hl : MonotonicLaws α) (db : Tables α) (q : Query) :
    evalQuery db (monotonicSimplify q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S q => jdMonotonicSelect_sound hl db S q) [] q

end MonotonicSound

end CypherLean.Sql
