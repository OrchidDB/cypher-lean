import CypherLean.Sql
import CypherLean.Statistics

/-!
# Formally Verified Skew-Aware Query Rewrites

Data-driven query rewrites guided by `Statistics` (heavy hitters / MCVs,
skew ratios, and NULL fractions).

Every rewrite in this module is **unconditionally sound** for ALL databases `db`
and ALL `Statistics` documents — no `ValidDb` assumption and no freshness/accuracy
assumption on `Statistics` is required. Stale or wrong statistics can choose a
less optimal split, never a different query result.

1. **`nullSkewJoinFilter`** (`nullSkewJoinFilter_sound`, exact `=`):
   When an inner equi-join `a = b` references a column whose `Statistics` reports
   NULL skew (`nullFraction ≥ cfg.minNullFrac`), injects `IS NOT NULL` predicates
   into `WHERE` so NULL keys are filtered before hashing/shuffling (preventing
   NULL-key hash-partition stragglers).
2. **`skewJoinSplit`** (`skewJoinSplit_perm`, bag equivalence `List.Perm`):
   When a flat inner equi-join `t₁.c₁ = t₂.c₂` has heavy-hitter hot keys `H` in
   `Statistics`, splits the query into a `UNION ALL` of:
   - a **hot-key branch** (`t₁.c₁ ∈ H ∧ t₂.c₂ ∈ H`), enabling constant propagation,
     broadcast/nested-loop join, or index-specialized execution for skewed keys; and
   - a **cold-key branch** (`¬(t₁.c₁ ∈ H) ∧ ¬(t₂.c₂ ∈ H)`), isolating the balanced
     uniform tail for hash/partitioned join execution.
3. **`skewAggSplit`** (`skewAggSplit_perm`, bag equivalence `List.Perm`):
   When a `GROUP BY` query groups on a key (single- or multi-column) containing a
   skewed column with heavy hitters `H`, splits the aggregation into a `UNION ALL` of:
   - a **hot-key aggregation branch** (`k ∈ H`), with only `|H|` groups (ideal for
     local/salted pre-aggregation); and
   - a **cold-key aggregation branch** (`k IS NULL ∨ ¬(k ∈ H)`), preserving 3VL
     `NULL`-group semantics while eliminating straggler partitions.
4. **`skewRewriteQuery`** (`skewRewriteQuery_perm`, `skewRewriteQuery_outputNames`):
   Combines all three passes into a single certified data-driven rewriter.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

/-! ## Helper Definitions & Literal Predicates -/

/-- Literals guaranteed non-NULL by `Scalar` (`ofLit_bool`, `ofLit_int_isSome`, `ofLit_string_isSome`). -/
def isNonNullLit : Lit → Bool
  | .bool _ => true
  | .int _ => true
  | .string _ => true
  | _ => false

theorem ofLit_isSome_of_isNonNullLit {α : Type} [Scalar α] {v : Lit}
    (hv : isNonNullLit v = true) : ∃ x : α, Scalar.ofLit v = some x := by
  cases v with
  | bool b => exact ⟨Scalar.ofBool b, Scalar.ofLit_bool b⟩
  | int i =>
    have h := Scalar.ofLit_int_isSome (α := α) i
    cases heq : (Scalar.ofLit (.int i) : Option α) with
    | none => simp [heq] at h
    | some x => exact ⟨x, rfl⟩
  | string s =>
    have h := Scalar.ofLit_string_isSome (α := α) s
    cases heq : (Scalar.ofLit (.string s) : Option α) with
    | none => simp [heq] at h
    | some x => exact ⟨x, rfl⟩
  | null => simp [isNonNullLit] at hv
  | float _ => simp [isNonNullLit] at hv

theorem StatValue.toLit?_isNonNullLit {v : StatValue} {l : Lit}
    (h : v.toLit? = some l) : isNonNullLit l = true := by
  cases v with
  | bool b => simp [StatValue.toLit?] at h; subst h; rfl
  | text s => simp [StatValue.toLit?] at h; subst h; rfl
  | num f =>
    simp only [StatValue.toLit?] at h
    split at h
    · injection h with h'; subst h'; rfl
    · contradiction

theorem heavyHitterLits_nonNull (s : Statistics) (table col : String) (cfg : SkewThresholds) :
    ∀ l ∈ s.heavyHitterLits table col cfg, isNonNullLit l = true := by
  intro l hl
  unfold Statistics.heavyHitterLits at hl
  cases ht : s.table? table with
  | none => simp [ht] at hl
  | some t =>
    simp only [ht] at hl
    cases hc : t.column? col with
    | none => simp [hc] at hl
    | some c =>
      simp only [hc, ColumnStats.heavyHitterLits, List.mem_filterMap] at hl
      obtain ⟨⟨v, _⟩, _, hv⟩ := hl
      exact StatValue.toLit?_isNonNullLit hv

/-- Disjunction `e = v₁ OR e = v₂ OR ... OR e = vₘ` (or `FALSE` if empty). -/
def inListExpr (e : Expr) : List Lit → Expr
  | [] => .lit (.bool false)
  | [v] => .cmp .eq e (.lit v)
  | v :: vs => .or (.cmp .eq e (.lit v)) (inListExpr e vs)

/-- 3VL-safe complement for `GROUP BY` cold branch: `e IS NULL OR NOT (e IN vs)`. -/
def coldAggPred (e : Expr) (vs : List Lit) : Expr :=
  .or (.isNull e) (.not (inListExpr e vs))

/-- Pure evaluation of `inListExpr` on a cell value `a : Option α` and literal list `vs`. -/
def evalInListCell {α : Type} [Scalar α] [DecidableEq α] (a : Option α) : List Lit → Option α
  | [] => some (Scalar.ofBool false)
  | [v] => cmpCell .eq a (Scalar.ofLit v)
  | v :: v' :: vs => orCell (cmpCell .eq a (Scalar.ofLit v)) (evalInListCell a (v' :: vs))

theorem evalExpr_inListExpr_eq_cell {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (e : Expr) :
    ∀ vs : List Lit,
      evalExpr db S [] (inListExpr e vs) = evalInListCell (evalExpr db S [] e) vs
  | [] => by simp [inListExpr, evalExpr, evalInListCell, Scalar.ofLit_bool]
  | [v] => by simp [inListExpr, evalExpr, evalInListCell]
  | v :: v' :: vs => by
    simp only [inListExpr, evalExpr, evalInListCell]
    rw [evalExpr_inListExpr_eq_cell db S e (v' :: vs)]

private theorem orCell_ofBool {α : Type} [Scalar α] (b₁ b₂ : Bool) :
    orCell (some (Scalar.ofBool b₁) : Option α) (some (Scalar.ofBool b₂)) =
      some (Scalar.ofBool (b₁ || b₂)) := by
  cases b₁ <;> cases b₂ <;> simp [orCell, boolCell, or3, truthOf, Scalar.truth_ofBool]

private theorem notCell_ofBool {α : Type} [Scalar α] (b : Bool) :
    notCell (some (Scalar.ofBool b) : Option α) = some (Scalar.ofBool (!b)) := by
  simp [notCell, boolCell, not3, truthOf, Scalar.truth_ofBool]

private theorem isTrue_ofBool {α : Type} [Scalar α] (b : Bool) :
    isTrue (some (Scalar.ofBool b) : Option α) = b := by
  simp [isTrue, truthOf, Scalar.truth_ofBool]

theorem evalInListCell_some {α : Type} [Scalar α] [DecidableEq α] (x : α) :
    ∀ vs : List Lit, (∀ v ∈ vs, isNonNullLit v = true) →
      ∃ b : Bool, evalInListCell (some x) vs = some (Scalar.ofBool b)
  | [], _ => ⟨false, rfl⟩
  | [v], hvs => by
    obtain ⟨y, hy⟩ := ofLit_isSome_of_isNonNullLit (α := α) (hvs v (by simp))
    exact ⟨decide (x = y), by simp [evalInListCell, hy, cmpCell, cmpVal]⟩
  | v :: v' :: vs, hvs => by
    obtain ⟨y, hy⟩ := ofLit_isSome_of_isNonNullLit (α := α) (hvs v (by simp))
    obtain ⟨b₂, hb₂⟩ := evalInListCell_some x (v' :: vs) (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
    refine ⟨decide (x = y) || b₂, ?_⟩
    simp only [evalInListCell, hy, cmpCell, cmpVal, hb₂, orCell_ofBool]

theorem isTrue_evalInListCell_none {α : Type} [Scalar α] [DecidableEq α] :
    ∀ vs : List Lit, isTrue (evalInListCell (none : Option α) vs) = false
  | [] => by simp [evalInListCell, isTrue_ofBool]
  | [v] => by simp [evalInListCell, cmpCell, isTrue, truthOf]
  | v :: v' :: vs => by
    have ih := isTrue_evalInListCell_none (α := α) (v' :: vs)
    simp only [evalInListCell, cmpCell, orCell]
    have hnone : truthOf (none : Option α) = none := rfl
    rw [hnone]
    cases hy : truthOf (evalInListCell (none : Option α) (v' :: vs)) with
    | none => simp [or3, boolCell, isTrue, truthOf]
    | some b =>
      cases b with
      | false => simp [or3, boolCell, isTrue, truthOf]
      | true => simp [isTrue, hy] at ih

theorem isTrue_coldAggPred_eq_not {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (e : Expr) (vs : List Lit)
    (hvs : ∀ v ∈ vs, isNonNullLit v = true) :
    isTrue (evalExpr db S [] (coldAggPred e vs)) =
      !isTrue (evalExpr db S [] (inListExpr e vs)) := by
  simp only [coldAggPred, evalExpr, evalExpr_inListExpr_eq_cell]
  cases ha : evalExpr db S [] e with
  | none =>
    rw [isTrue_evalInListCell_none (α := α)]
    simp only [Option.isNone_none, orCell, boolCell, truthOf, Scalar.truth_ofBool]
    cases truthOf (notCell (evalInListCell (none : Option α) vs)) with
    | none => simp [or3, isTrue, truthOf, Scalar.truth_ofBool]
    | some b => simp [or3, isTrue, truthOf, Scalar.truth_ofBool]
  | some x =>
    obtain ⟨b, hb⟩ := evalInListCell_some (α := α) x vs hvs
    rw [hb]
    simp [notCell_ofBool, orCell_ofBool, isTrue_ofBool]

/-! ## Common List / FROM / Output Utilities -/

/-- Resolve flat FROM position `pos` to its base table name, if it is a `From.item (.table t)`. -/
def fromTableAt : List From → Nat → Option String
  | [], _ => none
  | .item (.table t) :: _, 0 => some t
  | .item _ :: _, 0 => none
  | .item _ :: rest, pos + 1 => fromTableAt rest pos
  | .leftJoin is _ :: rest, pos =>
    if pos < is.length then none else fromTableAt rest (pos - is.length)

private theorem holdsAll_append_skew {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (f₁ f₂ : List Expr) :
    holdsAll db S (f₁ ++ f₂) = (holdsAll db S f₁ && holdsAll db S f₂) := by
  induction f₁ with
  | nil => simp [holdsAll]
  | cons e es ih => simp [holdsAll, ih, Bool.and_assoc]

theorem holdsAll_mem_isTrue {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) {fs : List Expr} {e : Expr}
    (hmem : e ∈ fs) (hh : holdsAll db S fs = true) :
    isTrue (evalExpr db S [] e) = true := by
  induction fs with
  | nil => contradiction
  | cons f rest ih =>
    simp only [holdsAll, Bool.and_eq_true] at hh
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact hh.1
    · exact ih hrest hh.2

theorem zip_evalItems_eq {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) (items : List (Expr × String)) :
    (items.map Prod.snd).zip ((evalItems db S grp items).map Prod.snd) =
      evalItems db S grp items := by
  induction items with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk e n => simp [evalItems, ih]

theorem list_filter_split_perm {β : Type} (p q : β → Bool) (xs : List β) :
    (xs.filter (fun x => p x && q x) ++ xs.filter (fun x => p x && !q x)).Perm (xs.filter p) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter]
    cases hp : p x with
    | false => simpa using ih
    | true =>
      cases hq : q x with
      | true =>
        simp only [Bool.true_and, Bool.not_true, List.cons_append]
        exact List.Perm.cons x ih
      | false =>
        simp only [Bool.true_and, Bool.not_false]
        exact List.Perm.trans List.perm_middle (List.Perm.cons x ih)

/-! ## Pass 1: NULL-Skew Join Pre-Filtering (`nullSkewJoinFilter`) -/

/-- Collect `IS NOT NULL` pre-filters for equi-join columns with NULL skew in `Statistics`. -/
def nullSkewExtras (stats : Statistics) (cfg : SkewThresholds) (froms : List From)
    (lvl : Nat) : List Expr → List Expr
  | [] => []
  | .cmp .eq (.col l₁ p₁ c₁) (.col l₂ p₂ c₂) :: rest =>
    let e₁ := Expr.col l₁ p₁ c₁
    let e₂ := Expr.col l₂ p₂ c₂
    let add₁ :=
      if l₁ == lvl then
        match fromTableAt froms p₁ with
        | some t₁ => if stats.hasNullSkew t₁ c₁ cfg then [Expr.isNotNull e₁] else []
        | none => []
      else []
    let add₂ :=
      if l₂ == lvl then
        match fromTableAt froms p₂ with
        | some t₂ => if stats.hasNullSkew t₂ c₂ cfg then [Expr.isNotNull e₂] else []
        | none => []
      else []
    add₁ ++ add₂ ++ nullSkewExtras stats cfg froms lvl rest
  | _ :: rest => nullSkewExtras stats cfg froms lvl rest

private theorem nullSkewExtras_implied {α : Type} [Scalar α] [DecidableEq α]
    (stats : Statistics) (cfg : SkewThresholds) (froms : List From) (lvl : Nat)
    (db : Tables α) (S : Stack α) :
    ∀ filter : List Expr,
      holdsAll db S filter = true →
      holdsAll db S (nullSkewExtras stats cfg froms lvl filter) = true := by
  intro filter
  induction filter with
  | nil => intro _; rfl
  | cons e rest ih =>
    intro hh
    simp only [holdsAll, Bool.and_eq_true] at hh
    unfold nullSkewExtras
    split
    · contradiction
    · rename_i l₁ p₁ c₁ l₂ p₂ c₂ rest' heq
      injection heq with h1 h2
      subst h1; subst h2
      have heq' := (isTrue_cmpCell_eq_iff _ _).mp hh.1
      obtain ⟨x, hx₁, hx₂⟩ := heq'
      simp only [holdsAll_append_skew, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ih hh.2⟩
      · by_cases hl₁ : (l₁ == lvl) = true
        · rw [if_pos hl₁]
          cases fromTableAt froms p₁ with
          | none => rfl
          | some t₁ =>
            dsimp only
            by_cases hs : stats.hasNullSkew t₁ c₁ cfg = true
            · rw [if_pos hs]
              simp only [holdsAll, evalExpr, Bool.and_true]
              rw [show lookupCol S l₁ p₁ c₁ = some x from hx₁]
              simp [isTrue, truthOf, Scalar.truth_ofBool]
            · rw [if_neg hs]; rfl
        · rw [if_neg hl₁]; rfl
      · by_cases hl₂ : (l₂ == lvl) = true
        · rw [if_pos hl₂]
          cases fromTableAt froms p₂ with
          | none => rfl
          | some t₂ =>
            dsimp only
            by_cases hs : stats.hasNullSkew t₂ c₂ cfg = true
            · rw [if_pos hs]
              simp only [holdsAll, evalExpr, Bool.and_true]
              rw [show lookupCol S l₂ p₂ c₂ = some x from hx₂]
              simp [isTrue, truthOf, Scalar.truth_ofBool]
            · rw [if_neg hs]; rfl
        · rw [if_neg hl₂]; rfl
    · rename_i _ rest' _ heq
      injection heq with _ h2; subst h2
      exact ih hh.2

/-- Inject `IS NOT NULL` filters on NULL-skewed inner equi-join columns (exact semantics). -/
def nullSkewJoinFilterSelect (stats : Statistics) (cfg : SkewThresholds) (lvl : Nat) :
    Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (filter ++ nullSkewExtras stats cfg froms lvl filter) grp ord off lim
  | .unionAll names a b =>
    .unionAll names (nullSkewJoinFilterSelect stats cfg lvl a)
      (nullSkewJoinFilterSelect stats cfg lvl b)

/-- Top-level NULL-skew join pre-filter pass. -/
def nullSkewJoinFilter (stats : Statistics) (cfg : SkewThresholds := {}) (q : Query) : Query :=
  nullSkewJoinFilterSelect stats cfg 0 q

theorem nullSkewJoinFilterSelect_sound {α : Type} [Scalar α] [DecidableEq α]
    (stats : Statistics) (cfg : SkewThresholds) (lvl : Nat) (db : Tables α) (S : Stack α) :
    ∀ s : Select, evalSelect db S (nullSkewJoinFilterSelect stats cfg lvl s) = evalSelect db S s
  | .mk d items froms filter grp ord off lim => by
    have hfilt :
        ((evalFroms db S froms [[]]).filter fun lv =>
            holdsAll db (S ++ [lv]) (filter ++ nullSkewExtras stats cfg froms lvl filter)) =
          ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) := by
      apply List.filter_congr
      intro lv _
      rw [holdsAll_append_skew]
      cases hh : holdsAll db (S ++ [lv]) filter with
      | false => simp
      | true =>
        simp [nullSkewExtras_implied stats cfg froms lvl db (S ++ [lv]) filter hh]
    show evalSelect db S (.mk d items froms (filter ++ nullSkewExtras stats cfg froms lvl filter) grp ord off lim) =
      evalSelect db S (.mk d items froms filter grp ord off lim)
    rw [evalSelect.eq_def, evalSelect.eq_def]
    dsimp only
    rw [hfilt]
  | .unionAll names a b => by
    simp only [nullSkewJoinFilterSelect, evalSelect,
      nullSkewJoinFilterSelect_sound stats cfg lvl db S a,
      nullSkewJoinFilterSelect_sound stats cfg lvl db S b]

theorem nullSkewJoinFilter_sound {α : Type} [Scalar α] [DecidableEq α]
    (stats : Statistics) (cfg : SkewThresholds := {}) (db : Tables α) (q : Query) :
    evalQuery db (nullSkewJoinFilter stats cfg q) = evalQuery db q :=
  nullSkewJoinFilterSelect_sound stats cfg 0 db [] q

theorem nullSkewJoinFilterSelect_outputNames (stats : Statistics) (cfg : SkewThresholds)
    (lvl : Nat) : ∀ s : Select, (nullSkewJoinFilterSelect stats cfg lvl s).outputNames = s.outputNames
  | .mk _ _ _ _ _ _ _ _ => rfl
  | .unionAll _ _ _ => rfl

theorem nullSkewJoinFilter_outputNames (stats : Statistics) (cfg : SkewThresholds := {}) (q : Query) :
    (nullSkewJoinFilter stats cfg q).outputNames = q.outputNames :=
  nullSkewJoinFilterSelect_outputNames stats cfg 0 q

/-! ## Pass 2: Skewed Equi-Join Hot/Cold `UNION ALL` Split (`skewJoinSplit`) -/

/-- Find the first inner equi-join `col 0 p₁ c₁ = col 0 p₂ c₂` in `filter` whose
join columns have heavy-hitter literals `H` in `Statistics`. -/
def findSkewedJoinKey (stats : Statistics) (cfg : SkewThresholds) (froms : List From) :
    List Expr → Option (Expr × Expr × List Lit)
  | [] => none
  | .cmp .eq (.col 0 p₁ c₁) (.col 0 p₂ c₂) :: rest =>
    if p₁ != p₂ then
      let h₁ := match fromTableAt froms p₁ with
        | some t₁ => stats.heavyHitterLits t₁ c₁ cfg
        | none => []
      let h₂ := match fromTableAt froms p₂ with
        | some t₂ => stats.heavyHitterLits t₂ c₂ cfg
        | none => []
      let hot := if !h₁.isEmpty then h₁ else h₂
      if !hot.isEmpty then
        some (.col 0 p₁ c₁, .col 0 p₂ c₂, hot)
      else
        findSkewedJoinKey stats cfg froms rest
    else
      findSkewedJoinKey stats cfg froms rest
  | _ :: rest => findSkewedJoinKey stats cfg froms rest

private theorem findSkewedJoinKey_spec (stats : Statistics) (cfg : SkewThresholds)
    (froms : List From) {filter : List Expr} {lhs rhs : Expr} {hot : List Lit}
    (h : findSkewedJoinKey stats cfg froms filter = some (lhs, rhs, hot)) :
    Expr.cmp .eq lhs rhs ∈ filter ∧ ∀ l ∈ hot, isNonNullLit l = true := by
  induction filter with
  | nil => simp [findSkewedJoinKey] at h
  | cons e rest ih =>
    unfold findSkewedJoinKey at h
    split at h
    · contradiction
    · rename_i p₁ c₁ p₂ c₂ rest' heq
      injection heq with h1 h2
      subst h1; subst h2
      dsimp only at h
      by_cases hne : (p₁ != p₂) = true
      · rw [if_pos hne] at h
        let h₁ := match fromTableAt froms p₁ with
          | some t₁ => stats.heavyHitterLits t₁ c₁ cfg
          | none => []
        let h₂ := match fromTableAt froms p₂ with
          | some t₂ => stats.heavyHitterLits t₂ c₂ cfg
          | none => []
        let hot' := if !h₁.isEmpty then h₁ else h₂
        change (if !hot'.isEmpty then some (.col 0 p₁ c₁, .col 0 p₂ c₂, hot')
          else findSkewedJoinKey stats cfg froms rest) = some (lhs, rhs, hot) at h
        by_cases hneHot : (!hot'.isEmpty) = true
        · rw [if_pos hneHot] at h
          injection h with h'
          have h1 : Expr.col 0 p₁ c₁ = lhs := (Prod.mk.inj h').1
          have h2 : Expr.col 0 p₂ c₂ = rhs := (Prod.mk.inj (Prod.mk.inj h').2).1
          have h3 : hot' = hot := (Prod.mk.inj (Prod.mk.inj h').2).2
          refine ⟨by rw [← h1, ← h2]; exact List.mem_cons_self, ?_⟩
          intro l hl
          rw [← h3] at hl
          dsimp only [hot'] at hl
          split at hl
          · dsimp only [h₁] at hl
            cases ht₁ : fromTableAt froms p₁ with
            | none => simp [ht₁] at hl
            | some t₁ =>
              simp only [ht₁] at hl
              exact heavyHitterLits_nonNull stats t₁ c₁ cfg l hl
          · dsimp only [h₂] at hl
            cases ht₂ : fromTableAt froms p₂ with
            | none => simp [ht₂] at hl
            | some t₂ =>
              simp only [ht₂] at hl
              exact heavyHitterLits_nonNull stats t₂ c₂ cfg l hl
        · rw [if_neg hneHot] at h
          obtain ⟨hm, hn⟩ := ih h
          exact ⟨List.mem_cons_of_mem _ hm, hn⟩
      · rw [if_neg hne] at h
        obtain ⟨hm, hn⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hm, hn⟩
    · rename_i _ rest' _ heq
      injection heq with _ h2; subst h2
      obtain ⟨hm, hn⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hn⟩

/-- Split a flat inner equi-join with heavy-hitter hot keys into a `UNION ALL` of
a hot-key branch (`lhs ∈ H ∧ rhs ∈ H`) and a cold-key branch (`¬(lhs ∈ H) ∧ ¬(rhs ∈ H)`). -/
def skewJoinSplit (stats : Statistics) (cfg : SkewThresholds := {}) : Query → Query
  | .mk false items froms filter none [] 0 none =>
    match findSkewedJoinKey stats cfg froms filter with
    | some (lhs, rhs, hot) =>
      let hotBranch := Select.mk false items froms
        (filter ++ [inListExpr lhs hot, inListExpr rhs hot]) none [] 0 none
      let coldBranch := Select.mk false items froms
        (filter ++ [.not (inListExpr lhs hot), .not (inListExpr rhs hot)]) none [] 0 none
      .unionAll (items.map Prod.snd) hotBranch coldBranch
    | none => .mk false items froms filter none [] 0 none
  | .unionAll names a b =>
    .unionAll names (skewJoinSplit stats cfg a) (skewJoinSplit stats cfg b)
  | q => q

theorem skewJoinSplit_perm {α : Type} [Scalar α] [DecidableEq α]
    (stats : Statistics) (cfg : SkewThresholds := {}) (db : Tables α) :
    ∀ q : Query, (evalQuery db (skewJoinSplit stats cfg q)).Perm (evalQuery db q)
  | .mk false items froms filter none [] 0 none => by
    unfold skewJoinSplit
    cases hfind : findSkewedJoinKey stats cfg froms filter with
    | none => exact List.Perm.refl _
    | some triple =>
      rcases triple with ⟨lhs, rhs, hot⟩
      obtain ⟨hmem, hnonnull⟩ := findSkewedJoinKey_spec stats cfg froms hfind
      simp only [evalQuery, evalSelect, orderRows_nil, window, List.drop_zero, Bool.false_eq_true,
        ↓reduceIte, List.map_map, List.nil_append, Function.comp_def]
      -- Simplify `unionAll` column re-zipping, which is identity on `evalItems`.
      have hzip : ∀ rows : List (Level α),
          (rows.map (fun x => (items.map Prod.snd).zip
              ((evalItems db [x] [x] items).map Prod.snd))) =
          rows.map (fun x => evalItems db [x] [x] items) := by
        intro rows
        apply List.map_congr_left
        intro lv _
        exact zip_evalItems_eq db [lv] [lv] items
      rw [hzip, hzip]
      rw [← List.map_append]
      apply List.Perm.map
      -- Show the two filtered lists are a partition of `kept` by `q lv = isTrue (inListExpr lhs hot)`.
      let base := evalFroms db [] froms [[]]
      let p : Level α → Bool := fun lv => holdsAll db [lv] filter
      let q : Level α → Bool := fun lv => isTrue (evalExpr db [lv] [] (inListExpr lhs hot))
      have hhot :
          (base.filter fun lv => holdsAll db [lv] (filter ++ [inListExpr lhs hot, inListExpr rhs hot])) =
          (base.filter fun lv => p lv && q lv) := by
        apply List.filter_congr
        intro lv _
        rw [holdsAll_append_skew]
        cases hp : holdsAll db [lv] filter with
        | false => simp [p, hp]
        | true =>
          have heq := (isTrue_cmpCell_eq_iff _ _).mp (holdsAll_mem_isTrue db [lv] hmem hp)
          obtain ⟨x, hx₁, hx₂⟩ := heq
          simp only [p, q, hp, Bool.true_and, holdsAll, Bool.and_true,
            evalExpr_inListExpr_eq_cell, hx₁, hx₂, Bool.and_self]
      have hcold :
          (base.filter fun lv =>
            holdsAll db [lv] (filter ++ [.not (inListExpr lhs hot), .not (inListExpr rhs hot)])) =
          (base.filter fun lv => p lv && !q lv) := by
        apply List.filter_congr
        intro lv _
        rw [holdsAll_append_skew]
        cases hp : holdsAll db [lv] filter with
        | false => simp [p, hp]
        | true =>
          have heq := (isTrue_cmpCell_eq_iff _ _).mp (holdsAll_mem_isTrue db [lv] hmem hp)
          obtain ⟨x, hx₁, hx₂⟩ := heq
          obtain ⟨b, hb⟩ := evalInListCell_some x hot hnonnull
          simp only [p, q, hp, Bool.true_and, holdsAll, Bool.and_true, evalExpr,
            evalExpr_inListExpr_eq_cell, hx₁, hx₂, hb, notCell_ofBool, isTrue_ofBool, Bool.and_self]
      rw [hhot, hcold]
      exact list_filter_split_perm p q base
  | .unionAll names a b => by
    simp only [skewJoinSplit, evalQuery, evalSelect]
    exact List.Perm.append
      ((skewJoinSplit_perm stats cfg db a).map _)
      ((skewJoinSplit_perm stats cfg db b).map _)
  | .mk true _ _ _ _ _ _ _ => List.Perm.refl _
  | .mk false _ _ _ (some _) _ _ _ => List.Perm.refl _
  | .mk false _ _ _ none (_ :: _) _ _ => List.Perm.refl _
  | .mk false _ _ _ none [] (_ + 1) _ => List.Perm.refl _
  | .mk false _ _ _ none [] 0 (some _) => List.Perm.refl _

theorem skewJoinSplit_outputNames (stats : Statistics) (cfg : SkewThresholds := {}) :
    ∀ q : Query, (skewJoinSplit stats cfg q).outputNames = q.outputNames
  | .mk false items froms filter none [] 0 none => by
    unfold skewJoinSplit
    cases findSkewedJoinKey stats cfg froms filter <;> rfl
  | .unionAll _ _ _ => rfl
  | .mk true _ _ _ _ _ _ _ => rfl
  | .mk false _ _ _ (some _) _ _ _ => rfl
  | .mk false _ _ _ none (_ :: _) _ _ => rfl
  | .mk false _ _ _ none [] (_ + 1) _ => rfl
  | .mk false _ _ _ none [] 0 (some _) => rfl

/-! ## Pass 3: Skewed `GROUP BY` Hot/Cold `UNION ALL` Split (`skewAggSplit`) -/

/-- Filtering a list by a predicate that depends ONLY on the grouping key commutes
with `groupBy`: every surviving group is intact, and dropped groups disappear completely. -/
private theorem skew_groupBy_filter_key {γ β : Type} [DecidableEq β] (key : γ → β) (P : β → Bool) :
    ∀ xs : List γ,
      groupBy key (xs.filter fun x => P (key x)) =
        (groupBy key xs).filter fun g => match g with | [] => false | x :: _ => P (key x) := by
  have aux : ∀ (n : Nat) (xs : List γ), xs.length ≤ n →
      groupBy key (xs.filter fun x => P (key x)) =
        (groupBy key xs).filter fun g => match g with | [] => false | x :: _ => P (key x) := by
    intro n
    induction n with
    | zero =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons x xs =>
        have hxs : xs.length ≤ m := Nat.le_of_succ_le_succ hlen
        have hrest_len : (xs.filter fun y => !decide (key y = key x)).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) hxs
        simp only [List.filter, groupBy]
        cases hpx : P (key x) with
        | true =>
          simp only [groupBy, List.filter]
          -- First group: `P (key y) && decide (key y = key x) = decide (key y = key x)` since `P (key x) = true`.
          have hgrp :
              (xs.filter (fun y => P (key y))).filter (fun y => decide (key y = key x)) =
              xs.filter (fun y => decide (key y = key x)) := by
            rw [List.filter_filter]
            apply List.filter_congr
            intro y _
            cases hEq : decide (key y = key x) with
            | false => simp
            | true =>
              have hyx : key y = key x := of_decide_eq_true hEq
              simp [hyx, hpx]
          -- Remaining elements: commute the two filters and apply IH.
          have hrem :
              (xs.filter (fun y => P (key y))).filter (fun y => !decide (key y = key x)) =
              (xs.filter (fun y => !decide (key y = key x))).filter (fun y => P (key y)) := by
            rw [List.filter_filter, List.filter_filter]
            apply List.filter_congr
            intro y _
            exact Bool.and_comm _ _
          rw [hgrp, hrem, ih _ hrest_len]
        | false =>
          -- Since `P (key x) = false`, any `y` with `P (key y) = true` has `key y ≠ key x`.
          have hrem :
              xs.filter (fun y => P (key y)) =
              (xs.filter (fun y => !decide (key y = key x))).filter (fun y => P (key y)) := by
            rw [List.filter_filter]
            apply List.filter_congr
            intro y _
            cases hpy : P (key y) with
            | false => simp
            | true =>
              have hne : key y ≠ key x := by
                intro heq; rw [heq] at hpy; rw [hpx] at hpy; contradiction
              simp [hne]
          rw [hrem, ih _ hrest_len]
  intro xs
  exact aux xs.length xs (Nat.le_refl _)

theorem groupBy_split_key_perm {γ β : Type} [DecidableEq β] (key : γ → β) (P : β → Bool)
    (xs : List γ) :
    (groupBy key (xs.filter fun x => P (key x)) ++
      groupBy key (xs.filter fun x => !P (key x))).Perm (groupBy key xs) := by
  rw [skew_groupBy_filter_key key P xs, skew_groupBy_filter_key key (fun k => !P k) xs]
  -- Every group in `groupBy key xs` is non-empty, so `!P (key x)` is the exact complement on groups.
  have hnonempty : ∀ g ∈ groupBy key xs, g ≠ [] := by
    have aux : ∀ (n : Nat) (ys : List γ), ys.length ≤ n → ∀ g ∈ groupBy key ys, g ≠ [] := by
      intro n
      induction n with
      | zero =>
        intro ys hlen g hg
        cases ys with
        | nil => simp [groupBy] at hg
        | cons _ _ => simp at hlen
      | succ m ih =>
        intro ys hlen g hg
        cases ys with
        | nil => simp [groupBy] at hg
        | cons y ys =>
          simp only [groupBy, List.mem_cons] at hg
          rcases hg with rfl | hmem
          · exact List.cons_ne_nil _ _
          · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hlen)) g hmem
    exact aux xs.length xs (Nat.le_refl _)
  let qg : List γ → Bool := fun g => match g with | [] => false | x :: _ => P (key x)
  have hcompl :
      ((groupBy key xs).filter fun g => match g with | [] => false | x :: _ => !P (key x)) =
      ((groupBy key xs).filter fun g => !qg g) := by
    apply List.filter_congr
    intro g hg
    cases g with
    | nil => exact absurd rfl (hnonempty [] hg)
    | cons x _ => rfl
  rw [hcompl]
  have h := list_filter_split_perm (fun _ => true) qg (groupBy key xs)
  have hftrue : ∀ l : List (List γ), l.filter (fun _ => true) = l := fun l => by
    induction l with | nil => rfl | cons _ _ ih => simp [ih]
  rw [hftrue] at h
  simpa [qg] using h

/-- Find the first `GROUP BY` key expression `col 0 pos col` (with its index `idx` in `ks`)
whose table/column has heavy-hitter literals in `Statistics`. -/
def findSkewedGroupKey (stats : Statistics) (cfg : SkewThresholds) (froms : List From)
    (ks : List Expr) (idx : Nat) : Option (Nat × Expr × List Lit) :=
  match ks with
  | [] => none
  | .col 0 pos col :: rest =>
    let hot := match fromTableAt froms pos with
      | some t => stats.heavyHitterLits t col cfg
      | none => []
    if !hot.isEmpty then
      some (idx, .col 0 pos col, hot)
    else
      findSkewedGroupKey stats cfg froms rest (idx + 1)
  | _ :: rest => findSkewedGroupKey stats cfg froms rest (idx + 1)

private theorem findSkewedGroupKey_spec (stats : Statistics) (cfg : SkewThresholds)
    (froms : List From) :
    ∀ (ks : List Expr) (offset idx : Nat) (e : Expr) (hot : List Lit),
      findSkewedGroupKey stats cfg froms ks offset = some (idx, e, hot) →
      idx ≥ offset ∧ ks[idx - offset]? = some e ∧ ∀ l ∈ hot, isNonNullLit l = true := by
  intro ks
  induction ks with
  | nil =>
    intro offset idx e hot h
    simp [findSkewedGroupKey] at h
  | cons k rest ih =>
    intro offset idx e hot h
    unfold findSkewedGroupKey at h
    split at h
    · contradiction
    · rename_i pos col rest' heq
      injection heq with hk hrest
      subst hk; subst hrest
      dsimp only at h
      let hot' := match fromTableAt froms pos with
        | some t => stats.heavyHitterLits t col cfg
        | none => []
      change (if !hot'.isEmpty then some (offset, .col 0 pos col, hot')
        else findSkewedGroupKey stats cfg froms rest (offset + 1)) = some (idx, e, hot) at h
      by_cases hneHot : (!hot'.isEmpty) = true
      · rw [if_pos hneHot] at h
        injection h with h'
        have h1 : offset = idx := (Prod.mk.inj h').1
        have h2 : Expr.col 0 pos col = e := (Prod.mk.inj (Prod.mk.inj h').2).1
        have h3 : hot' = hot := (Prod.mk.inj (Prod.mk.inj h').2).2
        subst h1; subst h2
        refine ⟨Nat.le_refl _, by simp, ?_⟩
        intro l hl
        rw [← h3] at hl
        dsimp only [hot'] at hl
        cases ht : fromTableAt froms pos with
        | none => simp [ht] at hl
        | some t =>
          simp only [ht] at hl
          exact heavyHitterLits_nonNull stats t col cfg l hl
      · rw [if_neg hneHot] at h
        obtain ⟨hge, hget, hnn⟩ := ih (offset + 1) idx e hot h
        have hsub : idx - offset = (idx - (offset + 1)) + 1 := by omega
        exact ⟨by omega, by rw [hsub]; exact hget, hnn⟩
    · rename_i _ rest' _ heq
      injection heq with _ hrest
      subst hrest
      obtain ⟨hge, hget, hnn⟩ := ih (offset + 1) idx e hot h
      have hsub : idx - offset = (idx - (offset + 1)) + 1 := by omega
      exact ⟨by omega, by rw [hsub]; exact hget, hnn⟩

private theorem evalKeys_getElem? {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) :
    ∀ (ks : List Expr) (idx : Nat) (e : Expr),
      ks[idx]? = some e →
      (evalKeys db S ks)[idx]? = some (evalExpr db S [] e)
  | [], _, _, h => by simp at h
  | k :: rest, 0, e, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [evalKeys]
  | _ :: rest, idx + 1, e, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact evalKeys_getElem? db S rest idx e h

/-- Split a `GROUP BY` query with a skewed group key into a `UNION ALL` of:
- a hot-key aggregation branch (`e ∈ H`), and
- a cold-key aggregation branch (`e IS NULL ∨ ¬(e ∈ H)`). -/
def skewAggSplit (stats : Statistics) (cfg : SkewThresholds := {}) : Query → Query
  | .mk false items froms filter (some (k :: ks)) [] 0 none =>
    match findSkewedGroupKey stats cfg froms (k :: ks) 0 with
    | some (_, e, hot) =>
      let hotBranch := Select.mk false items froms
        (filter ++ [inListExpr e hot]) (some (k :: ks)) [] 0 none
      let coldBranch := Select.mk false items froms
        (filter ++ [coldAggPred e hot]) (some (k :: ks)) [] 0 none
      .unionAll (items.map Prod.snd) hotBranch coldBranch
    | none => .mk false items froms filter (some (k :: ks)) [] 0 none
  | .unionAll names a b =>
    .unionAll names (skewAggSplit stats cfg a) (skewAggSplit stats cfg b)
  | q => q

theorem skewAggSplit_perm {α : Type} [Scalar α] [DecidableEq α]
    (stats : Statistics) (cfg : SkewThresholds := {}) (db : Tables α) :
    ∀ q : Query, (evalQuery db (skewAggSplit stats cfg q)).Perm (evalQuery db q)
  | .mk false items froms filter (some (k :: ks)) [] 0 none => by
    unfold skewAggSplit
    cases hfind : findSkewedGroupKey stats cfg froms (k :: ks) 0 with
    | none => exact List.Perm.refl _
    | some triple =>
      rcases triple with ⟨idx, e, hot⟩
      obtain ⟨_, hget, hnonnull⟩ := findSkewedGroupKey_spec stats cfg froms (k :: ks) 0 idx e hot hfind
      simp only [Nat.sub_zero] at hget
      simp only [evalQuery, evalSelect, orderRows_nil, window, List.drop_zero, Bool.false_eq_true,
        ↓reduceIte, List.map_map, List.nil_append, Function.comp_def]
      have hzip : ∀ gs : List (List (Level α)),
          (gs.map (fun x => (items.map Prod.snd).zip
              ((evalItems db [x.headD []] x items).map Prod.snd))) =
          gs.map (fun x => evalItems db [x.headD []] x items) := by
        intro gs
        apply List.map_congr_left
        intro g _
        exact zip_evalItems_eq db [g.headD []] g items
      rw [hzip, hzip, ← List.map_append]
      apply List.Perm.map
      let kept := (evalFroms db [] froms [[]]).filter fun lv => holdsAll db [lv] filter
      let keyFn : Level α → List (Option α) := fun lv => evalKeys db [lv] (k :: ks)
      let P : List (Option α) → Bool := fun kv =>
        isTrue (evalInListCell (kv[idx]?.join) hot)
      have hhot_kept :
          ((evalFroms db [] froms [[]]).filter fun lv =>
              holdsAll db [lv] (filter ++ [inListExpr e hot])) =
          kept.filter (fun lv => P (keyFn lv)) := by
        dsimp only [kept]
        rw [List.filter_filter]
        apply List.filter_congr
        intro lv _
        rw [holdsAll_append_skew]
        have hkv := evalKeys_getElem? db [lv] (k :: ks) idx e hget
        simp [holdsAll, P, keyFn, hkv, Option.join, evalExpr_inListExpr_eq_cell, Bool.and_comm]
      have hcold_kept :
          ((evalFroms db [] froms [[]]).filter fun lv =>
              holdsAll db [lv] (filter ++ [coldAggPred e hot])) =
          kept.filter (fun lv => !P (keyFn lv)) := by
        dsimp only [kept]
        rw [List.filter_filter]
        apply List.filter_congr
        intro lv _
        rw [holdsAll_append_skew]
        have hkv := evalKeys_getElem? db [lv] (k :: ks) idx e hget
        have hcompl := isTrue_coldAggPred_eq_not db [lv] e hot hnonnull
        simp [holdsAll, P, keyFn, hkv, Option.join, hcompl, evalExpr_inListExpr_eq_cell, Bool.and_comm]
      rw [hhot_kept, hcold_kept]
      exact groupBy_split_key_perm keyFn P kept
  | .unionAll names a b => by
    simp only [skewAggSplit, evalQuery, evalSelect]
    exact List.Perm.append
      ((skewAggSplit_perm stats cfg db a).map _)
      ((skewAggSplit_perm stats cfg db b).map _)
  | .mk true _ _ _ _ _ _ _ => List.Perm.refl _
  | .mk false _ _ _ none _ _ _ => List.Perm.refl _
  | .mk false _ _ _ (some []) _ _ _ => List.Perm.refl _
  | .mk false _ _ _ (some (_ :: _)) (_ :: _) _ _ => List.Perm.refl _
  | .mk false _ _ _ (some (_ :: _)) [] (_ + 1) _ => List.Perm.refl _
  | .mk false _ _ _ (some (_ :: _)) [] 0 (some _) => List.Perm.refl _

theorem skewAggSplit_outputNames (stats : Statistics) (cfg : SkewThresholds := {}) :
    ∀ q : Query, (skewAggSplit stats cfg q).outputNames = q.outputNames
  | .mk false items froms filter (some (k :: ks)) [] 0 none => by
    unfold skewAggSplit
    cases findSkewedGroupKey stats cfg froms (k :: ks) 0 <;> rfl
  | .unionAll _ _ _ => rfl
  | .mk true _ _ _ _ _ _ _ => rfl
  | .mk false _ _ _ none _ _ _ => rfl
  | .mk false _ _ _ (some []) _ _ _ => rfl
  | .mk false _ _ _ (some (_ :: _)) (_ :: _) _ _ => rfl
  | .mk false _ _ _ (some (_ :: _)) [] (_ + 1) _ => rfl
  | .mk false _ _ _ (some (_ :: _)) [] 0 (some _) => rfl

/-! ## Combined Data-Driven Skew Rewriter (`skewRewriteQuery`) -/

/-- Apply all certified data-skew query rewrites guided by `Statistics`:
1. `nullSkewJoinFilter` (exact `IS NOT NULL` injection on NULL-skewed inner equi-join columns)
2. `skewAggSplit` (hot/cold `UNION ALL` split for skewed `GROUP BY` keys)
3. `skewJoinSplit` (hot/cold `UNION ALL` split for skewed inner equi-joins). -/
def skewRewriteQuery (stats : Statistics) (cfg : SkewThresholds := {}) (q : Query) : Query :=
  skewJoinSplit stats cfg (skewAggSplit stats cfg (nullSkewJoinFilter stats cfg q))

/-- **`skewRewriteQuery_perm`**: for EVERY database `db` and EVERY `Statistics`
document (even stale or adversarial), `skewRewriteQuery` preserves the exact
multiset of output rows. -/
theorem skewRewriteQuery_perm {α : Type} [Scalar α] [DecidableEq α]
    (stats : Statistics) (cfg : SkewThresholds := {}) (db : Tables α) (q : Query) :
    (evalQuery db (skewRewriteQuery stats cfg q)).Perm (evalQuery db q) := by
  unfold skewRewriteQuery
  have h1 := skewJoinSplit_perm stats cfg db (skewAggSplit stats cfg (nullSkewJoinFilter stats cfg q))
  have h2 := skewAggSplit_perm stats cfg db (nullSkewJoinFilter stats cfg q)
  rw [nullSkewJoinFilter_sound stats cfg db q] at h2
  exact List.Perm.trans h1 h2

theorem skewRewriteQuery_outputNames (stats : Statistics) (cfg : SkewThresholds := {}) (q : Query) :
    (skewRewriteQuery stats cfg q).outputNames = q.outputNames := by
  unfold skewRewriteQuery
  rw [skewJoinSplit_outputNames stats cfg, skewAggSplit_outputNames stats cfg,
    nullSkewJoinFilter_outputNames stats cfg]

end CypherLean.Sql
