import CypherLean.Proof.Frag

/-!
# Formally Verified Filtered Outer-Join to Inner-Join Conversion

Converts a `LEFT JOIN (is) ON on` to an inner join `is.map .item` with `on`
added to `WHERE` whenever:
1. `WHERE` contains a predicate `p` that rejects every null-padded row for
   positions `[pos, pos + is.length)` under three-valued logic
   (`rejectsNullAt lvl pos (pos + is.length) p = true`), and
2. `on` only references positions `< pos + is.length` at level `lvl`
   (`on.scoped lvl (pos + is.length) lvl = true`).

Notice that a predicate *inside* `on` is NOT in `WHERE`, so an optional match
whose only filter is inside the `OPTIONAL MATCH` pattern is untouched and still
preserves unmatched source rows. Only a downstream `WHERE` predicate that
rejects null-padded rows triggers the conversion.

Main theorems:
- `outerToInner_sound`: exact preservation of `evalQuery db` (rows,
  multiplicities, and order) on every database.
- `outerToInner_outputNames`: output column names are unchanged.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-- Syntactically detects expressions guaranteed to evaluate to `none` (SQL NULL)
whenever every position `p ∈ [lo, hi)` at level `lvl` is `nullRow`. -/
def isNullAt (lvl lo hi : Nat) : Expr → Bool
  | .col l p _ => l == lvl && decide (lo ≤ p) && decide (p < hi)
  | .arith _ a b => isNullAt lvl lo hi a || isNullAt lvl lo hi b
  | .cmp _ a b => isNullAt lvl lo hi a || isNullAt lvl lo hi b
  | .strPred _ a b => isNullAt lvl lo hi a || isNullAt lvl lo hi b
  | .abs a => isNullAt lvl lo hi a
  | .size a => isNullAt lvl lo hi a
  | .not a => isNullAt lvl lo hi a
  | _ => false

/-- Syntactically detects predicates guaranteed to evaluate to non-true (`false`
or `NULL`) whenever every position `p ∈ [lo, hi)` at level `lvl` is `nullRow`. -/
def rejectsNullAt (lvl lo hi : Nat) : Expr → Bool
  | .isNotNull a => isNullAt lvl lo hi a
  | .cmp _ a b => isNullAt lvl lo hi a || isNullAt lvl lo hi b
  | .strPred _ a b => isNullAt lvl lo hi a || isNullAt lvl lo hi b
  | .and a b => rejectsNullAt lvl lo hi a || rejectsNullAt lvl lo hi b
  | .or a b => rejectsNullAt lvl lo hi a && rejectsNullAt lvl lo hi b
  | _ => false

/-- Rewrite eligible `LEFT JOIN`s in `froms` to inner joins, collecting their
`ON` conditions into the returned extra filter list. -/
def rewriteLeftJoins (lvl pos : Nat) (filter : List Expr) :
    List From → List From × List Expr
  | [] => ([], [])
  | .item i :: rest =>
    let (fs', cs') := rewriteLeftJoins lvl (pos + 1) filter rest
    (.item i :: fs', cs')
  | .leftJoin is on :: rest =>
    let hi := pos + is.length
    let (fs', cs') := rewriteLeftJoins lvl hi filter rest
    if filter.any (rejectsNullAt lvl pos hi) && on.scoped lvl hi lvl then
      (is.map .item ++ fs', on :: cs')
    else
      (.leftJoin is on :: fs', cs')

/-- Apply filtered outer-join to inner-join conversion to a `Select`. -/
def outerToInnerSelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let (froms', extra) := rewriteLeftJoins lvl 0 filter froms
    .mk d items froms' (extra ++ filter) grp ord off lim
  | .unionAll names a b =>
    .unionAll names (outerToInnerSelect lvl a) (outerToInnerSelect lvl b)

/-- Top-level filtered outer-join to inner-join pass. -/
def outerToInner (q : Query) : Query :=
  outerToInnerSelect 0 q

theorem outerToInnerSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (outerToInnerSelect lvl q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem outerToInner_outputNames (q : Query) :
    (outerToInner q).outputNames = q.outputNames :=
  outerToInnerSelect_outputNames 0 q

/-! ## Semantic soundness proof -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

private def NullRange (lo hi : Nat) (lv : Level α) : Prop :=
  ∀ p, lo ≤ p → p < hi → lv[p]? = some nullRow

private theorem nullRange_append_right {lo hi : Nat} {lv ext : Level α}
    (h : NullRange lo hi lv) : NullRange lo hi (lv ++ ext) := by
  intro p hlo hhi
  have hlt : p < lv.length := by
    have := h p hlo hhi
    match Nat.lt_or_ge p lv.length with
    | .inl hlt => exact hlt
    | .inr hge => rw [List.getElem?_eq_none hge] at this; exact Option.noConfusion this
  rw [List.getElem?_append_left hlt]
  exact h p hlo hhi

private theorem nullRange_pad (lv : Level α) (is : List Item) :
    NullRange lv.length (lv.length + is.length) (lv ++ is.map fun _ => nullRow) := by
  intro p hlo hhi
  rw [List.getElem?_append_right hlo]
  have hlt : p - lv.length < (is.map fun _ => (nullRow : Row α)).length := by
    simp; omega
  rw [List.getElem?_eq_getElem hlt]
  simp

private theorem evalExpr_isNullAt (db : Tables α) (S : Stack α) (lv : Level α)
    (lo hi : Nat) (hnull : NullRange lo hi lv) :
    ∀ e : Expr, isNullAt S.length lo hi e = true →
      evalExpr db (S ++ [lv]) [] e = none
  | .col l p c, h => by
    simp only [isNullAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hlo⟩, hhi⟩ := h
    simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, hnull p hlo hhi, nullRow]
  | .arith op a b, h => by
    simp only [isNullAt, Bool.or_eq_true] at h
    simp only [evalExpr]
    rcases h with ha | hb
    · rw [evalExpr_isNullAt db S lv lo hi hnull a ha]; rfl
    · rw [evalExpr_isNullAt db S lv lo hi hnull b hb]
      cases evalExpr db (S ++ [lv]) [] a <;> rfl
  | .cmp op a b, h => by
    simp only [isNullAt, Bool.or_eq_true] at h
    simp only [evalExpr]
    rcases h with ha | hb
    · rw [evalExpr_isNullAt db S lv lo hi hnull a ha]; rfl
    · rw [evalExpr_isNullAt db S lv lo hi hnull b hb]
      cases evalExpr db (S ++ [lv]) [] a <;> rfl
  | .strPred op a b, h => by
    simp only [isNullAt, Bool.or_eq_true] at h
    simp only [evalExpr]
    rcases h with ha | hb
    · rw [evalExpr_isNullAt db S lv lo hi hnull a ha]; rfl
    · rw [evalExpr_isNullAt db S lv lo hi hnull b hb]
      cases evalExpr db (S ++ [lv]) [] a <;> rfl
  | .abs a, h => by
    simp only [isNullAt] at h
    rw [evalExpr, evalExpr_isNullAt db S lv lo hi hnull a h]; rfl
  | .size a, h => by
    simp only [isNullAt] at h
    rw [evalExpr, evalExpr_isNullAt db S lv lo hi hnull a h]; rfl
  | .not a, h => by
    simp only [isNullAt] at h
    rw [evalExpr, evalExpr_isNullAt db S lv lo hi hnull a h]; rfl
  | .lit _, h | .and _ _, h | .or _ _, h | .isNull _, h | .isNotNull _, h
  | .caseWhen _ _, h | .fn _ _, h | .countStar, h | .agg _ _, h
  | .exists _, h | .sub _, h | .array _, h => by simp [isNullAt] at h

private theorem isTrue_andCell_eq (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  simp only [andCell, isTrue, truthOf, boolCell]
  cases ha : a.bind Scalar.truth <;> cases hb : b.bind Scalar.truth
  · rfl
  · rename_i bb; cases bb <;> simp [and3, Scalar.truth_ofBool]
  · rename_i ba; cases ba <;> simp [and3, Scalar.truth_ofBool]
  · rename_i ba bb; cases ba <;> cases bb <;> simp [and3, Scalar.truth_ofBool]

private theorem isTrue_orCell_eq (a b : Option α) :
    isTrue (orCell a b) = (isTrue a || isTrue b) := by
  simp only [orCell, isTrue, truthOf, boolCell]
  cases ha : a.bind Scalar.truth <;> cases hb : b.bind Scalar.truth
  · rfl
  · rename_i bb; cases bb <;> simp [or3, Scalar.truth_ofBool]
  · rename_i ba; cases ba <;> simp [or3, Scalar.truth_ofBool]
  · rename_i ba bb; cases ba <;> cases bb <;> simp [or3, Scalar.truth_ofBool]

private theorem evalExpr_rejectsNullAt (db : Tables α) (S : Stack α) (lv : Level α)
    (lo hi : Nat) (hnull : NullRange lo hi lv) :
    ∀ e : Expr, rejectsNullAt S.length lo hi e = true →
      isTrue (evalExpr db (S ++ [lv]) [] e) = false
  | .isNotNull a, h => by
    simp only [rejectsNullAt] at h
    rw [evalExpr, evalExpr_isNullAt db S lv lo hi hnull a h]
    simp [isTrue_ofBool]
  | .cmp op a b, h => by
    simp only [rejectsNullAt, Bool.or_eq_true] at h
    simp only [evalExpr]
    rcases h with ha | hb
    · rw [evalExpr_isNullAt db S lv lo hi hnull a ha]; rfl
    · rw [evalExpr_isNullAt db S lv lo hi hnull b hb]
      cases evalExpr db (S ++ [lv]) [] a <;> rfl
  | .strPred op a b, h => by
    simp only [rejectsNullAt, Bool.or_eq_true] at h
    simp only [evalExpr]
    rcases h with ha | hb
    · rw [evalExpr_isNullAt db S lv lo hi hnull a ha]; rfl
    · rw [evalExpr_isNullAt db S lv lo hi hnull b hb]
      cases evalExpr db (S ++ [lv]) [] a <;> rfl
  | .and a b, h => by
    simp only [rejectsNullAt, Bool.or_eq_true] at h
    simp only [evalExpr, isTrue_andCell_eq]
    rcases h with ha | hb
    · rw [evalExpr_rejectsNullAt db S lv lo hi hnull a ha]; rfl
    · rw [evalExpr_rejectsNullAt db S lv lo hi hnull b hb, Bool.and_false]
  | .or a b, h => by
    simp only [rejectsNullAt, Bool.and_eq_true] at h
    simp only [evalExpr, isTrue_orCell_eq,
      evalExpr_rejectsNullAt db S lv lo hi hnull a h.1,
      evalExpr_rejectsNullAt db S lv lo hi hnull b h.2]
    rfl
  | .col _ _ _, h | .lit _, h | .arith _ _ _, h | .not _, h | .isNull _, h
  | .caseWhen _ _, h | .size _, h | .abs _, h | .fn _ _, h | .countStar, h
  | .agg _ _, h | .exists _, h | .sub _, h | .array _, h => by simp [rejectsNullAt] at h

private theorem holdsAll_rejectsNullAt (db : Tables α) (S : Stack α) (lv : Level α)
    (lo hi : Nat) (hnull : NullRange lo hi lv) :
    ∀ filter : List Expr, filter.any (rejectsNullAt S.length lo hi) = true →
      holdsAll db (S ++ [lv]) filter = false
  | [], h => by simp at h
  | c :: rest, h => by
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [holdsAll]
    rcases h with hc | hrest
    · rw [evalExpr_rejectsNullAt db S lv lo hi hnull c hc]; rfl
    · rw [holdsAll_rejectsNullAt db S lv lo hi hnull rest hrest, Bool.and_false]

private theorem evalFroms_map_item (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)),
      evalFroms db S (is.map From.item) acc = crossItems db S is acc
  | [], acc => rfl
  | i :: rest, acc => by
    simp only [List.map_cons, evalFroms, crossItems]
    exact evalFroms_map_item db S rest _

private theorem filter_flatMap_eq {p : β → Bool} {f : γ → List β} (xs : List γ) :
    (xs.flatMap f).filter p = xs.flatMap (fun x => (f x).filter p) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [List.flatMap_cons, List.filter_append, ih]

private theorem filter_eq_nil_of_all_false {p : β → Bool} :
    ∀ {xs : List β}, (∀ x ∈ xs, p x = false) → xs.filter p = []
  | [], _ => rfl
  | x :: rest, h => by
    simp only [List.filter_cons, h x (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]
    exact filter_eq_nil_of_all_false (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem rewriteLeftJoins_sound (db : Tables α) (S : Stack α) (filter : List Expr) :
    ∀ (froms : List From) (pos : Nat) (acc : List (Level α)),
      (∀ lv ∈ acc, lv.length = pos) →
      let (froms', extra) := rewriteLeftJoins S.length pos filter froms
      (evalFroms db S froms' acc).filter (fun lv => holdsAll db (S ++ [lv]) (extra ++ filter)) =
      (evalFroms db S froms acc).filter (fun lv => holdsAll db (S ++ [lv]) filter)
  | [], pos, acc, _ => by
    simp [rewriteLeftJoins, evalFroms]
  | .item i :: rest, pos, acc, hlen => by
    simp only [rewriteLeftJoins, evalFroms]
    have hlen' : ∀ lv ∈ acc.flatMap (fun lv => (evalItem db S lv i).map fun row => lv ++ [row]),
        lv.length = pos + 1 := by
      intro lv hlv
      obtain ⟨lv0, hlv0, hmem⟩ := List.mem_flatMap.mp hlv
      obtain ⟨row, _, rfl⟩ := List.mem_map.mp hmem
      simp [hlen lv0 hlv0]
    exact rewriteLeftJoins_sound db S filter rest (pos + 1) _ hlen'
  | .leftJoin is on :: rest, pos, acc, hlen => by
    dsimp only [rewriteLeftJoins]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hrej, hscoped⟩ := hcond
      dsimp only
      let rwRes := rewriteLeftJoins S.length (pos + is.length) filter rest
      have hih := rewriteLeftJoins_sound db S filter rest (pos + is.length)
      -- Compare both sides per input `lv ∈ acc`
      rw [evalFroms_append, evalFroms_map_item]
      rw [evalFroms_flatMap db S rwRes.1 (crossItems db S is acc)]
      rw [crossItems_flatMap db S is acc]
      rw [List.flatMap_assoc]
      rw [filter_flatMap_eq]
      -- RHS
      simp only [evalFroms]
      rw [evalFroms_flatMap db S rest]
      rw [List.flatMap_assoc]
      rw [filter_flatMap_eq]
      apply flatMap_congr'
      intro lv hlv
      have hlv_len : lv.length = pos := hlen lv hlv
      -- Apply IH to the single-element batch
      have hrec : ∀ (batch : List (Level α)),
          (∀ lv' ∈ batch, lv'.length = pos + is.length) →
          (evalFroms db S rwRes.1 batch).filter
            (fun lv'' => holdsAll db (S ++ [lv'']) ((on :: rwRes.2) ++ filter)) =
          ((evalFroms db S rest batch).filter (fun lv'' => holdsAll db (S ++ [lv'']) filter)).filter
            (fun lv'' => isTrue (evalExpr db (S ++ [lv'']) [] on)) := by
        intro batch hbatch
        have hstep := hih batch hbatch
        have hfilt_eq :
            (evalFroms db S rwRes.1 batch).filter
              (fun lv'' => holdsAll db (S ++ [lv'']) ((on :: rwRes.2) ++ filter)) =
            ((evalFroms db S rwRes.1 batch).filter
              (fun lv'' => holdsAll db (S ++ [lv'']) (rwRes.2 ++ filter))).filter
              (fun lv'' => isTrue (evalExpr db (S ++ [lv'']) [] on)) := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro lv'' _
          simp only [List.cons_append, holdsAll, Bool.and_comm]
        rw [hfilt_eq, hstep]
      have hcross_len : ∀ lv' ∈ crossItems db S is [lv], lv'.length = pos + is.length := by
        intro lv' hlv'
        obtain ⟨ext, rfl, hext⟩ := crossItems_prefix db S is lv lv' hlv'
        simp [hlv_len, hext]
      rw [← evalFroms_flatMap db S rwRes.1 (crossItems db S is [lv])]
      rw [hrec (crossItems db S is [lv]) hcross_len]
      -- Now both sides only use `rest` and `filter`!
      rw [evalFroms_flatMap db S rest (crossItems db S is [lv])]
      rw [filter_flatMap_eq, filter_flatMap_eq]
      let ms := (crossItems db S is [lv]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
      have hconst : ∀ lv' ∈ crossItems db S is [lv],
          ((evalFroms db S rest [lv']).filter (fun lv'' => holdsAll db (S ++ [lv'']) filter)).filter
            (fun lv'' => isTrue (evalExpr db (S ++ [lv'']) [] on)) =
          if isTrue (evalExpr db (S ++ [lv']) [] on) then
            (evalFroms db S rest [lv']).filter (fun lv'' => holdsAll db (S ++ [lv'']) filter)
          else [] := by
        intro lv' hlv'
        have hlv'_len : lv'.length = pos + is.length := hcross_len lv' hlv'
        have hgrow : ∀ lv'' ∈ evalFroms db S rest [lv'],
            isTrue (evalExpr db (S ++ [lv'']) [] on) = isTrue (evalExpr db (S ++ [lv']) [] on) := by
          intro lv'' hlv''
          obtain ⟨ext, rfl, _⟩ := evalFroms_prefix db S rest lv' lv'' hlv''
          rw [evalExpr_grow db S lv' ext (pos + is.length) (Nat.le_of_eq hlv'_len.symm) on hscoped]
        cases hon : isTrue (evalExpr db (S ++ [lv']) [] on)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply filter_eq_nil_of_all_false
          intro lv'' hlv''
          rw [hgrow lv'' (List.mem_filter.mp hlv'').1, hon]
        · simp only [↓reduceIte]
          apply List.filter_eq_self.mpr
          intro lv'' hlv''
          rw [hgrow lv'' (List.mem_filter.mp hlv'').1, hon]
      rw [flatMap_congr' hconst]
      -- Compare `flatMap (if p then f else [])` with `if ms.isEmpty then pad else ms`
      have hflat_if : ∀ (xs : List (Level α)) (p : Level α → Bool) (f : Level α → List (Level α)),
          xs.flatMap (fun x => if p x then f x else []) = (xs.filter p).flatMap f := by
        intro xs p f
        induction xs with
        | nil => rfl
        | cons x rest' ih' =>
          simp only [List.flatMap_cons, List.filter_cons]
          cases p x <;> simp [ih']
      rw [hflat_if]
      -- RHS: if ms.isEmpty then pad_result else ms.flatMap ...
      by_cases hemp : ms.isEmpty
      · have hms_nil : ms = [] := List.isEmpty_iff.mp hemp
        simp only [ms] at hemp hms_nil
        simp only [hemp, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hms_nil, List.flatMap_nil]
        symm
        apply filter_eq_nil_of_all_false
        intro lv'' hlv''
        obtain ⟨ext, rfl, _⟩ := evalFroms_prefix db S rest (lv ++ is.map fun _ => nullRow) lv'' hlv''
        have hnr : NullRange pos (pos + is.length) ((lv ++ is.map fun _ => nullRow) ++ ext) :=
          nullRange_append_right (hlv_len ▸ nullRange_pad lv is)
        exact holdsAll_rejectsNullAt db S _ pos (pos + is.length) hnr filter hrej
      · simp only [ms] at hemp
        simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        rw [filter_flatMap_eq]
    · -- Not rewritten: keep `.leftJoin is on`
      dsimp only
      simp only [evalFroms]
      have hlen' : ∀ lv' ∈ acc.flatMap (fun lv =>
          let ms := (crossItems db S is [lv]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms),
          lv'.length = pos + is.length := by
        intro lv' hlv'
        obtain ⟨lv, hlv, hmem⟩ := List.mem_flatMap.mp hlv'
        dsimp only at hmem
        split at hmem
        · simp only [List.mem_singleton] at hmem; subst hmem
          simp [hlen lv hlv]
        · obtain ⟨ext, rfl, hext⟩ := crossItems_prefix db S is lv lv' (List.mem_filter.mp hmem).1
          simp [hlen lv hlv, hext]
      exact rewriteLeftJoins_sound db S filter rest (pos + is.length) _ hlen'

private theorem evalSelect_kept_congr (db : Tables α) (S : Stack α)
    (d items froms₁ froms₂ filter₁ filter₂ grp ord off lim)
    (h : (evalFroms db S froms₁ [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter₁) =
         (evalFroms db S froms₂ [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter₂)) :
    evalSelect db S (.mk d items froms₁ filter₁ grp ord off lim) =
    evalSelect db S (.mk d items froms₂ filter₂ grp ord off lim) := by
  unfold evalSelect
  rw [h]

theorem outerToInnerSelect_sound (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (outerToInnerSelect S.length q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    have h := rewriteLeftJoins_sound db S filter froms 0 [[]] (fun lv hlv => by
      simp at hlv; subst hlv; rfl)
    dsimp only at h
    exact evalSelect_kept_congr db S d items _ froms _ filter grp ord off lim h
  | .unionAll names a b => by
    simp only [outerToInnerSelect, evalSelect,
      outerToInnerSelect_sound db S a, outerToInnerSelect_sound db S b]

/-- **`outerToInner_sound`**: converting filtered outer joins to inner joins
preserves `evalQuery db` (exact rows, multiplicities, and order) on every database. -/
theorem outerToInner_sound (db : Tables α) (q : Query) :
    evalQuery db (outerToInner q) = evalQuery db q :=
  outerToInnerSelect_sound db [] q

end Soundness

end CypherLean.Sql
