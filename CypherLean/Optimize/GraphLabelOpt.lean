import CypherLean.Mapping
import CypherLean.Sql.Traverse

/-!
# Graph Label & Collect-Distinct Optimizations (`graph.label-infer`, `graph.redundant-label-check`, `graph.collect-distinct`)

Three graph-aware SQL IR optimizations with machine-checked soundness proofs (zero `sorry`):

1. **`graph.label-infer` (`labelInferSimplify`)**:
   - Infers guaranteed fixed node labels on inner base-table positions from `Mapping.nodes`
     (both single-value `SubtypeSpec` discriminators and uniquely-mapped single-label node tables),
     together with explicit string-literal label equalities/inequalities and column-to-column
     equalities in `WHERE`.
   - Detects impossible/disjoint label intersections (`col = 'A' AND col = 'B'`, `col = 'A' AND col <> 'A'`,
     mismatched fixed-table label predicates, or cross-label equality `t1.label = t2.label` between
     disjoint node tables) and folds the `Select` to empty (`FROM [] WHERE FALSE`).
   - `labelInferSimplify_sound`: exact `evalQuery db` preservation under `ValidLabelDb m db`
     (and unconditionally when `m.nodes = []`).
   - `labelInferSimplify_outputNames`: output column names are unchanged.

2. **`graph.redundant-label-check` (`redundantLabelCheckElim`)**:
   - When an inner base table `t` in `Mapping` has a fixed single label `(col, val)` and
     `ValidLabelDb m db` holds, eliminates redundant `t.col = 'val'` (and `'val' = t.col`)
     predicates in `WHERE` (including inside top-level `AND` conjunctions).
   - `redundantLabelCheckElim_sound`: exact `evalQuery db` preservation under `ValidLabelDb m db`.
   - `redundantLabelCheckElim_outputNames`: output column names are unchanged.

3. **`graph.collect-distinct` (`collectDistinctSimplify`)**:
   - Neo4j `collectDistinctRewriter`: rewrites `COLLECT(DISTINCT e)` → `COLLECT(e)` whenever `e`
     is provably unique per row in the input scan:
     * single-table scan of a node table on its single-column primary key (`m.nodes`, under `ValidDb`),
     * single-table scan of an edge table on its single-column primary key (`m.edges`, under `ValidDb`), or
     * single-column `SELECT DISTINCT` derived table (unconditional).
   - `collectDistinctSimplify_sound`: exact `evalQuery db` preservation under `ValidDb m db`.
   - `collectDistinctSimplify_outputNames`: output column names are unchanged.
-/

namespace CypherLean

/-- Fixed label `(col, val)` guaranteed for every row of base table `tbl` according to `m`:
1. If `tbl` is uniquely mapped to a single `NodeMapping` `nm` with `nm.subtypes = some sub` and
   a single discriminator value `sub.values = [(_, val)]`, then `(sub.column, val)` is fixed.
2. If `tbl` is uniquely mapped to a single `NodeMapping` `nm` with `nm.subtypes = none`, then
   `("label", nm.label)` is fixed. -/
def fixedTableLabel (m : Mapping) (tbl : String) : Option (String × String) :=
  match m.nodes.filter (·.table == tbl) with
  | [nm] =>
    match nm.subtypes with
    | some sub =>
      match sub.values with
      | [(_, val)] => some (sub.column, val)
      | _ => none
    | none => some ("label", nm.label)
  | _ => none

/-- Semantic precondition for label-based optimizations: every row in a base table `tbl` that
has a fixed single label `(col, val)` in `m` satisfies `row col = Scalar.ofLit (.string val)`. -/
def ValidLabelDb {α : Type} [Scalar α] (m : Mapping) (db : Tables α) : Prop :=
  ∀ tbl col val, fixedTableLabel m tbl = some (col, val) →
    ∀ row ∈ db tbl, row col = Scalar.ofLit (.string val)

/-- `ValidLabelDb` holds vacuously when `m.nodes = []`. -/
theorem validLabelDb_of_nodes_nil {α : Type} [Scalar α] {m : Mapping} {db : Tables α}
    (h : m.nodes = []) : ValidLabelDb m db := by
  intro tbl col val hfix
  simp [fixedTableLabel, h] at hfix

end CypherLean

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Shared Helpers -/

/-- Collect `(position, tableName)` pairs for guaranteed inner base tables in a `FROM` list.
`LEFT JOIN` items are skipped because they may be NULL-extended. -/
def gloInnerTablePositions : List From → Nat → List (Nat × String)
  | [], _ => []
  | .item (.table tname) :: rest, pos => (pos, tname) :: gloInnerTablePositions rest (pos + 1)
  | .item _ :: rest, pos => gloInnerTablePositions rest (pos + 1)
  | .leftJoin items _ :: rest, pos => gloInnerTablePositions rest (pos + items.length)

/-- Infer `(pos, labelCol, labelVal)` for every guaranteed inner base table in `froms` whose
mapping in `m` has a fixed single label. -/
def gloInferTableLabels (m : Mapping) (froms : List From) : List (Nat × String × String) :=
  (gloInnerTablePositions froms 0).filterMap fun (pos, tbl) =>
    (fixedTableLabel m tbl).map fun (col, val) => (pos, col, val)

/-- Flatten top-level `Expr.and` conjunctions into a list of atomic conjuncts. -/
def gloFlattenAnd : Expr → List Expr
  | .and a b => gloFlattenAnd a ++ gloFlattenAnd b
  | e => [e]

section SharedProofs
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem glo_evalFroms_innerTablePositions (db : Tables α) (S : Stack α) :
    ∀ (froms : List From) (pos : Nat) (known : List (Nat × String)) (acc : List (Level α)),
      (∀ lv ∈ acc, lv.length = pos ∧ ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, lv[p]? = some r) →
      ∀ lv ∈ evalFroms db S froms acc,
        ∀ p t, (p, t) ∈ known ++ gloInnerTablePositions froms pos → ∃ r ∈ db t, lv[p]? = some r
  | [], _, _, _, hacc, lv, hlv => by
    intro p t hmem
    simp only [evalFroms] at hlv
    simp only [gloInnerTablePositions, List.append_nil] at hmem
    exact (hacc lv hlv).2 p t hmem
  | .item it :: rest, pos, known, acc, hacc, lv, hlv => by
    have hpreserve : ∀ lv' ∈ acc.flatMap (fun lv => (evalItem db S lv it).map (fun r => lv ++ [r])),
        lv'.length = pos + 1 ∧
        ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, lv'[p]? = some r := by
      intro lv' hlv'
      obtain ⟨lv0, hlv0, hmap⟩ := List.mem_flatMap.mp hlv'
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmap
      have ⟨hlen, hk⟩ := hacc lv0 hlv0
      refine ⟨by simp [hlen], fun p t hpt => ?_⟩
      obtain ⟨r0, hr0, hget⟩ := hk p t hpt
      have hlt : p < lv0.length := by
        cases hlt' : Nat.decLt p lv0.length with
        | isTrue h => exact h
        | isFalse h =>
          rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
          cases hget
      exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩
    cases it with
    | table tname =>
      simp only [evalFroms, evalItem, gloInnerTablePositions] at hlv ⊢
      have hnext : ∀ lv' ∈ acc.flatMap (fun lv => (db tname).map (fun r => lv ++ [r])),
          lv'.length = pos + 1 ∧
          ∀ p t, (p, t) ∈ known ++ [(pos, tname)] → ∃ r ∈ db t, lv'[p]? = some r := by
        intro lv' hlv'
        obtain ⟨lv0, hlv0, hmap⟩ := List.mem_flatMap.mp hlv'
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmap
        have ⟨hlen, hk⟩ := hacc lv0 hlv0
        refine ⟨by simp [hlen], fun p t hpt => ?_⟩
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hpt
        rcases hpt with hpt | ⟨rfl, rfl⟩
        · obtain ⟨r0, hr0, hget⟩ := hk p t hpt
          have hlt : p < lv0.length := by
            cases hlt' : Nat.decLt p lv0.length with
            | isTrue h => exact h
            | isFalse h =>
              rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
              cases hget
          exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩
        · exact ⟨r, hr, by simp [hlen]⟩
      have hrec := glo_evalFroms_innerTablePositions db S rest (pos + 1) (known ++ [(pos, tname)]) _ hnext lv hlv
      intro p t hmem
      apply hrec p t
      simpa [List.append_assoc] using hmem
    | _ =>
      simp only [evalFroms, gloInnerTablePositions] at hlv ⊢
      exact glo_evalFroms_innerTablePositions db S rest (pos + 1) known _ hpreserve lv hlv
  | .leftJoin items on :: rest, pos, known, acc, hacc, lv, hlv => by
    simp only [evalFroms, gloInnerTablePositions] at hlv ⊢
    have hcross : ∀ (its : List Item) (n : Nat) (a : List (Level α)),
        (∀ e ∈ a, e.length = n ∧ ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, e[p]? = some r) →
        ∀ e ∈ crossItems db S its a,
          e.length = n + its.length ∧ ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, e[p]? = some r := by
      intro its
      induction its with
      | nil =>
        intro n a ha e he
        simpa [crossItems] using ha e he
      | cons it its' ih =>
        intro n a ha e he
        simp only [crossItems] at he
        have hstep := ih (n + 1) _ (fun e' he' => by
          obtain ⟨e0, he0, hmap⟩ := List.mem_flatMap.mp he'
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmap
          have ⟨hlen0, hk0⟩ := ha e0 he0
          refine ⟨by simp [hlen0], fun p t hpt => ?_⟩
          obtain ⟨r0, hr0, hget⟩ := hk0 p t hpt
          have hlt : p < e0.length := by
            cases hlt' : Nat.decLt p e0.length with
            | isTrue h => exact h
            | isFalse h =>
              rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
              cases hget
          exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩) e he
        exact ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep.1, hstep.2⟩
    have hnext : ∀ lv' ∈ acc.flatMap (fun lv =>
        let ms := (crossItems db S items [lv]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] on)
        if ms.isEmpty then [lv ++ items.map fun _ => nullRow] else ms),
        lv'.length = pos + items.length ∧
        ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, lv'[p]? = some r := by
      intro lv' hlv'
      obtain ⟨lv0, hlv0, hbranch⟩ := List.mem_flatMap.mp hlv'
      have ⟨hlen, hk⟩ := hacc lv0 hlv0
      dsimp only at hbranch
      split at hbranch
      · simp only [List.mem_singleton] at hbranch
        subst hbranch
        refine ⟨by simp [hlen], fun p t hpt => ?_⟩
        obtain ⟨r0, hr0, hget⟩ := hk p t hpt
        have hlt : p < lv0.length := by
          cases hlt' : Nat.decLt p lv0.length with
          | isTrue h => exact h
          | isFalse h =>
            rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
            cases hget
        exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩
      · have hmem := (List.mem_filter.mp hbranch).1
        exact hcross items pos [lv0] (by intro e he; simp at he; subst he; exact ⟨hlen, hk⟩) lv' hmem
    exact glo_evalFroms_innerTablePositions db S rest (pos + items.length) known _ hnext lv hlv

private theorem glo_evalFroms_inferredLabels {m : Mapping} {db : Tables α}
    (hl : ValidLabelDb m db) (S : Stack α) (froms : List From)
    {lv : Level α} (hlv : lv ∈ evalFroms db S froms [[]])
    {pos : Nat} {col val : String}
    (hmem : (pos, col, val) ∈ gloInferTableLabels m froms) :
    lookupCol (S ++ [lv]) S.length pos col = Scalar.ofLit (.string val) := by
  simp only [gloInferTableLabels, List.mem_filterMap] at hmem
  obtain ⟨⟨p, tbl⟩, hpt, hmap⟩ := hmem
  cases hfix : fixedTableLabel m tbl with
  | none => rw [hfix] at hmap; cases hmap
  | some cv =>
    obtain ⟨c, v⟩ := cv
    rw [hfix] at hmap
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl, rfl⟩ := hmap
    have hinner := glo_evalFroms_innerTablePositions db S froms 0 [] [[]]
      (fun lv0 hlv0 => by simp at hlv0; subst hlv0; exact ⟨rfl, fun _ _ h => by cases h⟩) lv hlv
    obtain ⟨r, hr, hget⟩ := hinner pos tbl (by simpa using hpt)
    simp only [lookupCol, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, hget]
    exact hl tbl c v hfix r hr

private theorem glo_isTrue_andCell (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  unfold isTrue andCell truthOf boolCell
  cases ha : a.bind Scalar.truth with
  | none =>
    cases hb : b.bind Scalar.truth with
    | none => simp [and3]
    | some bv => cases bv <;> simp [and3, Scalar.truth_ofBool]
  | some av =>
    cases av <;> cases hb : b.bind Scalar.truth with
    | none => simp [and3, Scalar.truth_ofBool]
    | some bv => cases bv <;> simp [and3, Scalar.truth_ofBool]

private theorem glo_isTrue_flattenAnd (db : Tables α) (T : Stack α) :
    ∀ (e : Expr), isTrue (evalExpr db T [] e) = true →
      ∀ a ∈ gloFlattenAnd e, isTrue (evalExpr db T [] a) = true
  | .and x y, ht => by
    simp only [evalExpr, glo_isTrue_andCell, Bool.and_eq_true] at ht
    intro a ha
    simp only [gloFlattenAnd, List.mem_append] at ha
    rcases ha with hx | hy
    · exact glo_isTrue_flattenAnd db T x ht.1 a hx
    · exact glo_isTrue_flattenAnd db T y ht.2 a hy
  | .col .., ht | .lit _, ht | .cmp .., ht | .arith .., ht | .or .., ht | .not _, ht
  | .isNull _, ht | .isNotNull _, ht | .caseWhen .., ht | .size _, ht | .abs _, ht
  | .strPred .., ht | .fn .., ht | .countStar, ht | .agg .., ht
  | .exists _, ht | .sub _, ht | .array _, ht => by
    intro a ha
    simp only [gloFlattenAnd, List.mem_singleton] at ha
    subst ha
    exact ht

private theorem glo_holdsAll_flattenAnd (db : Tables α) (T : Stack α) (filter : List Expr)
    (hh : holdsAll db T filter = true) :
    ∀ a ∈ filter.flatMap gloFlattenAnd, isTrue (evalExpr db T [] a) = true := by
  intro a ha
  rw [holdsAll_all, List.all_eq_true] at hh
  obtain ⟨e, he, hae⟩ := List.mem_flatMap.mp ha
  exact glo_isTrue_flattenAnd db T e (hh e he) a hae

end SharedProofs

/-! ## Pass 1: `graph.label-infer` (`labelInferSimplify`) -/

/-- Extract explicit column-to-string-literal equalities `((lvl, pos, col), str)` from flattened
conjuncts. -/
def gloExtractStrEqs (atoms : List Expr) : List ((Nat × Nat × String) × String) :=
  atoms.filterMap fun
    | .cmp .eq (.col l p c) (.lit (.string s)) => some ((l, p, c), s)
    | .cmp .eq (.lit (.string s)) (.col l p c) => some ((l, p, c), s)
    | _ => none

/-- Extract explicit column-to-string-literal inequalities `((lvl, pos, col), str)` from flattened
conjuncts. -/
def gloExtractStrNes (atoms : List Expr) : List ((Nat × Nat × String) × String) :=
  atoms.filterMap fun
    | .cmp .ne (.col l p c) (.lit (.string s)) => some ((l, p, c), s)
    | .cmp .ne (.lit (.string s)) (.col l p c) => some ((l, p, c), s)
    | _ => none

/-- Extract explicit column-to-column equalities `((l1, p1, c1), (l2, p2, c2))` from flattened
conjuncts. -/
def gloExtractColEqs (atoms : List Expr) :
    List ((Nat × Nat × String) × (Nat × Nat × String)) :=
  atoms.filterMap fun
    | .cmp .eq (.col l₁ p₁ c₁) (.col l₂ p₂ c₂) => some ((l₁, p₁, c₁), (l₂, p₂, c₂))
    | _ => none

/-- Detect whether a set of guaranteed string-literal column bindings `known`, column-to-column
equalities `colEqs`, and column-to-string inequalities `strNes` is unsatisfiable:
1. Same column forced to two distinct string literals (`col = 'A' ∧ col = 'B'`, or fixed-label
   table with contradictory predicate `t.label = 'Other'`).
2. Column forced to `'A'` and also constrained `col ≠ 'A'`.
3. Cross-label equality `c1 = c2` where `c1` is forced to `'A'` and `c2` is forced to `'B'`
   with `'A' ≠ 'B'`. -/
def gloHasLabelContradiction
    (known : List ((Nat × Nat × String) × String))
    (colEqs : List ((Nat × Nat × String) × (Nat × Nat × String)))
    (strNes : List ((Nat × Nat × String) × String)) : Bool :=
  known.any (fun (k₁, v₁) => known.any fun (k₂, v₂) => k₁ == k₂ && v₁ != v₂) ||
  known.any (fun (k₁, v₁) => strNes.any fun (k₂, v₂) => k₁ == k₂ && v₁ == v₂) ||
  colEqs.any (fun (k₁, k₂) =>
    known.any fun (a, v₁) => a == k₁ &&
      known.any fun (b, v₂) => b == k₂ && v₁ != v₂)

/-- Apply label inference and contradiction folding to one `Select` at nesting depth `lvl`. -/
def gloLabelInferSelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let inferred := (gloInferTableLabels m froms).map fun (pos, col, val) => ((lvl, pos, col), val)
    let atoms := filter.flatMap gloFlattenAnd
    let known := inferred ++ gloExtractStrEqs atoms
    let colEqs := gloExtractColEqs atoms
    let strNes := gloExtractStrNes atoms
    if gloHasLabelContradiction known colEqs strNes then
      .mk d items [] [.lit (.bool false)] grp ord off lim
    else
      .mk d items froms filter grp ord off lim
  | q@(.unionAll ..) => q

/-- **`labelInferSimplify`** (`graph.label-infer`): bottom-up label inference and impossible
label-intersection folding across a query. -/
def labelInferSimplify (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (gloLabelInferSelect m) 0

private theorem gloLabelInferSelect_outputNames (m : Mapping) (lvl : Nat) :
    ∀ q : Select, (gloLabelInferSelect m lvl q).outputNames = q.outputNames
  | .mk .. => by
    simp only [gloLabelInferSelect]
    split <;> rfl
  | .unionAll .. => rfl

theorem labelInferSimplify_outputNames (m : Mapping) (q : Query) :
    (labelInferSimplify m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (gloLabelInferSelect_outputNames m) 0 q

section LabelInferSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem glo_ofLit_string_ne_false {v₁ v₂ : String} (hne : v₁ ≠ v₂)
    (heq : Scalar.ofLit (α := α) (.string v₁) = Scalar.ofLit (α := α) (.string v₂)) : False := by
  have hs := Scalar.ofLit_string_isSome (α := α) v₁
  cases h1 : Scalar.ofLit (α := α) (.string v₁) with
  | none => rw [h1] at hs; cases hs
  | some x =>
    rw [h1] at heq
    exact hne (Scalar.ofLit_string_inj v₁ v₂ x h1 heq.symm)

private theorem glo_known_holds {m : Mapping} {db : Tables α}
    (hl : ValidLabelDb m db) (S : Stack α) (froms : List From) (filter : List Expr)
    {lv : Level α} (hlv : lv ∈ evalFroms db S froms [[]])
    (hh : holdsAll db (S ++ [lv]) filter = true) :
    ∀ k v,
      (k, v) ∈ ((gloInferTableLabels m froms).map fun (pos, col, val) => ((S.length, pos, col), val)) ++
        gloExtractStrEqs (filter.flatMap gloFlattenAnd) →
      lookupCol (S ++ [lv]) k.1 k.2.1 k.2.2 = Scalar.ofLit (.string v) := by
  intro k v hmem
  rcases List.mem_append.mp hmem with hinf | hexp
  · obtain ⟨⟨pos, col, val⟩, hpos, hEq⟩ := List.mem_map.mp hinf
    cases hEq
    exact glo_evalFroms_inferredLabels hl S froms hlv hpos
  · simp only [gloExtractStrEqs, List.mem_filterMap] at hexp
    obtain ⟨a, ha, hfa⟩ := hexp
    have hta := glo_holdsAll_flattenAnd db (S ++ [lv]) filter hh a ha
    cases a with
    | cmp op e₁ e₂ =>
      cases op with
      | eq =>
        cases e₁ with
        | col l p c =>
          cases e₂ with
          | lit lit =>
            cases lit with
            | string s =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hfa
              obtain ⟨rfl, rfl⟩ := hfa
              simp only [evalExpr, isTrue_cmpCell_eq_iff] at hta
              obtain ⟨x, hx1, hx2⟩ := hta
              rw [hx1, hx2]
            | _ => cases hfa
          | _ => cases hfa
        | lit lit =>
          cases lit with
          | string s =>
            cases e₂ with
            | col l p c =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hfa
              obtain ⟨rfl, rfl⟩ := hfa
              simp only [evalExpr, isTrue_cmpCell_eq_iff] at hta
              obtain ⟨x, hx1, hx2⟩ := hta
              rw [hx2, hx1]
            | _ => cases hfa
          | _ => cases hfa
        | _ => cases hfa
      | _ => cases hfa
    | _ => cases hfa

private theorem glo_strNes_holds (db : Tables α) (T : Stack α) (filter : List Expr)
    (hh : holdsAll db T filter = true) :
    ∀ k v, (k, v) ∈ gloExtractStrNes (filter.flatMap gloFlattenAnd) →
      lookupCol T k.1 k.2.1 k.2.2 ≠ Scalar.ofLit (.string v) := by
  intro k v hmem heq
  simp only [gloExtractStrNes, List.mem_filterMap] at hmem
  obtain ⟨a, ha, hfa⟩ := hmem
  have hta := glo_holdsAll_flattenAnd db T filter hh a ha
  have hne_contra : ∀ (s : String) (l p : Nat) (c : String),
      lookupCol T l p c = Scalar.ofLit (.string s) →
      isTrue (cmpCell .ne (lookupCol T l p c) (Scalar.ofLit (.string s))) = true → False := by
    intro s l p c hcol ht
    rw [hcol] at ht
    have hs := Scalar.ofLit_string_isSome (α := α) s
    cases h1 : Scalar.ofLit (α := α) (.string s) with
    | none => rw [h1] at hs; cases hs
    | some x =>
      rw [h1] at ht
      simp [cmpCell, cmpVal, isTrue_ofBool] at ht
  have hne_contra_sym : ∀ (s : String) (l p : Nat) (c : String),
      lookupCol T l p c = Scalar.ofLit (.string s) →
      isTrue (cmpCell .ne (Scalar.ofLit (.string s)) (lookupCol T l p c)) = true → False := by
    intro s l p c hcol ht
    rw [hcol] at ht
    have hs := Scalar.ofLit_string_isSome (α := α) s
    cases h1 : Scalar.ofLit (α := α) (.string s) with
    | none => rw [h1] at hs; cases hs
    | some x =>
      rw [h1] at ht
      simp [cmpCell, cmpVal, isTrue_ofBool] at ht
  cases a with
  | cmp op e₁ e₂ =>
    cases op with
    | ne =>
      cases e₁ with
      | col l p c =>
        cases e₂ with
        | lit lit =>
          cases lit with
          | string s =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hfa
            obtain ⟨rfl, rfl⟩ := hfa
            exact hne_contra s l p c heq hta
          | _ => cases hfa
        | _ => cases hfa
      | lit lit =>
        cases lit with
        | string s =>
          cases e₂ with
          | col l p c =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hfa
            obtain ⟨rfl, rfl⟩ := hfa
            exact hne_contra_sym s l p c heq hta
          | _ => cases hfa
        | _ => cases hfa
      | _ => cases hfa
    | _ => cases hfa
  | _ => cases hfa

private theorem glo_colEqs_holds (db : Tables α) (T : Stack α) (filter : List Expr)
    (hh : holdsAll db T filter = true) :
    ∀ k₁ k₂, (k₁, k₂) ∈ gloExtractColEqs (filter.flatMap gloFlattenAnd) →
      lookupCol T k₁.1 k₁.2.1 k₁.2.2 = lookupCol T k₂.1 k₂.2.1 k₂.2.2 := by
  intro k₁ k₂ hmem
  simp only [gloExtractColEqs, List.mem_filterMap] at hmem
  obtain ⟨a, ha, hfa⟩ := hmem
  have hta := glo_holdsAll_flattenAnd db T filter hh a ha
  cases a with
  | cmp op e₁ e₂ =>
    cases op with
    | eq =>
      cases e₁ with
      | col l₁ p₁ c₁ =>
        cases e₂ with
        | col l₂ p₂ c₂ =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hfa
          obtain ⟨rfl, rfl⟩ := hfa
          simp only [evalExpr, isTrue_cmpCell_eq_iff] at hta
          obtain ⟨x, hx1, hx2⟩ := hta
          rw [hx1, hx2]
        | _ => cases hfa
      | _ => cases hfa
    | _ => cases hfa
  | _ => cases hfa

private theorem glo_contradiction_unsat {m : Mapping} {db : Tables α}
    (hl : ValidLabelDb m db) (S : Stack α) (froms : List From) (filter : List Expr)
    (hcontra : gloHasLabelContradiction
      (((gloInferTableLabels m froms).map fun (pos, col, val) => ((S.length, pos, col), val)) ++
        gloExtractStrEqs (filter.flatMap gloFlattenAnd))
      (gloExtractColEqs (filter.flatMap gloFlattenAnd))
      (gloExtractStrNes (filter.flatMap gloFlattenAnd)) = true)
    {lv : Level α} (hlv : lv ∈ evalFroms db S froms [[]]) :
    holdsAll db (S ++ [lv]) filter = false := by
  cases hh : holdsAll db (S ++ [lv]) filter with
  | false => rfl
  | true =>
    exfalso
    have hknown := glo_known_holds hl S froms filter hlv hh
    have hnes := glo_strNes_holds db (S ++ [lv]) filter hh
    have heqs := glo_colEqs_holds db (S ++ [lv]) filter hh
    simp only [gloHasLabelContradiction, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcontra
    rcases hcontra with (⟨⟨k₁, v₁⟩, hm₁, ⟨k₂, v₂⟩, hm₂, hk, hv⟩ |
        ⟨⟨k₁, v₁⟩, hm₁, ⟨k₂, v₂⟩, hm₂, hk, hv⟩) |
        ⟨⟨k₁, k₂⟩, hmeq, ⟨a, v₁⟩, hm₁, ha, ⟨b, v₂⟩, hm₂, hb, hv⟩
    · subst hk
      exact glo_ofLit_string_ne_false hv ((hknown k₁ v₁ hm₁).symm.trans (hknown k₁ v₂ hm₂))
    · subst hk; subst hv
      exact hnes k₁ v₁ hm₂ (hknown k₁ v₁ hm₁)
    · subst ha; subst hb
      have h1 := hknown a v₁ hm₁
      have h2 := hknown b v₂ hm₂
      have heq := heqs a b hmeq
      exact glo_ofLit_string_ne_false hv (h1.symm.trans (heq.trans h2))

theorem gloLabelInferSelect_sound {m : Mapping} {db : Tables α}
    (hl : ValidLabelDb m db) (S : Stack α) :
    ∀ q : Select, evalSelect db S (gloLabelInferSelect m S.length q) = evalSelect db S q
  | .unionAll _ _ _ => rfl
  | .mk d items froms filter grp ord off lim => by
    simp only [gloLabelInferSelect]
    split
    · rename_i hcontra
      refine evalSelect_mk_congr db S S d items items [] froms [.lit (.bool false)] filter grp grp ord off lim ?_ (fun _ => rfl) (fun _ => rfl)
      have hleft : (evalFroms db S [] [[]]).filter
          (fun cur => holdsAll db (S ++ [cur]) [.lit (.bool false)]) = [] := by
        simp [evalFroms, holdsAll, evalExpr, Scalar.ofLit_bool, isTrue_ofBool]
      have hright : (evalFroms db S froms [[]]).filter
          (fun cur => holdsAll db (S ++ [cur]) filter) = [] := by
        rw [List.filter_eq_nil_iff]
        intro lv hlv
        simp [glo_contradiction_unsat hl S froms filter hcontra hlv]
      rw [hleft, hright]
    · rfl

theorem labelInferSimplify_sound {m : Mapping} {db : Tables α}
    (hl : ValidLabelDb m db) (q : Query) :
    evalQuery db (labelInferSimplify m q) = evalQuery db q :=
  evalSelect_transformBottomUp
    (fun _ _ _ => rfl)
    (fun S s => gloLabelInferSelect_sound hl S s) [] q

end LabelInferSound

/-! ## Pass 2: `graph.redundant-label-check` (`redundantLabelCheckElim`) -/

/-- Whether `e` is a redundant equality predicate `t.col = 'val'` (or `'val' = t.col`) for an
inner base table position `(pos, col, val)` in `inferred` at query level `lvl`. -/
def gloIsRedundantLabelPred (inferred : List (Nat × String × String)) (lvl : Nat) : Expr → Bool
  | .cmp .eq (.col l p c) (.lit (.string v)) =>
    l == lvl && inferred.any fun (pos, col, val) => pos == p && col == c && val == v
  | .cmp .eq (.lit (.string v)) (.col l p c) =>
    l == lvl && inferred.any fun (pos, col, val) => pos == p && col == c && val == v
  | _ => false

/-- Eliminate redundant fixed-label predicates from a `WHERE` conjunct, descending through
top-level `Expr.and`. Returns `none` when the entire conjunct is tautologically true. -/
def gloElimRedundantLabelExpr (inferred : List (Nat × String × String)) (lvl : Nat) :
    Expr → Option Expr
  | .and a b =>
    match gloElimRedundantLabelExpr inferred lvl a, gloElimRedundantLabelExpr inferred lvl b with
    | none, none => none
    | none, some b' => some b'
    | some a', none => some a'
    | some a', some b' => some (.and a' b')
  | e => if gloIsRedundantLabelPred inferred lvl e then none else some e

/-- Apply redundant label-check elimination to one `Select` at nesting depth `lvl`. -/
def gloRedundantLabelSelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let inferred := gloInferTableLabels m froms
    if inferred.isEmpty then .mk d items froms filter grp ord off lim
    else
      let filter' := filter.filterMap (gloElimRedundantLabelExpr inferred lvl)
      .mk d items froms filter' grp ord off lim
  | q@(.unionAll ..) => q

/-- **`redundantLabelCheckElim`** (`graph.redundant-label-check`): bottom-up elimination of
redundant fixed-table label equality predicates in `WHERE`. -/
def redundantLabelCheckElim (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (gloRedundantLabelSelect m) 0

private theorem gloRedundantLabelSelect_outputNames (m : Mapping) (lvl : Nat) :
    ∀ q : Select, (gloRedundantLabelSelect m lvl q).outputNames = q.outputNames
  | .mk .. => by
    simp only [gloRedundantLabelSelect]
    split <;> rfl
  | .unionAll .. => rfl

theorem redundantLabelCheckElim_outputNames (m : Mapping) (q : Query) :
    (redundantLabelCheckElim m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (gloRedundantLabelSelect_outputNames m) 0 q

section RedundantLabelSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem glo_isRedundantLabelPred_true {m : Mapping} {db : Tables α}
    (hl : ValidLabelDb m db) (S : Stack α) (froms : List From)
    {lv : Level α} (hlv : lv ∈ evalFroms db S froms [[]])
    (e : Expr) (hred : gloIsRedundantLabelPred (gloInferTableLabels m froms) S.length e = true) :
    isTrue (evalExpr db (S ++ [lv]) [] e) = true := by
  have heq_true : ∀ (p : Nat) (c v : String),
      (p, c, v) ∈ gloInferTableLabels m froms →
      isTrue (cmpCell .eq (lookupCol (S ++ [lv]) S.length p c) (Scalar.ofLit (.string v))) = true := by
    intro p c v hmem
    rw [glo_evalFroms_inferredLabels hl S froms hlv hmem]
    have hs := Scalar.ofLit_string_isSome (α := α) v
    cases h1 : Scalar.ofLit (α := α) (.string v) with
    | none => rw [h1] at hs; cases hs
    | some x => simp [cmpCell, cmpVal, isTrue_ofBool]
  cases e with
  | cmp op a b =>
    cases op with
    | eq =>
      cases a with
      | col l p c =>
        cases b with
        | lit lit =>
          cases lit with
          | string v =>
            simp only [gloIsRedundantLabelPred, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hred
            obtain ⟨rfl, ⟨pos, col, val⟩, hmem, ⟨rfl, rfl⟩, rfl⟩ := hred
            exact heq_true pos col val hmem
          | _ => simp [gloIsRedundantLabelPred] at hred
        | _ => simp [gloIsRedundantLabelPred] at hred
      | lit lit =>
        cases lit with
        | string v =>
          cases b with
          | col l p c =>
            simp only [gloIsRedundantLabelPred, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hred
            obtain ⟨rfl, ⟨pos, col, val⟩, hmem, ⟨rfl, rfl⟩, rfl⟩ := hred
            simp only [evalExpr]
            rw [cmpCell_eq_comm]
            exact heq_true pos col val hmem
          | _ => simp [gloIsRedundantLabelPred] at hred
        | _ => simp [gloIsRedundantLabelPred] at hred
      | _ => simp [gloIsRedundantLabelPred] at hred
    | _ => simp [gloIsRedundantLabelPred] at hred
  | _ => simp [gloIsRedundantLabelPred] at hred

private theorem glo_elimRedundantLabelExpr_sound {m : Mapping} {db : Tables α}
    (hl : ValidLabelDb m db) (S : Stack α) (froms : List From)
    {lv : Level α} (hlv : lv ∈ evalFroms db S froms [[]]) :
    ∀ e : Expr,
      match gloElimRedundantLabelExpr (gloInferTableLabels m froms) S.length e with
      | none => isTrue (evalExpr db (S ++ [lv]) [] e) = true
      | some e' => isTrue (evalExpr db (S ++ [lv]) [] e') = isTrue (evalExpr db (S ++ [lv]) [] e)
  | .and a b => by
    have iha := glo_elimRedundantLabelExpr_sound hl S froms hlv a
    have ihb := glo_elimRedundantLabelExpr_sound hl S froms hlv b
    simp only [gloElimRedundantLabelExpr]
    cases ha : gloElimRedundantLabelExpr (gloInferTableLabels m froms) S.length a with
    | none =>
      rw [ha] at iha
      cases hb : gloElimRedundantLabelExpr (gloInferTableLabels m froms) S.length b with
      | none =>
        rw [hb] at ihb
        simp [evalExpr, glo_isTrue_andCell, iha, ihb]
      | some b' =>
        rw [hb] at ihb
        simp [evalExpr, glo_isTrue_andCell, iha, ihb]
    | some a' =>
      rw [ha] at iha
      cases hb : gloElimRedundantLabelExpr (gloInferTableLabels m froms) S.length b with
      | none =>
        rw [hb] at ihb
        simp [evalExpr, glo_isTrue_andCell, iha, ihb]
      | some b' =>
        rw [hb] at ihb
        simp [evalExpr, glo_isTrue_andCell, iha, ihb]
  | .col .. | .lit _ | .cmp .. | .arith .. | .or .. | .not _ | .isNull _ | .isNotNull _
  | .caseWhen .. | .size _ | .abs _ | .strPred .. | .fn .. | .countStar | .agg ..
  | .exists _ | .sub _ | .array _ => by
    simp only [gloElimRedundantLabelExpr]
    cases hred : gloIsRedundantLabelPred (gloInferTableLabels m froms) S.length _ with
    | true => exact glo_isRedundantLabelPred_true hl S froms hlv _ hred
    | false => rfl

private theorem glo_holdsAll_filterMap_elim {m : Mapping} {db : Tables α}
    (hl : ValidLabelDb m db) (S : Stack α) (froms : List From)
    {lv : Level α} (hlv : lv ∈ evalFroms db S froms [[]]) :
    ∀ filter : List Expr,
      holdsAll db (S ++ [lv])
        (filter.filterMap (gloElimRedundantLabelExpr (gloInferTableLabels m froms) S.length)) =
      holdsAll db (S ++ [lv]) filter
  | [] => rfl
  | e :: rest => by
    have ih := glo_holdsAll_filterMap_elim hl S froms hlv rest
    have he := glo_elimRedundantLabelExpr_sound hl S froms hlv e
    simp only [List.filterMap_cons, holdsAll]
    cases h : gloElimRedundantLabelExpr (gloInferTableLabels m froms) S.length e with
    | none =>
      rw [h] at he
      simp [he, ih]
    | some e' =>
      rw [h] at he
      simp [holdsAll, he, ih]

theorem gloRedundantLabelSelect_sound {m : Mapping} {db : Tables α}
    (hl : ValidLabelDb m db) (S : Stack α) :
    ∀ q : Select, evalSelect db S (gloRedundantLabelSelect m S.length q) = evalSelect db S q
  | .unionAll _ _ _ => rfl
  | .mk d items froms filter grp ord off lim => by
    simp only [gloRedundantLabelSelect]
    split
    · rfl
    · refine evalSelect_mk_congr db S S d items items froms froms _ filter grp grp ord off lim
        ?_ (fun _ => rfl) (fun _ => rfl)
      exact List.filter_congr fun lv hlv => glo_holdsAll_filterMap_elim hl S froms hlv filter

theorem redundantLabelCheckElim_sound {m : Mapping} {db : Tables α}
    (hl : ValidLabelDb m db) (q : Query) :
    evalQuery db (redundantLabelCheckElim m q) = evalQuery db q :=
  evalSelect_transformBottomUp
    (fun _ _ _ => rfl)
    (fun S s => gloRedundantLabelSelect_sound hl S s) [] q

end RedundantLabelSound

/-! ## Pass 3: `graph.collect-distinct` (`collectDistinctSimplify`) -/

/-- Check whether column `col` at position `0` of `froms` is provably unique across every row
produced by `froms`:
1. Single base node table scan on its single-column primary key (`m.nodes`, under `ValidDb`).
2. Single base edge table scan on its single-column primary key (`m.edges`, under `ValidDb`).
3. Single-column `SELECT DISTINCT` derived table (unconditional). -/
def gloIsUniqueSingleCol (m : Mapping) (froms : List From) (col : String) : Bool :=
  match froms with
  | [.item (.table tbl)] =>
    m.nodes.any (fun nm => nm.table == tbl && nm.key == [col]) ||
    m.edges.any (fun em => em.table == tbl && em.id == [col])
  | [.item (.derived (.mk true [(_, alias)] _ _ _ _ _ _))] =>
    alias == col
  | _ => false

/-- Local reduction step for `.agg fn e'` when `e'` has already been rewritten. -/
def gloReduceCollectDistinctAgg (m : Mapping) (froms : List From) (lvl : Nat)
    (fn : AggFn) (e' : Expr) : Expr :=
  match fn, e' with
  | .collectDistinct, .col l p c =>
    if l == lvl && p == 0 && gloIsUniqueSingleCol m froms c then .agg .collect e'
    else .agg .collectDistinct e'
  | _, _ => .agg fn e'

mutual
/-- Rewrite `COLLECT(DISTINCT e)` → `COLLECT(e)` inside an expression at query level `lvl`
whenever `e` is provably unique over `froms` (leaving subqueries to `transformBottomUp`). -/
def gloCollectDistinctExpr (m : Mapping) (froms : List From) (lvl : Nat) : Expr → Expr
  | .agg fn e =>
    gloReduceCollectDistinctAgg m froms lvl fn (gloCollectDistinctExpr m froms lvl e)
  | .cmp op a b => .cmp op (gloCollectDistinctExpr m froms lvl a) (gloCollectDistinctExpr m froms lvl b)
  | .arith op a b => .arith op (gloCollectDistinctExpr m froms lvl a) (gloCollectDistinctExpr m froms lvl b)
  | .and a b => .and (gloCollectDistinctExpr m froms lvl a) (gloCollectDistinctExpr m froms lvl b)
  | .or a b => .or (gloCollectDistinctExpr m froms lvl a) (gloCollectDistinctExpr m froms lvl b)
  | .not a => .not (gloCollectDistinctExpr m froms lvl a)
  | .isNull a => .isNull (gloCollectDistinctExpr m froms lvl a)
  | .isNotNull a => .isNotNull (gloCollectDistinctExpr m froms lvl a)
  | .caseWhen arms d =>
    .caseWhen (gloCollectDistinctArms m froms lvl arms) (gloCollectDistinctExpr m froms lvl d)
  | .size a => .size (gloCollectDistinctExpr m froms lvl a)
  | .abs a => .abs (gloCollectDistinctExpr m froms lvl a)
  | .strPred op a b =>
    .strPred op (gloCollectDistinctExpr m froms lvl a) (gloCollectDistinctExpr m froms lvl b)
  | .fn name xs => .fn name (gloCollectDistinctExprs m froms lvl xs)
  | .array xs => .array (gloCollectDistinctExprs m froms lvl xs)
  | e@(.col ..) | e@(.lit _) | e@.countStar | e@(.exists _) | e@(.sub _) => e

def gloCollectDistinctExprs (m : Mapping) (froms : List From) (lvl : Nat) : List Expr → List Expr
  | [] => []
  | e :: es => gloCollectDistinctExpr m froms lvl e :: gloCollectDistinctExprs m froms lvl es

def gloCollectDistinctArms (m : Mapping) (froms : List From) (lvl : Nat) :
    List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
    (gloCollectDistinctExpr m froms lvl c, gloCollectDistinctExpr m froms lvl v) ::
      gloCollectDistinctArms m froms lvl rest
end

/-- Apply `COLLECT(DISTINCT e) → COLLECT(e)` simplification to one `Select`. -/
def gloCollectDistinctSelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let items' := items.map fun (e, n) => (gloCollectDistinctExpr m froms lvl e, n)
    .mk d items' froms filter grp ord off lim
  | q@(.unionAll ..) => q

/-- **`collectDistinctSimplify`** (`graph.collect-distinct`): bottom-up elimination of redundant
`DISTINCT` inside `COLLECT(DISTINCT ...)` aggregates. -/
def collectDistinctSimplify (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (gloCollectDistinctSelect m) 0

private theorem gloCollectDistinctSelect_outputNames (m : Mapping) (lvl : Nat) :
    ∀ q : Select, (gloCollectDistinctSelect m lvl q).outputNames = q.outputNames
  | .mk .. => by simp [gloCollectDistinctSelect, Select.outputNames, List.map_map]
  | .unionAll .. => rfl

theorem collectDistinctSimplify_outputNames (m : Mapping) (q : Query) :
    (collectDistinctSimplify m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (gloCollectDistinctSelect_outputNames m) 0 q

section CollectDistinctSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem glo_uniqueBy_id_of_nodup :
    ∀ {xs : List α}, xs.Nodup → uniqueBy id xs = xs
  | [], _ => rfl
  | x :: xs, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [uniqueBy]
    have hnot : (xs.any fun y => decide (id y = id x)) = false := by
      cases h : xs.any (fun y => decide (id y = id x)) with
      | false => rfl
      | true =>
        simp only [List.any_eq_true, id, decide_eq_true_eq] at h
        obtain ⟨y, hy, rfl⟩ := h
        exact absurd hy hnd.1
    rw [hnot]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg (x :: ·) (glo_uniqueBy_id_of_nodup hnd.2)

private theorem glo_nodup_filterMap_id_of_pairwise {β : Type}
    (xs : List β) (f : β → Option α)
    (hpair : xs.Pairwise fun a b => f a ≠ f b) :
    ((xs.map f).filterMap id).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpair
    simp only [List.map_cons, List.filterMap_cons, id]
    cases hfx : f x with
    | none => exact ih hpair.2
    | some v =>
      rw [List.nodup_cons]
      refine ⟨?_, ih hpair.2⟩
      intro hmem
      simp only [List.mem_filterMap, List.mem_map, id] at hmem
      obtain ⟨_, ⟨y, hy, rfl⟩, hfy⟩ := hmem
      exact hpair.1 y hy (by rw [hfx, hfy])

private theorem glo_pairwise_groupBy {β κ : Type} [DecidableEq κ] {R : β → β → Prop}
    (key : β → κ) (xs : List β) (hpair : xs.Pairwise R) :
    ∀ g ∈ groupBy key xs, g.Pairwise R := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n → xs.Pairwise R →
      ∀ g ∈ groupBy key xs, g.Pairwise R := by
    intro n; induction n with
    | zero =>
      intro xs hl _ g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl hp g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons x rest =>
        rw [List.pairwise_cons] at hp
        simp only [groupBy, List.mem_cons] at hg
        rcases hg with rfl | hr
        · rw [List.pairwise_cons]
          exact ⟨fun y hy => hp.1 y (List.mem_filter.mp hy).1, hp.2.filter _⟩
        · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))
            (hp.2.filter _) g hr
  exact aux xs.length xs (Nat.le_refl _) hpair

private theorem glo_insertBy_perm {γ : Type} (lt : γ → γ → Bool) (x : γ) :
    ∀ ys : List γ, List.Perm (insertBy lt x ys) (x :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
    simp only [insertBy]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y (glo_insertBy_perm lt x ys)).trans (List.Perm.swap x y ys)

private theorem glo_foldl_insertBy_perm {γ : Type} (lt : γ → γ → Bool) :
    ∀ (xs acc : List γ), List.Perm (xs.foldl (fun a x => insertBy lt x a) acc) (xs ++ acc)
  | [], acc => List.Perm.refl _
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.cons_append]
    have ih := glo_foldl_insertBy_perm lt xs (insertBy lt x acc)
    have h1 := List.Perm.append_left xs (glo_insertBy_perm lt x acc)
    exact ih.trans (h1.trans List.perm_middle)

private theorem glo_sortBy_perm {γ : Type} (lt : γ → γ → Bool) (xs : List γ) :
    List.Perm (sortBy lt xs) xs := by
  simpa [sortBy] using glo_foldl_insertBy_perm lt xs []

private theorem glo_nodup_window {γ : Type} (off : Nat) (lim : Option Nat) {xs : List γ}
    (hnd : xs.Nodup) : (window off lim xs).Nodup := by
  unfold window
  cases lim with
  | none => exact hnd.drop
  | some _ => exact hnd.drop.take

private theorem glo_mem_window {γ : Type} (off : Nat) (lim : Option Nat) {xs : List γ} {x : γ}
    (hx : x ∈ window off lim xs) : x ∈ xs := by
  unfold window at hx
  cases lim with
  | none => exact List.mem_of_mem_drop hx
  | some n => exact List.mem_of_mem_drop (List.mem_of_mem_take hx)

private theorem glo_pairwise_froms_of_unique {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (S : Stack α) (froms : List From) (c : String)
    (hu : gloIsUniqueSingleCol m froms c = true) :
    (evalFroms db S froms [[]]).Pairwise fun lv₁ lv₂ =>
      lookupCol (S ++ [lv₁]) S.length 0 c ≠ lookupCol (S ++ [lv₂]) S.length 0 c := by
  cases froms with
  | nil => simp [gloIsUniqueSingleCol] at hu
  | cons f rest =>
    cases rest with
    | cons _ _ => simp [gloIsUniqueSingleCol] at hu
    | nil =>
      cases f with
      | leftJoin _ _ => simp [gloIsUniqueSingleCol] at hu
      | item it =>
        cases it with
        | table tbl =>
          simp only [gloIsUniqueSingleCol, Bool.or_eq_true, List.any_eq_true,
            Bool.and_eq_true, beq_iff_eq] at hu
          have hpw_db : (db tbl).Pairwise fun r s => r c ≠ s c := by
            rcases hu with ⟨nm, hnm, rfl, hkey⟩ | ⟨em, hem, rfl, hid⟩
            · have hpw := (hv.1 nm hnm).2
              rw [hkey] at hpw
              exact hpw.imp fun h hEq => h (by simp [hEq])
            · have hpw := (hv.2 em hem).2.1
              rw [hid] at hpw
              exact hpw.imp fun h hEq => h (by simp [hEq])
          simp only [evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.nil_append, List.pairwise_map]
          exact hpw_db.imp fun h hEq => h (by
            simpa [lookupCol, List.getElem?_append_right (Nat.le_refl _)] using hEq)
        | derived q =>
          cases q with
          | unionAll _ _ _ => simp [gloIsUniqueSingleCol] at hu
          | mk dis its qfroms qfilt qgrp qord qoff qlim =>
            cases dis with
            | false => simp [gloIsUniqueSingleCol] at hu
            | true =>
              cases its with
              | nil => simp [gloIsUniqueSingleCol] at hu
              | cons it0 restIts =>
                cases restIts with
                | cons _ _ => simp [gloIsUniqueSingleCol] at hu
                | nil =>
                  obtain ⟨e0, alias⟩ := it0
                  simp only [gloIsUniqueSingleCol, beq_iff_eq] at hu
                  subst hu
                  let rows := evalSelect db S (.mk true [(e0, alias)] qfroms qfilt qgrp qord qoff qlim)
                  have hnd_rows : rows.Nodup := by
                    dsimp only [rows]
                    unfold evalSelect
                    dsimp only
                    apply glo_nodup_window
                    exact ((glo_sortBy_perm _ _).nodup_iff).mpr (uniqueBy_id_nodup _)
                  have hshape : ∀ r ∈ rows, ∃ v, r = [(alias, v)] := by
                    intro r hr
                    dsimp only [rows] at hr
                    unfold evalSelect at hr
                    dsimp only at hr
                    have hr1 := glo_mem_window qoff qlim hr
                    have hr2 := mem_sortBy.mp hr1
                    have hr3 := mem_uniqueBy_id.mp hr2
                    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr3
                    exact ⟨evalExpr db (S ++ [p.1]) p.2 e0, rfl⟩
                  have hpw_rows : rows.Pairwise fun r₁ r₂ =>
                      lookupCell r₁ alias ≠ lookupCell r₂ alias := by
                    have haux : ∀ (ls : List (OutRow α)), ls.Nodup →
                        (∀ r ∈ ls, ∃ v, r = [(alias, v)]) →
                        ls.Pairwise fun r₁ r₂ => lookupCell r₁ alias ≠ lookupCell r₂ alias := by
                      intro ls
                      induction ls with
                      | nil => intro _ _; exact .nil
                      | cons r rs ih =>
                        intro hnd hs
                        rw [List.nodup_cons] at hnd
                        rw [List.pairwise_cons]
                        refine ⟨fun r' hr' heq => ?_,
                          ih hnd.2 (fun x hx => hs x (List.mem_cons_of_mem _ hx))⟩
                        obtain ⟨v₁, rfl⟩ := hs r List.mem_cons_self
                        obtain ⟨v₂, rfl⟩ := hs r' (List.mem_cons_of_mem _ hr')
                        simp only [lookupCell, List.find?_cons, beq_self_eq_true] at heq
                        subst heq
                        exact hnd.1 hr'
                    exact haux rows hnd_rows hshape
                  simp only [evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil,
                    List.append_nil, List.nil_append, List.map_map, List.pairwise_map]
                  exact hpw_rows.imp fun h hEq => h (by
                    simpa [lookupCol, List.getElem?_append_right (Nat.le_refl _)] using hEq)
        | _ => simp [gloIsUniqueSingleCol] at hu

mutual
private theorem glo_evalExpr_collectDistinct (m : Mapping) (froms : List From)
    (db : Tables α) (S : Stack α) (cur : Level α) (grp : List (Level α))
    (hgrp : ∀ c, gloIsUniqueSingleCol m froms c = true →
      grp.Pairwise fun lv₁ lv₂ =>
        lookupCol (S ++ [lv₁]) S.length 0 c ≠ lookupCol (S ++ [lv₂]) S.length 0 c) :
    ∀ e : Expr,
      evalExpr db (S ++ [cur]) grp (gloCollectDistinctExpr m froms S.length e) =
      evalExpr db (S ++ [cur]) grp e
  | .col .. | .lit _ | .countStar | .exists _ | .sub _ => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp only [gloCollectDistinctExpr, evalExpr,
      glo_evalExpr_collectDistinct m froms db S cur grp hgrp a,
      glo_evalExpr_collectDistinct m froms db S cur grp hgrp b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => by
    simp only [gloCollectDistinctExpr, evalExpr,
      glo_evalExpr_collectDistinct m froms db S cur grp hgrp a]
  | .caseWhen arms d => by
    simp only [gloCollectDistinctExpr, evalExpr,
      glo_evalArms_collectDistinct m froms db S cur grp hgrp arms,
      glo_evalExpr_collectDistinct m froms db S cur grp hgrp d]
  | .array xs | .fn _ xs => by
    simp only [gloCollectDistinctExpr, evalExpr,
      glo_evalValues_collectDistinct m froms db S cur grp hgrp xs]
  | .agg fn a => by
    simp only [gloCollectDistinctExpr]
    have hdrop : (S ++ [cur]).dropLast = S := List.dropLast_concat
    have harg : ∀ lv ∈ grp,
        evalExpr db (S ++ [lv]) [] (gloCollectDistinctExpr m froms S.length a) =
        evalExpr db (S ++ [lv]) [] a := fun lv _ =>
      glo_evalExpr_collectDistinct m froms db S lv [] (fun _ _ => .nil) a
    have hcells : (grp.map fun lv =>
          evalExpr db ((S ++ [cur]).dropLast ++ [lv]) [] (gloCollectDistinctExpr m froms S.length a)) =
        (grp.map fun lv => evalExpr db ((S ++ [cur]).dropLast ++ [lv]) [] a) := by
      rw [hdrop]
      exact List.map_congr_left harg
    cases fn with
    | collectDistinct =>
      generalize ha' : gloCollectDistinctExpr m froms S.length a = e'
      rw [ha'] at hcells
      cases e' with
      | col l p c =>
        simp only [gloReduceCollectDistinctAgg]
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨rfl, rfl⟩, hu⟩ := hcond
          rw [evalExpr, evalExpr, hcells]
          have hcells_col : (grp.map fun lv => evalExpr db ((S ++ [cur]).dropLast ++ [lv]) [] a) =
              (grp.map fun lv => lookupCol (S ++ [lv]) S.length 0 c) := by
            rw [hdrop]
            apply List.map_congr_left; intro lv hlv
            have h1 := harg lv hlv
            rw [ha'] at h1
            exact h1.symm
          rw [hcells_col]
          simp only [aggCells]
          have hnd := glo_nodup_filterMap_id_of_pairwise grp
            (fun lv => lookupCol (S ++ [lv]) S.length 0 c) (hgrp c hu)
          rw [glo_uniqueBy_id_of_nodup hnd]
        · rw [evalExpr, evalExpr, hcells]
      | _ =>
        simp only [gloReduceCollectDistinctAgg]
        rw [evalExpr, evalExpr, hcells]
    | countStar | count | countDistinct | sum | avg | min | max | collect | collectList =>
      simp only [gloReduceCollectDistinctAgg, evalExpr, hcells]

private theorem glo_evalValues_collectDistinct (m : Mapping) (froms : List From)
    (db : Tables α) (S : Stack α) (cur : Level α) (grp : List (Level α))
    (hgrp : ∀ c, gloIsUniqueSingleCol m froms c = true →
      grp.Pairwise fun lv₁ lv₂ =>
        lookupCol (S ++ [lv₁]) S.length 0 c ≠ lookupCol (S ++ [lv₂]) S.length 0 c) :
    ∀ xs : List Expr,
      evalValues db (S ++ [cur]) grp (gloCollectDistinctExprs m froms S.length xs) =
      evalValues db (S ++ [cur]) grp xs
  | [] => rfl
  | e :: rest => by
    simp only [gloCollectDistinctExprs, evalValues,
      glo_evalExpr_collectDistinct m froms db S cur grp hgrp e,
      glo_evalValues_collectDistinct m froms db S cur grp hgrp rest]

private theorem glo_evalArms_collectDistinct (m : Mapping) (froms : List From)
    (db : Tables α) (S : Stack α) (cur : Level α) (grp : List (Level α))
    (hgrp : ∀ c, gloIsUniqueSingleCol m froms c = true →
      grp.Pairwise fun lv₁ lv₂ =>
        lookupCol (S ++ [lv₁]) S.length 0 c ≠ lookupCol (S ++ [lv₂]) S.length 0 c) :
    ∀ arms : List (Expr × Expr),
      evalArms db (S ++ [cur]) grp (gloCollectDistinctArms m froms S.length arms) =
      evalArms db (S ++ [cur]) grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [gloCollectDistinctArms, evalArms,
      glo_evalExpr_collectDistinct m froms db S cur grp hgrp c,
      glo_evalExpr_collectDistinct m froms db S cur grp hgrp v,
      glo_evalArms_collectDistinct m froms db S cur grp hgrp rest]
end

private theorem glo_evalItems_collectDistinct (m : Mapping) (froms : List From)
    (db : Tables α) (S : Stack α) (cur : Level α) (grp : List (Level α))
    (hgrp : ∀ c, gloIsUniqueSingleCol m froms c = true →
      grp.Pairwise fun lv₁ lv₂ =>
        lookupCol (S ++ [lv₁]) S.length 0 c ≠ lookupCol (S ++ [lv₂]) S.length 0 c) :
    ∀ items : List (Expr × String),
      evalItems db (S ++ [cur]) grp
        (items.map fun (e, n) => (gloCollectDistinctExpr m froms S.length e, n)) =
      evalItems db (S ++ [cur]) grp items
  | [] => rfl
  | (e, n) :: rest => by
    simp only [List.map_cons, evalItems,
      glo_evalExpr_collectDistinct m froms db S cur grp hgrp e,
      glo_evalItems_collectDistinct m froms db S cur grp hgrp rest]

theorem gloCollectDistinctSelect_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (S : Stack α) :
    ∀ q : Select, evalSelect db S (gloCollectDistinctSelect m S.length q) = evalSelect db S q
  | .unionAll _ _ _ => rfl
  | .mk d items froms filter grp ord off lim => by
    simp only [gloCollectDistinctSelect]
    unfold evalSelect
    apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
    apply List.map_congr_left
    intro p hp
    apply glo_evalItems_collectDistinct m froms db S p.1 p.2
    intro c hu
    have hpw_kept : ((evalFroms db S froms [[]]).filter
        (fun lv => holdsAll db (S ++ [lv]) filter)).Pairwise
        fun lv₁ lv₂ => lookupCol (S ++ [lv₁]) S.length 0 c ≠ lookupCol (S ++ [lv₂]) S.length 0 c :=
      (glo_pairwise_froms_of_unique hv S froms c hu).filter _
    cases grp with
    | none =>
      simp only [List.mem_map] at hp
      obtain ⟨lv, _, rfl⟩ := hp
      exact List.pairwise_singleton _ _
    | some ks =>
      cases ks with
      | nil =>
        simp only [List.mem_singleton] at hp
        subst hp
        exact hpw_kept
      | cons k ks' =>
        simp only [List.mem_map] at hp
        obtain ⟨g, hg, rfl⟩ := hp
        exact glo_pairwise_groupBy _ _ hpw_kept g hg

theorem collectDistinctSimplify_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (q : Query) :
    evalQuery db (collectDistinctSimplify m q) = evalQuery db q :=
  evalSelect_transformBottomUp
    (fun _ _ _ => rfl)
    (fun S s => gloCollectDistinctSelect_sound hv S s) [] q

end CollectDistinctSound

end CypherLean.Sql
