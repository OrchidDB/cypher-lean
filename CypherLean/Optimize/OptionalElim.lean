import CypherLean.Proof.Frag

/-!
# Formally Verified Unused Optional-Branch Elimination & Relational Cardinality Bounds

Proves two tightly coupled results from the roadmap:

1. **Infer graph cardinality bounds from relational keys (`cardAtMostOne_of_uniqueKeys`):**
   A uniqueness constraint on a relationship table's full source key
   (`UniqueKeyOn edgeRows srcCols`), together with a unique target lookup
   (`UniqueKeyOn tgtRows tgtKey`), implies that every source key matches at most
   one `(edge, target)` pair — bounding both matching edges and target nodes.

2. **Remove an unused optional branch (`evalSelect_drop_unused_leftJoin`):**
   When a trailing `LEFT JOIN (is) ON on` is guaranteed to match at most one row
   per outer row (`AtMostOneMatch db S is on pre`), and none of `items`, `filter`,
   or `grp` reference positions introduced by the `LEFT JOIN`, dropping the
   `LEFT JOIN` preserves exact `evalSelect db S` (rows, multiplicities, and order).
   - With zero matches, null padding contributes one row with prefix `lv`.
   - With one match, the joined row contributes that same single row with prefix `lv`.
   - With two or more matches, the `LEFT JOIN` would duplicate `lv`, so the
     cardinality bound is both necessary and sufficient.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

section Cardinality
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Extract a tuple of column values from a SQL row. -/
def rowKey (cols : List String) (r : Row α) : List (Option α) :=
  cols.map r

/-- A relational uniqueness constraint on `cols`: no two distinct positions in
`rows` share the same key tuple. (Models a `PRIMARY KEY` or `UNIQUE` index.) -/
def UniqueKeyOn (rows : List (Row α)) (cols : List String) : Prop :=
  (rows.map (rowKey cols)).Nodup

/-- If a list's keys are `Nodup`, filtering for a specific key `k` yields at most
one row. -/
theorem filter_length_le_one_of_uniqueKey {rows : List (Row α)} {cols : List String}
    (huniq : UniqueKeyOn rows cols) (k : List (Option α)) :
    (rows.filter (fun r => decide (rowKey cols r = k))).length ≤ 1 := by
  unfold UniqueKeyOn at huniq
  induction rows with
  | nil => simp
  | cons r rest ih =>
    simp only [List.map_cons, List.nodup_cons] at huniq
    simp only [List.filter_cons]
    by_cases heq : rowKey cols r = k
    · simp only [heq, decide_true, ↓reduceIte, List.length_cons]
      have hnil : rest.filter (fun r' => decide (rowKey cols r' = k)) = [] := by
        have hnotmem : ∀ r' ∈ rest, rowKey cols r' ≠ k := by
          intro r' hr' hkeq
          exact huniq.1 (heq ▸ hkeq ▸ List.mem_map_of_mem (f := rowKey cols) hr')
        clear ih huniq heq
        induction rest with
        | nil => rfl
        | cons x xs ihx =>
          have hx := hnotmem x (List.mem_cons_self ..)
          simp only [List.filter_cons, decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]
          exact ihx (fun y hy => hnotmem y (List.mem_cons_of_mem _ hy))
      rw [hnil]
      simp
    · simp only [decide_eq_false heq, Bool.false_eq_true, ↓reduceIte]
      exact ih huniq.2

/-- **Graph cardinality bound from relational keys:**
If a relationship table `edgeRows` has a uniqueness constraint on its full source
key `srcCols` (`UniqueKeyOn edgeRows srcCols`), and the target node table
`tgtRows` has a uniqueness constraint on its key `tgtKey` (`UniqueKeyOn tgtRows tgtKey`),
then for any source key `sk`, there is **at most one** outgoing `(edge, target)`
match. -/
theorem cardAtMostOne_of_uniqueKeys
    (edgeRows tgtRows : List (Row α))
    (srcCols edgeTgtCols tgtKey : List String)
    (hedge : UniqueKeyOn edgeRows srcCols)
    (htgt : UniqueKeyOn tgtRows tgtKey)
    (sk : List (Option α)) :
    ((edgeRows.filter (fun e => decide (rowKey srcCols e = sk))).flatMap fun e =>
      (tgtRows.filter (fun t => decide (rowKey tgtKey t = rowKey edgeTgtCols e))).map
        fun t => (e, t)).length ≤ 1 := by
  have he := filter_length_le_one_of_uniqueKey hedge sk
  cases hfe : edgeRows.filter (fun e => decide (rowKey srcCols e = sk)) with
  | nil => simp
  | cons e rest =>
    rw [hfe] at he
    cases rest with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map]
      exact filter_length_le_one_of_uniqueKey htgt (rowKey edgeTgtCols e)
    | cons e2 rest2 =>
      simp at he

end Cardinality

section OptionalElim
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Cardinality bound for a `LEFT JOIN (is) ON on` appended after `pre`:
for every prefix level `lv` produced by `pre`, at most one joined extension
satisfies `on`. -/
def AtMostOneMatch (db : Tables α) (S : Stack α) (is : List Item) (on : Expr)
    (pre : List From) : Prop :=
  ∀ lv ∈ evalFroms db S pre [[]],
    ((crossItems db S is [lv]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))).length ≤ 1

/-- Under `AtMostOneMatch`, evaluating `.leftJoin is on` on any `lv ∈ evalFroms db S pre [[]]`
produces **exactly one** level `lv ++ ext` extending `lv`. -/
theorem leftJoin_exactly_one (db : Tables α) (S : Stack α) (is : List Item) (on : Expr)
    (pre : List From) (hcard : AtMostOneMatch db S is on pre)
    {lv : Level α} (hlv : lv ∈ evalFroms db S pre [[]]) :
    ∃ ext,
      (let ms := (crossItems db S is [lv]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
       if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) = [lv ++ ext] := by
  have hle := hcard lv hlv
  cases hms : (crossItems db S is [lv]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) with
  | nil =>
    exact ⟨is.map fun _ => nullRow, by simp⟩
  | cons lv' rest =>
    rw [hms] at hle
    cases rest with
    | nil =>
      have hmem : lv' ∈ crossItems db S is [lv] := by
        have : lv' ∈ (crossItems db S is [lv]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) := by
          rw [hms]; exact List.mem_cons_self ..
        exact (List.mem_filter.mp this).1
      obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S is lv lv' hmem
      exact ⟨ext, by simp⟩
    | cons lv'' rest' =>
      simp at hle

/-- Every row emitted by `evalFroms db S (pre ++ [.leftJoin is on]) [[]]` is
in 1-to-1 order-preserving correspondence with `evalFroms db S pre [[]]`,
differing only in the appended suffix beyond `width pre`. -/
theorem evalFroms_leftJoin_atMostOne (db : Tables α) (S : Stack α)
    (pre : List From) (is : List Item) (on : Expr)
    (hcard : AtMostOneMatch db S is on pre) :
    Forall2 (fun lv' lv => ∃ ext, lv' = lv ++ ext ∧ lv.length = width pre)
      (evalFroms db S (pre ++ [.leftJoin is on]) [[]])
      (evalFroms db S pre [[]]) := by
  rw [evalFroms_append]
  simp only [evalFroms]
  have hlen : ∀ lv ∈ evalFroms db S pre [[]], lv.length = width pre := by
    intro lv hlv
    simpa using evalFroms_width_eq db S pre 0 [[]] (fun x hx => by simp at hx; subst hx; rfl) lv hlv
  have aux : ∀ (lvs : List (Level α)),
      (∀ lv ∈ lvs, lv ∈ evalFroms db S pre [[]]) →
      Forall2 (fun lv' lv => ∃ ext, lv' = lv ++ ext ∧ lv.length = width pre)
        (lvs.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms)
        lvs := by
    intro lvs hlvs
    induction lvs with
    | nil => exact .nil
    | cons lv rest ih =>
      simp only [List.flatMap_cons]
      have hlv := hlvs lv (List.mem_cons_self ..)
      obtain ⟨ext, hext⟩ := leftJoin_exactly_one db S is on pre hcard hlv
      rw [hext, List.singleton_append]
      exact .cons ⟨ext, rfl, hlen lv hlv⟩ (ih (fun x hx => hlvs x (List.mem_cons_of_mem _ hx)))
  exact aux (evalFroms db S pre [[]]) (fun _ h => h)

private theorem forall2_filter_congr {R : β → γ → Prop} {p : β → Bool} {q : γ → Bool}
    {xs : List β} {ys : List γ} (h : Forall2 R xs ys)
    (hpq : ∀ x y, R x y → p x = q y) :
    Forall2 R (xs.filter p) (ys.filter q) := by
  induction h with
  | nil => exact .nil
  | @cons x y xs' ys' hxy _ ih =>
    simp only [List.filter_cons, hpq x y hxy]
    cases q y
    · exact ih
    · exact .cons hxy ih

private theorem forall2_headD {R : β → γ → Prop} {xs : List β} {ys : List γ}
    {d₁ : β} {d₂ : γ} (h : Forall2 R xs ys) (hd : R d₁ d₂) :
    R (xs.headD d₁) (ys.headD d₂) := by
  cases h with
  | nil => exact hd
  | cons hxy _ => exact hxy

private theorem forall2_map_eq {R : β → γ → Prop} {f : β → δ} {g : γ → δ}
    {xs : List β} {ys : List γ} (h : Forall2 R xs ys)
    (hfg : ∀ x y, R x y → f x = g y) :
    xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp [hfg _ _ hxy, ih]

private theorem groupBy_forall2 {R : β → γ → Prop} {k₁ : β → κ} {k₂ : γ → κ} [DecidableEq κ]
    {xs : List β} {ys : List γ} (h : Forall2 R xs ys)
    (hk : ∀ x y, R x y → k₁ x = k₂ y) :
    Forall2 (Forall2 R) (groupBy k₁ xs) (groupBy k₂ ys) := by
  have aux : ∀ (n : Nat) (xs : List β) (ys : List γ),
      xs.length ≤ n → Forall2 R xs ys → Forall2 (Forall2 R) (groupBy k₁ xs) (groupBy k₂ ys) := by
    intro n
    induction n with
    | zero =>
      intro xs ys hlen hrel
      cases hrel with
      | nil => simp only [groupBy]; exact .nil
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs ys hlen hrel
      cases hrel with
      | nil => simp only [groupBy]; exact .nil
      | @cons x y xs' ys' hxy htail =>
        simp only [groupBy]
        have hkeq : k₁ x = k₂ y := hk x y hxy
        have hsame := forall2_filter_congr (p := fun a => decide (k₁ a = k₁ x))
          (q := fun b => decide (k₂ b = k₂ y)) htail (fun a b hab => by
            dsimp only; rw [hk a b hab, hkeq])
        have hdiff := forall2_filter_congr (p := fun a => !decide (k₁ a = k₁ x))
          (q := fun b => !decide (k₂ b = k₂ y)) htail (fun a b hab => by
            dsimp only; rw [hk a b hab, hkeq])
        have hlt : (xs'.filter (fun a => !decide (k₁ a = k₁ x))).length ≤ m := by
          have h1 := List.length_filter_le (fun a => !decide (k₁ a = k₁ x)) xs'
          simp only [List.length_cons] at hlen
          omega
        exact .cons (.cons hxy hsame) (ih _ _ hlt hdiff)
  exact aux xs.length xs ys (Nat.le_refl _) h

private def PrefixRel (k w : Nat) (d : Nat) (T₂ T₁ : Stack α) : Prop :=
  T₂.length = d ∧ (T₁ = T₂ ∨ ∃ ext, Ext k ext T₂ T₁ ∧ Wide k w T₂)

private theorem prefix_spec (db : Tables α) (k w : Nat) :
    MapColsSpec db (some k) (scopedPred k w) Expr.col (PrefixRel k w) :=
  MapColsSpec.of_col
    (fun d T₂ T₁ lv ⟨hlen, h⟩ hns => by
      dsimp only [nextDepth]
      have hne : d ≠ k := by intro he; subst he; simp at hns
      refine ⟨by simp [hlen], ?_⟩
      rcases h with rfl | ⟨ext, hext, hw⟩
      · exact .inl rfl
      · by_cases hlt : k < d
        · exact .inr ⟨ext, hext.snoc (by omega) lv, hw.snoc (by omega) lv⟩
        · rw [hext.short (by omega)]; exact .inl rfl)
    (fun d T₂ T₁ ⟨hlen, h⟩ hst => by
      have hd : d = k := ((by simpa using hst : k = d)).symm
      rcases h with rfl | ⟨_, hext, _⟩
      · rfl
      · exact hext.short (by omega))
    (fun _ _ _ l p c ⟨_, h⟩ hp => by
      rcases h with rfl | ⟨_, hext, hw⟩
      · rfl
      · exact lookupCol_ext hext hw l p c hp)

private theorem itemsAllCols_of_map_fst {stop : Option Nat} {p : Nat → Nat → String → Bool} {d : Nat} :
    ∀ items : List (Expr × String), exprsAllCols stop p d (items.map Prod.fst) = true →
      itemsAllCols stop p d items = true
  | [], _ => rfl
  | (_, _) :: rest, h => by
    simp only [List.map_cons, exprsAllCols_cons, Bool.and_eq_true] at h
    simp only [itemsAllCols_cons, Bool.and_eq_true]
    exact ⟨h.1, itemsAllCols_of_map_fst rest h.2⟩

private theorem evalItems_prefix_grp (db : Tables α) (S : Stack α) (w : Nat)
    (lv₁ lv₂ : Level α) (g₁ g₂ : List (Level α))
    (hlv : lv₁ = [] ∧ lv₂ = [] ∨ ∃ ext, lv₁ = lv₂ ++ ext ∧ lv₂.length = w)
    (hg : Forall2 (fun a b => ∃ ext, a = b ++ ext ∧ b.length = w) g₁ g₂)
    (items : List (Expr × String))
    (hsc : exprsScoped S.length w S.length (items.map Prod.fst) = true) :
    evalItems db (S ++ [lv₁]) g₁ items = evalItems db (S ++ [lv₂]) g₂ items := by
  have hR : PrefixRel S.length w (S.length + 1) (S ++ [lv₂]) (S ++ [lv₁]) := by
    refine ⟨by simp, ?_⟩
    rcases hlv with ⟨rfl, rfl⟩ | ⟨ext, rfl, hlen⟩
    · exact .inl rfl
    · exact .inr ⟨ext, Ext.last S lv₂ ext, Wide.last S lv₂ w (Nat.le_of_eq hlen.symm)⟩
  have hgrp : Forall2 (fun l2 l1 =>
      PrefixRel S.length w (S.length + 1) ((S ++ [lv₂]).dropLast ++ [l2]) ((S ++ [lv₁]).dropLast ++ [l1])) g₂ g₁ := by
    induction hg with
    | nil => exact .nil
    | @cons a b _ _ h1 _ ih =>
      obtain ⟨ext, rfl, hlen⟩ := h1
      refine .cons ?_ ih
      simp only [List.dropLast_concat]
      exact ⟨by simp, .inr ⟨ext, Ext.last S b ext, Wide.last S b w (Nat.le_of_eq hlen.symm)⟩⟩
  simpa only [itemsMapCols_id (some S.length) (S.length + 1) items] using
    evalItems_mapCols (prefix_spec db S.length w) hR hgrp items (itemsAllCols_of_map_fst items hsc)

private theorem evalKeys_grow (db : Tables α) (S : Stack α) (lv ext : Level α) (w : Nat)
    (hw : w ≤ lv.length) (ks : List Expr) (hsc : exprsScoped S.length w S.length ks = true) :
    evalKeys db (S ++ [lv ++ ext]) ks = evalKeys db (S ++ [lv]) ks := by
  rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
  exact evalValues_ext db S.length w ext ks (S ++ [lv]) (S ++ [lv ++ ext]) [] []
    (Ext.last S lv ext) (Wide.last S lv w hw) (by simp [GrpExt]) (by simp [GrpWide]) (by simp)
    (by simpa using hsc)

private theorem headD_of_forall2 {R : List γ → List γ → Prop}
    {xs ys : List (List γ)} (h : Forall2 R xs ys) :
    xs.headD [] = [] ∧ ys.headD [] = [] ∨ R (xs.headD []) (ys.headD []) := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hxy _ => exact Or.inr hxy

/-- **Unused optional-branch elimination theorem:**
Dropping a trailing `LEFT JOIN (is) ON on` preserves exact `evalSelect db S`
(rows, multiplicities, and order) whenever:
1. `AtMostOneMatch db S is on pre` (each outer row has at most 1 match, e.g. from
   `cardAtMostOne_of_uniqueKeys`), and
2. `items`, `filter`, and `grp` only read positions `< width pre` at level `S.length`. -/
theorem evalSelect_drop_unused_leftJoin (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (pre : List From)
    (is : List Item) (on : Expr) (filter : List Expr)
    (grp : Option (List Expr)) (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (off : Nat) (lim : Option Nat)
    (hcard : AtMostOneMatch db S is on pre)
    (hfilter : exprsScoped S.length (width pre) S.length filter = true)
    (hitems : exprsScoped S.length (width pre) S.length (items.map Prod.fst) = true)
    (hgrp : match grp with
      | none => True
      | some ks => exprsScoped S.length (width pre) S.length ks = true) :
    evalSelect db S (.mk d items (pre ++ [.leftJoin is on]) filter grp ord off lim) =
    evalSelect db S (.mk d items pre filter grp ord off lim) := by
  let R : Level α → Level α → Prop := fun lv' lv => ∃ ext, lv' = lv ++ ext ∧ lv.length = width pre
  have hfroms : Forall2 R (evalFroms db S (pre ++ [.leftJoin is on]) [[]]) (evalFroms db S pre [[]]) :=
    evalFroms_leftJoin_atMostOne db S pre is on hcard
  have hkept : Forall2 R
      ((evalFroms db S (pre ++ [.leftJoin is on]) [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)
      ((evalFroms db S pre [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) :=
    forall2_filter_congr hfroms (fun lv' lv ⟨ext, hlv', hlen⟩ => by
      subst hlv'
      exact holdsAll_grow db S lv ext (width pre) (Nat.le_of_eq hlen.symm) filter hfilter)
  unfold evalSelect
  apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
  cases grp with
  | none =>
    simp only [List.map_map, Function.comp_def]
    exact forall2_map_eq hkept (fun lv₁ lv₂ hr =>
      evalItems_prefix_grp db S (width pre) lv₁ lv₂ [lv₁] [lv₂] (Or.inr hr) (.cons hr .nil) items hitems)
  | some ks =>
    cases ks with
    | nil =>
      simp only [List.map_cons, List.map_nil]
      congr 1
      exact evalItems_prefix_grp db S (width pre) _ _ _ _ (headD_of_forall2 hkept) hkept items hitems
    | cons k rest =>
      simp only [List.map_map, Function.comp_def]
      have hgroups : Forall2 (Forall2 R)
          (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: rest))
            ((evalFroms db S (pre ++ [.leftJoin is on]) [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter))
          (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: rest))
            ((evalFroms db S pre [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)) :=
        groupBy_forall2 (k₁ := fun lv => evalKeys db (S ++ [lv]) (k :: rest))
          (k₂ := fun lv => evalKeys db (S ++ [lv]) (k :: rest)) hkept
          (fun lv₁ lv₂ ⟨ext, hlv', hlen⟩ => by
            subst hlv'
            exact evalKeys_grow db S lv₂ ext (width pre) (Nat.le_of_eq hlen.symm) (k :: rest) hgrp)
      exact forall2_map_eq hgroups (fun g₁ g₂ hg =>
        evalItems_prefix_grp db S (width pre) _ _ g₁ g₂ (headD_of_forall2 hg) hg items hitems)

end OptionalElim

end CypherLean.Sql
