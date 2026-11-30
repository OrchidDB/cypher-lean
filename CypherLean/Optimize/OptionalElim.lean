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

private theorem dropLast_append_singleton {γ : Type} (xs : List γ) (x : γ) :
    (xs ++ [x]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [List.cons_append, List.dropLast_cons_of_ne_nil (List.cons_ne_nil b (rest' ++ [x]))]
      exact congrArg (a :: ·) ih

private theorem forall2_length {R : β → γ → Prop} {xs : List β} {ys : List γ}
    (h : Forall2 R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

mutual
private theorem evalExpr_prefix_grp (db : Tables α) (S : Stack α) (w : Nat)
    (lv₁ lv₂ : Level α) (g₁ g₂ : List (Level α))
    (hlv : lv₁ = [] ∧ lv₂ = [] ∨ ∃ ext, lv₁ = lv₂ ++ ext ∧ lv₂.length = w)
    (hg : Forall2 (fun a b => ∃ ext, a = b ++ ext ∧ b.length = w) g₁ g₂) :
    ∀ (e : Expr), e.scoped S.length w S.length = true →
      evalExpr db (S ++ [lv₁]) g₁ e = evalExpr db (S ++ [lv₂]) g₂ e
  | .col l p c, hsc => by
    rcases hlv with ⟨rfl, rfl⟩ | ⟨ext, rfl, hlen⟩
    · rfl
    · exact lookupCol_grow S lv₂ ext w (Nat.le_of_eq hlen.symm) l p c (by simpa [Expr.scoped] using hsc)
  | .lit _, _ => rfl
  | .cmp op a b, hsc => by
    simp only [Expr.scoped, Bool.and_eq_true] at hsc
    simp only [evalExpr, evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg a hsc.1,
      evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg b hsc.2]
  | .arith op a b, hsc => by
    simp only [Expr.scoped, Bool.and_eq_true] at hsc
    simp only [evalExpr, evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg a hsc.1,
      evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg b hsc.2]
  | .and a b, hsc => by
    simp only [Expr.scoped, Bool.and_eq_true] at hsc
    simp only [evalExpr, evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg a hsc.1,
      evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg b hsc.2]
  | .or a b, hsc => by
    simp only [Expr.scoped, Bool.and_eq_true] at hsc
    simp only [evalExpr, evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg a hsc.1,
      evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg b hsc.2]
  | .not a, hsc => by
    simp only [Expr.scoped] at hsc
    simp only [evalExpr, evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg a hsc]
  | .isNull a, hsc => by
    simp only [Expr.scoped] at hsc
    simp only [evalExpr, evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg a hsc]
  | .isNotNull a, hsc => by
    simp only [Expr.scoped] at hsc
    simp only [evalExpr, evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg a hsc]
  | .size a, hsc => by
    simp only [Expr.scoped] at hsc
    simp only [evalExpr, evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg a hsc]
  | .abs a, hsc => by
    simp only [Expr.scoped] at hsc
    simp only [evalExpr, evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg a hsc]
  | .strPred op a b, hsc => by
    simp only [Expr.scoped, Bool.and_eq_true] at hsc
    simp only [evalExpr, evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg a hsc.1,
      evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg b hsc.2]
  | .countStar, _ => by
    simp only [evalExpr, forall2_length hg]
  | .agg fn a, hsc => by
    simp only [Expr.scoped] at hsc
    simp only [evalExpr, dropLast_append_singleton]
    congr 1
    exact forall2_map_eq hg (fun x y ⟨ext, hxy, hlen⟩ => by
      subst hxy
      exact evalExpr_grow db S y ext w (Nat.le_of_eq hlen.symm) a hsc)
  | .exists q, hsc => by
    rcases hlv with ⟨rfl, rfl⟩ | ⟨ext, rfl, hlen⟩
    · rfl
    · simp only [evalExpr]
      rw [evalSelect_ext db S.length w ext q _ _ (Ext.last S lv₂ ext) (Wide.last S lv₂ w (Nat.le_of_eq hlen.symm))
        (by simpa [Expr.scoped] using hsc)]
  | .sub q, hsc => by
    rcases hlv with ⟨rfl, rfl⟩ | ⟨ext, rfl, hlen⟩
    · rfl
    · simp only [evalExpr]
      rw [evalSelect_ext db S.length w ext q _ _ (Ext.last S lv₂ ext) (Wide.last S lv₂ w (Nat.le_of_eq hlen.symm))
        (by simpa [Expr.scoped] using hsc)]
  | .caseWhen arms d, hsc => by
    simp only [Expr.scoped, Bool.and_eq_true] at hsc
    simp only [evalExpr,
      evalArms_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg arms hsc.1,
      evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg d hsc.2]
  | .fn name args, hsc => by
    simp only [Expr.scoped] at hsc
    simp only [evalExpr, evalValues_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg args hsc]
  | .array xs, hsc => by
    simp only [Expr.scoped] at hsc
    simp only [evalExpr, evalValues_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg xs hsc]

private theorem evalArms_prefix_grp (db : Tables α) (S : Stack α) (w : Nat)
    (lv₁ lv₂ : Level α) (g₁ g₂ : List (Level α))
    (hlv : lv₁ = [] ∧ lv₂ = [] ∨ ∃ ext, lv₁ = lv₂ ++ ext ∧ lv₂.length = w)
    (hg : Forall2 (fun a b => ∃ ext, a = b ++ ext ∧ b.length = w) g₁ g₂) :
    ∀ (arms : List (Expr × Expr)), armsScoped S.length w S.length arms = true →
      evalArms db (S ++ [lv₁]) g₁ arms = evalArms db (S ++ [lv₂]) g₂ arms
  | [], _ => rfl
  | (c, v) :: rest, hsc => by
    simp only [armsScoped, Bool.and_eq_true] at hsc
    simp only [evalArms,
      evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg c hsc.1.1,
      evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg v hsc.1.2,
      evalArms_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg rest hsc.2]

private theorem evalValues_prefix_grp (db : Tables α) (S : Stack α) (w : Nat)
    (lv₁ lv₂ : Level α) (g₁ g₂ : List (Level α))
    (hlv : lv₁ = [] ∧ lv₂ = [] ∨ ∃ ext, lv₁ = lv₂ ++ ext ∧ lv₂.length = w)
    (hg : Forall2 (fun a b => ∃ ext, a = b ++ ext ∧ b.length = w) g₁ g₂) :
    ∀ (es : List Expr), exprsScoped S.length w S.length es = true →
      evalValues db (S ++ [lv₁]) g₁ es = evalValues db (S ++ [lv₂]) g₂ es
  | [], _ => rfl
  | a :: rest, hsc => by
    simp only [exprsScoped, Bool.and_eq_true] at hsc
    simp only [evalValues,
      evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg a hsc.1,
      evalValues_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg rest hsc.2]
end

private theorem evalItems_prefix_grp (db : Tables α) (S : Stack α) (w : Nat)
    (lv₁ lv₂ : Level α) (g₁ g₂ : List (Level α))
    (hlv : lv₁ = [] ∧ lv₂ = [] ∨ ∃ ext, lv₁ = lv₂ ++ ext ∧ lv₂.length = w)
    (hg : Forall2 (fun a b => ∃ ext, a = b ++ ext ∧ b.length = w) g₁ g₂) :
    ∀ (items : List (Expr × String)),
      exprsScoped S.length w S.length (items.map Prod.fst) = true →
      evalItems db (S ++ [lv₁]) g₁ items = evalItems db (S ++ [lv₂]) g₂ items
  | [], _ => rfl
  | (e, n) :: rest, hsc => by
    simp only [List.map_cons, exprsScoped, Bool.and_eq_true] at hsc
    simp only [evalItems,
      evalExpr_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg e hsc.1,
      evalItems_prefix_grp db S w lv₁ lv₂ g₁ g₂ hlv hg rest hsc.2]

private theorem evalKeys_grow (db : Tables α) (S : Stack α) (lv ext : Level α) (w : Nat)
    (hw : w ≤ lv.length) :
    ∀ (ks : List Expr), exprsScoped S.length w S.length ks = true →
      evalKeys db (S ++ [lv ++ ext]) ks = evalKeys db (S ++ [lv]) ks
  | [], _ => rfl
  | k :: rest, hsc => by
    simp only [exprsScoped, Bool.and_eq_true] at hsc
    simp only [evalKeys,
      evalExpr_grow db S lv ext w hw k hsc.1,
      evalKeys_grow db S lv ext w hw rest hsc.2]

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
