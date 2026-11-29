import CypherLean.Proof.Scope
import CypherLean.Lower

/-!
# Fragments

`fragRows S lv0 F` are the rows of fragment `F` evaluated at query level
`S.length`, continuing a level whose first positions are `lv0`: the FROM
items, then the WHERE conjuncts.
-/

namespace CypherLean

open Sql

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

def fragRows (db : Tables α) (S : Stack α) (lv0 : Level α) (F : Frag) : List (Level α) :=
  (evalFroms db S F.froms [lv0]).filter fun lv => holdsAll db (S ++ [lv]) F.conds

theorem evalFroms_append (db : Tables α) (S : Stack α) :
    ∀ (fs gs : List From) (acc : List (Level α)),
      evalFroms db S (fs ++ gs) acc = evalFroms db S gs (evalFroms db S fs acc)
  | [], _, _ => rfl
  | .item _ :: rest, gs, acc => by simp only [List.cons_append, evalFroms]; exact evalFroms_append db S rest gs _
  | .leftJoin _ _ :: rest, gs, acc => by simp only [List.cons_append, evalFroms]; exact evalFroms_append db S rest gs _

theorem crossItems_flatMap (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)),
      crossItems db S is acc = acc.flatMap fun lv => crossItems db S is [lv]
  | [], acc => by simp [crossItems]
  | i :: rest, acc => by
    simp only [crossItems]
    rw [crossItems_flatMap db S rest, List.flatMap_assoc]
    apply flatMap_congr'
    intro lv _
    rw [crossItems_flatMap db S rest]
    simp

theorem evalFroms_flatMap (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S fs acc = acc.flatMap fun lv => evalFroms db S fs [lv]
  | [], acc => by simp [evalFroms]
  | .item i :: rest, acc => by
    simp only [evalFroms]
    rw [evalFroms_flatMap db S rest, List.flatMap_assoc]
    apply flatMap_congr'
    intro lv _
    rw [evalFroms_flatMap db S rest (List.flatMap _ [lv])]
    simp
  | .leftJoin is on :: rest, acc => by
    simp only [evalFroms]
    rw [evalFroms_flatMap db S rest, List.flatMap_assoc]
    apply flatMap_congr'
    intro lv _
    rw [evalFroms_flatMap db S rest (List.flatMap _ [lv])]
    simp

theorem crossItems_prefix (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (lv lv' : Level α), lv' ∈ crossItems db S is [lv] →
      ∃ ext, lv' = lv ++ ext ∧ ext.length = is.length
  | [], lv, lv', h => by simp [crossItems] at h; exact ⟨[], by simp [h], rfl⟩
  | i :: rest, lv, lv', h => by
    simp only [crossItems] at h
    rw [crossItems_flatMap] at h
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hx
    obtain ⟨row, _, rfl⟩ := hx
    obtain ⟨ext, rfl, hl⟩ := crossItems_prefix db S rest _ _ h
    exact ⟨row :: ext, by simp, by simp [hl]⟩

theorem evalFroms_prefix (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (lv lv' : Level α), lv' ∈ evalFroms db S fs [lv] →
      ∃ ext, lv' = lv ++ ext ∧ ext.length = width fs
  | [], lv, lv', h => by simp [evalFroms] at h; exact ⟨[], by simp [h], by simp [width]⟩
  | .item i :: rest, lv, lv', h => by
    simp only [evalFroms] at h
    rw [evalFroms_flatMap] at h
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hx
    obtain ⟨row, _, rfl⟩ := hx
    obtain ⟨ext, rfl, hl⟩ := evalFroms_prefix db S rest _ _ h
    refine ⟨row :: ext, by simp, ?_⟩
    simp [width, From.width, hl]; try omega
  | .leftJoin is on :: rest, lv, lv', h => by
    simp only [evalFroms] at h
    rw [evalFroms_flatMap] at h
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    obtain ⟨ext, rfl, hl⟩ := evalFroms_prefix db S rest _ _ h
    have hx' : ∃ e1, x = lv ++ e1 ∧ e1.length = is.length := by
      split at hx
      · simp at hx; exact ⟨_, hx, by simp⟩
      · exact crossItems_prefix db S is lv x (List.mem_filter.mp hx).1
    obtain ⟨e1, rfl, h1⟩ := hx'
    refine ⟨e1 ++ ext, by simp, ?_⟩
    simp [width, From.width, hl, h1]; try omega

/-- FROM evaluation preserves prefix width and appends one slot per item. -/
theorem evalFroms_width_eq (db : Tables α) (S : Stack α) (fs : List From) (pos : Nat)
    (acc : List (Level α)) (hacc : ∀ lv ∈ acc, lv.length = pos)
    (lv : Level α) (h : lv ∈ evalFroms db S fs acc) : lv.length = pos + width fs := by
  rw [evalFroms_flatMap] at h
  obtain ⟨pre, hpre, hresult⟩ := List.mem_flatMap.mp h
  obtain ⟨ext, rfl, hlen⟩ := evalFroms_prefix db S fs pre lv hresult
  rw [List.length_append, hacc pre hpre, hlen]

theorem Ext.last (S : Stack α) (lv ext : Level α) : Ext S.length ext (S ++ [lv]) (S ++ [lv ++ ext]) := by
  refine ⟨by simp, fun i => ?_⟩
  by_cases hi : i < S.length
  · simp [List.getElem?_append_left hi, show i ≠ S.length by omega]
  · by_cases hk : i = S.length
    · subst hk; simp
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega), if_neg hk]

theorem Wide.last (S : Stack α) (lv : Level α) (w : Nat) (hw : w ≤ lv.length) : Wide S.length w (S ++ [lv]) := by
  intro x hx
  simp at hx; subst hx; exact hw

/-- Conditions scoped below `w` keep their value when the level grows. -/
theorem holdsAll_grow (db : Tables α) (S : Stack α) (lv ext : Level α) (w : Nat) (hw : w ≤ lv.length)
    (cs : List Expr) (hs : exprsScoped S.length w S.length cs = true) :
    holdsAll db (S ++ [lv ++ ext]) cs = holdsAll db (S ++ [lv]) cs :=
  holdsAll_ext db S.length w ext cs _ _ (Ext.last S lv ext) (Wide.last S lv w hw) (by simp) (by simpa using hs)

theorem evalExpr_grow (db : Tables α) (S : Stack α) (lv ext : Level α) (w : Nat) (hw : w ≤ lv.length)
    (e : Expr) (hs : e.scoped S.length w S.length = true) :
    evalExpr db (S ++ [lv ++ ext]) [] e = evalExpr db (S ++ [lv]) [] e :=
  evalExpr_ext db S.length w ext e _ _ [] [] (Ext.last S lv ext) (Wide.last S lv w hw)
    (by simp [GrpExt]) (by simp [GrpWide]) (by simp) (by simpa using hs)

theorem lookupCol_grow (S : Stack α) (lv ext : Level α) (w : Nat) (hw : w ≤ lv.length) (l p : Nat) (c : String)
    (hs : (l != S.length || decide (p < w)) = true) :
    lookupCol (S ++ [lv ++ ext]) l p c = lookupCol (S ++ [lv]) l p c :=
  lookupCol_ext (Ext.last S lv ext) (Wide.last S lv w hw) l p c hs

theorem flatMap_filter' (l : List β) (p : β → Bool) (f : β → List γ) :
    (l.filter p).flatMap f = l.flatMap fun x => if p x then f x else [] := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [List.filter_cons, h, ih]

theorem holdsAll_append (db : Tables α) (T : Stack α) (cs ds : List Expr) :
    holdsAll db T (cs ++ ds) = (holdsAll db T cs && holdsAll db T ds) := by
  induction cs with
  | nil => simp [holdsAll]
  | cons c cs ih => simp [holdsAll, ih, Bool.and_assoc]

/-- Appending FROM items and conditions to a scoped fragment extends each of
its rows. -/
theorem fragRows_append (db : Tables α) (S : Stack α) (lv0 : Level α) (F : Frag) (new : List From)
    (cs : List Expr) (hs : exprsScoped S.length (lv0.length + width F.froms) S.length F.conds = true) :
    ((evalFroms db S (F.froms ++ new) [lv0]).filter fun lv => holdsAll db (S ++ [lv]) (F.conds ++ cs)) =
      (fragRows db S lv0 F).flatMap fun lv =>
        (evalFroms db S new [lv]).filter fun lv' => holdsAll db (S ++ [lv']) cs := by
  rw [evalFroms_append, evalFroms_flatMap, fragRows, List.filter_flatMap, flatMap_filter']
  apply flatMap_congr'
  intro lv hlv
  obtain ⟨e0, rfl, he0⟩ := evalFroms_prefix db S F.froms lv0 lv hlv
  cases hF : holdsAll db (S ++ [lv0 ++ e0]) F.conds
  · simp only [Bool.false_eq_true, if_false]
    apply List.filter_eq_nil_iff.mpr
    intro lv' hlv'
    obtain ⟨e1, rfl, _⟩ := evalFroms_prefix db S new _ lv' hlv'
    rw [holdsAll_append, holdsAll_grow db S (lv0 ++ e0) e1 _ (by simp [he0]) _ hs, hF]
    simp
  · simp only [if_true]
    apply List.filter_congr
    intro lv' hlv'
    obtain ⟨e1, rfl, _⟩ := evalFroms_prefix db S new _ lv' hlv'
    rw [holdsAll_append, holdsAll_grow db S (lv0 ++ e0) e1 _ (by simp [he0]) _ hs, hF]
    simp

end CypherLean
