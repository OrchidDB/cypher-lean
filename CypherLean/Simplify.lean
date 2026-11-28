import CypherLean.Postgres

/-!
# SQL simplification

Rule: remove a redundant projection. A top-level
`SELECT q.a AS a, q.b AS b FROM (SELECT [DISTINCT] e1 AS a, e2 AS b ...) AS q`
whose outer list repeats the derived table's names in order, with no outer
`WHERE` or `DISTINCT`, is replaced by the derived table's own `SELECT`.

Side conditions: the outer items are exactly the inner names in order
(names and order), qualified by the derived alias (scope), and the inner names
are distinct, so each outer reference reads exactly one inner column (and its
type). `dropProjection_results` and `dropProjection_schema` prove that rows,
multiplicities, validity and the output schema are unchanged.
-/

namespace CypherLean

open Sql

def identityOver (alias : String) (items : List Item) : List Item :=
  items.map fun i => ⟨.col alias i.name, i.name⟩

def dropProjection (q : Query) : Query :=
  match q with
  | ⟨false, outer, .derived d inner src f alias, none⟩ =>
      if outer = identityOver alias inner ∧ (inner.map (·.name)).Nodup then ⟨d, inner, src, f⟩ else q
  | q => q

theorem mem_uniqueBy [DecidableEq β] {f : γ → β} {x : γ} {l : List γ} (h : x ∈ uniqueBy f l) : x ∈ l := by
  induction l with
  | nil => simp [uniqueBy] at h
  | cons y ys ih =>
    simp only [uniqueBy] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih h)

theorem lookupCell_project {α : Type} [Scalar α] [DecidableEq α] (items : List Item) (env : Env α)
    (nd : (items.map (·.name)).Nodup) (i : Item) (hi : i ∈ items) :
    lookupCell (project items env) i.name = evalCell env i.expr := by
  induction items with
  | nil => simp at hi
  | cons j js ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hi with rfl | hi
    · simp [lookupCell, project]
    · have hne : (j.name == i.name) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; exact nd.1 (h ▸ List.mem_map_of_mem hi)
      have := ih nd.2 hi
      simp only [lookupCell, project, List.map_cons, List.find?_cons, hne] at this ⊢
      exact this

theorem identity_rows {α : Type} [Scalar α] [DecidableEq α] (alias : String) (inner : List Item)
    (nd : (inner.map (·.name)).Nodup) (rows : List (List (String × Option α)))
    (h : ∀ row ∈ rows, ∃ env, row = project inner env) :
    (rows.map fun row => qualify alias (lookupCell row)).map (project (identityOver alias inner)) = rows := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id rows]
  apply List.map_congr_left
  intro row hrow
  obtain ⟨env, rfl⟩ := h row hrow
  simp only [Function.comp_apply, project, identityOver, List.map_map, id]
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply, evalCell, qualify, if_pos rfl]
  exact congrArg _ (lookupCell_project inner env nd i hi)

theorem dropProjection_results {α : Type} [Scalar α] [DecidableEq α] (db : Tables α) (q : Query) :
    results db (dropProjection q) = results db q := by
  unfold dropProjection
  split
  · rename_i outer d inner src f alias
    split
    · rename_i h
      obtain ⟨rfl, nd⟩ := h
      simp only [results, finish, evalRel, Option.all_none, List.filter_eq_self.mpr (fun _ _ => rfl),
        Bool.false_eq_true, if_false]
      symm
      apply identity_rows alias inner nd
      intro row hrow
      have hrow' : row ∈ (List.filter (fun env => Option.all (holds env) f) (evalRel db src)).map
          (project inner) := by
        split at hrow
        · exact mem_uniqueBy hrow
        · exact hrow
      obtain ⟨env, _, rfl⟩ := List.mem_map.mp hrow'
      exact ⟨env, rfl⟩
    · rfl
  · rfl

/-! Schema preservation. -/

theorem filter_unique (out : Pg.Schema) (nd : (out.map (·.1)).Nodup) (p : String × Ty) (hp : p ∈ out) :
    out.filter (fun q => q.1 == p.1) = [p] := by
  induction out with
  | nil => simp at hp
  | cons q qs ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hp with heq | hp'
    · rw [← heq] at nd ⊢
      have hnil : qs.filter (fun r => r.1 == p.1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr h
        apply nd.1
        rw [← beq_iff_eq.mp h]
        exact List.mem_map_of_mem hr
      rw [List.filter_cons, if_pos (by simp), hnil]
    · have hne : (q.1 == p.1) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; exact nd.1 (h ▸ List.mem_map_of_mem hp')
      rw [List.filter_cons, if_neg (by simp [hne]), ih nd.2 hp']

theorem mapM_itemTy_identity (alias : String) (out : Pg.Schema) (nd : (out.map (·.1)).Nodup) :
    (out.map fun p => (⟨.col alias p.1, p.1⟩ : Item)).mapM (Pg.itemTy [(alias, out)]) = .ok out := by
  have key : ∀ pre : Pg.Schema, (∀ p ∈ pre, p ∈ out) →
      (pre.map fun p => (⟨.col alias p.1, p.1⟩ : Item)).mapM (Pg.itemTy [(alias, out)]) = .ok pre := by
    intro pre hpre
    induction pre with
    | nil => rfl
    | cons p ps ih =>
      have hp := filter_unique out nd p (hpre p (by simp))
      have ihs := ih (fun q hq => hpre q (by simp [hq]))
      simp only [List.map_cons, List.mapM_cons, Pg.itemTy, Pg.cellTy, List.filter_cons, beq_self_eq_true,
        if_true, List.filter_nil, hp, ihs, bind, Except.bind, pure, Except.pure]
  exact key out (fun _ h => h)

theorem mapM_itemTy_names (sc : Pg.Scope) (items : List Item) (out : Pg.Schema)
    (h : items.mapM (Pg.itemTy sc) = .ok out) : out.map (·.1) = items.map (·.name) := by
  induction items generalizing out with
  | nil => simp only [List.mapM_nil, pure_ok] at h; subst h; rfl
  | cons i is ih =>
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨p, hp, ps, hps, rfl⟩ := h
    have : p.1 = i.name := by
      simp only [Pg.itemTy, bind_ok] at hp
      obtain ⟨t, _, ht⟩ := hp
      split at ht
      · cases ht; rfl
      · cases ht
    simp [this, ih ps hps]

theorem checkSelect_ok {sc : Pg.Scope} {items : List Item} {f : Option Sql.Expr} {out : Pg.Schema}
    (h : Pg.checkSelect sc items f = .ok out) :
    items.mapM (Pg.itemTy sc) = .ok out ∧ (items.map (·.name)).Nodup := by
  cases f <;>
  · simp only [Pg.checkSelect, bind_ok, ensure_ok, decide_eq_true_eq, pure_ok] at h
    obtain ⟨_, _, _, _, _, nd, hm⟩ := h
    exact ⟨hm, nd⟩

/-- The rule preserves PostgreSQL validity and the output schema. -/
theorem dropProjection_schema (cat : List Table) (q : Query) (s : Pg.Schema)
    (hq : Pg.checkQuery cat q = .ok s) : Pg.checkQuery cat (dropProjection q) = .ok s := by
  unfold dropProjection
  split
  · rename_i outer d inner src f alias
    split
    · rename_i h
      obtain ⟨rfl, nd⟩ := h
      simp only [Pg.checkQuery, Pg.checkRel, bind_ok, ensure_ok, pure_ok] at hq ⊢
      obtain ⟨_, ⟨_, _, sc, hsrc, out, hsel, rfl⟩, houter⟩ := hq
      refine ⟨sc, hsrc, ?_⟩
      obtain ⟨hm, _⟩ := checkSelect_ok hsel
      obtain ⟨hm', _⟩ := checkSelect_ok houter
      have names : out.map (·.1) = inner.map (·.name) := mapM_itemTy_names _ _ _ hm
      have houter_items : identityOver alias inner = out.map fun p => (⟨.col alias p.1, p.1⟩ : Item) := by
        have := congrArg (List.map fun n => (⟨.col alias n, n⟩ : Item)) names
        simpa [identityOver, List.map_map, Function.comp_def] using this.symm
      rw [houter_items, mapM_itemTy_identity alias out (names ▸ nd)] at hm'
      cases hm'
      exact hsel
    · exact hq
  · exact hq

end CypherLean
