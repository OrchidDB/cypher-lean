import CypherLean.Correctness.Expr

/-!
# What the recognized planner shapes mean

For each Graph IR shape accepted by `body?`, `eval` reduces to one canonical
form: filtered seeds, then, per seed, its filtered single-hop expansions, with
a NULL-extended seed when an optional hop finds nothing. The proofs follow the
`GraphApply`/`GraphCorrelate` contract in `GraphSemantics.lean`.
-/

namespace CypherLean

open GraphIR

variable {α : Type} [Scalar α] [DecidableEq α]

/-! ## Recognizer inversion -/

omit [Scalar α] [DecidableEq α] in
theorem seedBody?_inv {n : Node} {s : String} {ls : LabelExpr} (h : seedBody? n = some (s, ls)) :
    ∃ g, n = .graphApply .inner [] [s] .null .graphOneRow (.graphNodeScan g s ls) := by
  unfold seedBody? at h
  split at h
  · split at h
    · cases h; subst_vars; exact ⟨_, rfl⟩
    · cases h
  · cases h

omit [Scalar α] [DecidableEq α] in
theorem hopCore?_inv {s t : String} {n : Node} {spec : ExpandSpec} (h : hopCore? s t n = some spec) :
    spec.source = s ∧ spec.target = t ∧
      (n = .graphExpand spec (.graphCorrelate [s]) ∨
       n = .graphApply .inner [s] [t] .null (.graphCorrelate [s]) (.graphExpand spec (.graphCorrelate [s]))) := by
  unfold hopCore? at h
  split at h
  · split at h
    · rename_i hc; obtain ⟨rfl, h1, h2⟩ := hc; cases h; exact ⟨h1, h2, .inl rfl⟩
    · cases h
  · split at h
    · rename_i hc; obtain ⟨rfl, rfl, rfl, rfl, h1, h2⟩ := hc; cases h; exact ⟨h1, h2, .inr rfl⟩
    · cases h
  · cases h

omit [Scalar α] [DecidableEq α] in
theorem chainBody?_inv {n : Node} {b : Body} (h : chainBody? n = some b) :
    ∃ g outs spec s ls, n = .graphApply .inner [] outs .null .graphOneRow (.graphExpand spec (.graphNodeScan g s ls)) ∧
      spec.source = s ∧ s ∈ outs ∧ spec.target ∈ outs ∧ spec.target ≠ s ∧ b = ⟨s, ls, [], some ⟨false, spec, []⟩⟩ := by
  unfold chainBody? at h
  split at h
  · split at h
    · rename_i hc; cases h; exact ⟨_, _, _, _, _, rfl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, rfl⟩
    · cases h
  · cases h

omit [Scalar α] [DecidableEq α] in
theorem secondBody?_inv {n : Node} {b : Body} (h : secondBody? n = some b) :
    ∃ kind t left right spec, n = .graphApply kind [b.seed] [t] .null left right ∧
      (kind = .inner ∨ kind = .optional) ∧ seedBody? (peel left).2 = some (b.seed, b.labels) ∧
      hopCore? b.seed t (peel right).2 = some spec ∧ t ≠ b.seed ∧ b.seedConds = (peel left).1 ∧
      b.hop = some ⟨decide (kind = .optional), spec, (peel right).1⟩ := by
  unfold secondBody? at h
  split at h
  · rename_i kind s t left right
    split at h
    · rename_i hk
      split at h
      · rename_i s' ls spec hsb hhc
        split at h
        · rename_i hc
          obtain ⟨rfl, hts⟩ := hc
          cases h
          exact ⟨kind, t, left, right, spec, rfl, hk, hsb, hhc, hts, rfl, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Row algebra facts -/

def seeds (G : PGraph α) (s : String) (ls : LabelExpr) : List (BRow α) :=
  (G.nodes.filter fun x => labelMatch ls x.label).map fun x => setB emptyRow s (.node x)

def allOk (fs : List (BRow α → Option Bool)) (r : BRow α) : Bool := fs.all fun f => f r == some true

omit [Scalar α] [DecidableEq α] in
@[simp] theorem allOk_nil : allOk (α := α) [] = fun _ => true := rfl

omit [Scalar α] [DecidableEq α] in
@[simp] theorem allOk_cons (f : BRow α → Option Bool) (fs : List (BRow α → Option Bool)) :
    allOk (f :: fs) = fun r => (f r == some true) && allOk fs r := rfl

omit [Scalar α] [DecidableEq α] in
theorem merge_set_self (l : BRow α) (t : String) (v : GVal α) : merge l (setB l t v) [t] = setB l t v := by
  funext x; by_cases hx : x = t <;> simp [merge, setB, hx]

omit [Scalar α] [DecidableEq α] in
theorem restrict_seed (s : String) (v : GVal α) : restrict (setB emptyRow s v) [s] = setB emptyRow s v := by
  funext x; by_cases hx : x = s <;> simp [restrict, setB, emptyRow, hx]

omit [Scalar α] [DecidableEq α] in
theorem merge_empty_seed (s t : String) (v : GVal α) (hts : t ≠ s) :
    merge (setB emptyRow s v) emptyRow [t] = setB emptyRow s v := by
  funext x; by_cases hx : x = t
  · subst hx; simp [merge, setB, emptyRow, hts]
  · simp [merge, hx]

omit [Scalar α] in
theorem expandRow_shape (G : PGraph α) (spec : ExpandSpec) (l : BRow α) :
    ∀ x ∈ expandRow G spec l, ∃ v, x = setB l spec.target v := by
  intro x hx
  unfold expandRow at hx
  split at hx
  · obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hx
    split at he
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp he; exact ⟨_, rfl⟩
    · simp at he
  · simp at hx

theorem filter_true' (l : List β) : l.filter (fun _ => true) = l :=
  List.filter_eq_self.mpr fun _ _ => rfl

theorem flatMap_congr' {l : List β} {f g : β → List γ} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem mapM_some {l : List β} {f : β → Option γ} {g : β → γ} (h : ∀ x ∈ l, f x = some (g x)) :
    l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Stacked filters evaluate as one conjunctive filter. -/
theorem eval_peel (G : PGraph α) (n : Node) (r : BRow α) (fs : List (BRow α → Option Bool))
    (hfs : (peel n).1.mapM denotePred = some fs) :
    eval G n r = (eval G (peel n).2 r).map (·.filter (allOk fs)) := by
  induction n generalizing fs with
  | graphFilter c n ih =>
    simp only [peel, List.mapM_cons] at hfs
    cases hc : denotePred (α := α) c with
    | none => simp [hc] at hfs
    | some f =>
      cases hr : (peel n).1.mapM (denotePred (α := α)) with
      | none => simp [hc, hr] at hfs
      | some fs' =>
        simp only [hc, hr, Option.bind_eq_bind, Option.some_bind, Option.pure_def, Option.some.injEq] at hfs
        subst hfs
        simp only [eval, hc, ih fs' hr, peel]
        cases eval G (peel n).2 r <;> simp only [Option.map_none', Option.map_some', List.filter_filter,
          allOk_cons, Option.bind_eq_bind, Option.some_bind, Option.none_bind, Option.pure_def] <;> rfl
  | _ =>
    simp only [peel, List.mapM_nil, Option.pure_def, Option.some.injEq] at hfs
    subst hfs
    simp only [peel]
    cases h : eval G _ r
    · rfl
    · exact congrArg some (List.filter_eq_self.mpr fun _ _ => rfl).symm

theorem eval_seedBody (G : PGraph α) {n : Node} {s : String} {ls : LabelExpr}
    (h : seedBody? n = some (s, ls)) (r : BRow α) : eval G n r = some (seeds G s ls) := by
  obtain ⟨g, rfl⟩ := seedBody?_inv h
  simp only [eval, true_or, and_self, if_true, List.mapM_cons, List.mapM_nil, applyRows,
    Option.map_some', seeds]
  simp only [reduceCtorEq, false_and, if_false, List.map_map, Function.comp_def]
  have : ∀ x : GNode α, merge emptyRow (setB emptyRow s (.node x)) [s] = setB emptyRow s (.node x) := by
    intro x; funext y; by_cases hy : y = s <;> simp [merge, setB, emptyRow, hy]
  simp [this]

/-- The correlated hop: per seed row, its expansions. -/
theorem eval_hopCore (G : PGraph α) {s t : String} {n : Node} {spec : ExpandSpec}
    (h : hopCore? s t n = some spec) (hs : expandSupported spec = true) (v : GVal α) :
    eval G n (setB emptyRow s v) = some (expandRow G spec (setB emptyRow s v)) := by
  obtain ⟨_, ht, hn | hn⟩ := hopCore?_inv h <;> subst hn
  · simp [eval, hs]
  · simp only [eval, true_or, and_self, if_true, hs, List.mapM_cons, List.mapM_nil, restrict_seed,
      Option.map_some', List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.bind_eq_bind,
      Option.some_bind, Option.pure_def, applyRows, reduceCtorEq, false_and, if_false,
      List.flatten_cons, List.flatten_nil]
    congr 1
    conv => rhs; rw [← List.map_id (expandRow G spec _)]
    apply List.map_congr_left
    intro x hx
    obtain ⟨w, rfl⟩ := expandRow_shape G spec _ x hx
    rw [← ht]; exact merge_set_self _ _ _

/-- Canonical meaning of a recognized pattern body. -/
def bodyRows (G : PGraph α) (b : Body) (fsSeed : List (BRow α → Option Bool)) (hop : Option (Hop × List (BRow α → Option Bool))) :
    List (BRow α) :=
  let ss := (seeds G b.seed b.labels).filter (allOk fsSeed)
  match hop with
  | none => ss
  | some (h, fsHop) => ss.flatMap fun l =>
      let rs := (expandRow G h.spec l).filter (allOk fsHop)
      if h.optional ∧ rs.isEmpty then [l] else rs

theorem eval_body (G : PGraph α) {n : Node} {b : Body} (hb : body? n = some b)
    {fsSeed : List (BRow α → Option Bool)} (hseed : b.seedConds.mapM denotePred = some fsSeed) :
    match b.hop with
    | none => eval G n emptyRow = some (bodyRows G b fsSeed none)
    | some h => ∀ fsHop, h.conds.mapM denotePred = some fsHop → expandSupported h.spec = true →
        h.spec.target ≠ b.seed ∧ h.spec.source = b.seed ∧
          eval G n emptyRow = some (bodyRows G b fsSeed (some (h, fsHop))) := by
  unfold body? at hb
  split at hb
  · -- MATCH (s:L)
    rename_i s ls hsb
    cases hb
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hseed
    subst hseed
    show eval G n emptyRow = some (bodyRows G _ [] none)
    rw [eval_seedBody G hsb]
    simp only [bodyRows, allOk_nil, filter_true']
  · split at hb
    · -- MATCH (s:L)-[:R]->(t:M)
      rename_i b' hcb
      cases hb
      obtain ⟨g, outs, spec, s, ls, rfl, hsrc, hsi, hti, hts, rfl⟩ := chainBody?_inv hcb
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hseed
      subst hseed
      intro fsHop hhop hsup
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hhop
      subst hhop
      refine ⟨hts, hsrc, ?_⟩
      simp only [eval, true_or, and_self, if_true, hsup, List.mapM_cons, List.mapM_nil,
        Option.map_some', Option.bind_eq_bind, Option.some_bind, Option.pure_def, applyRows,
        reduceCtorEq, false_and, if_false, List.flatten_cons, List.flatten_nil, List.append_nil]
      simp only [bodyRows, allOk_nil, filter_true', decide_false, Bool.false_eq_true, false_and,
        if_false, seeds, List.map_flatMap, List.flatMap_map]
      congr 1
      apply flatMap_congr'
      intro x _
      conv => rhs; rw [← List.map_id (expandRow G spec _)]
      apply List.map_congr_left
      intro y hy
      obtain ⟨w, rfl⟩ := expandRow_shape G spec _ y hy
      funext z
      simp only [merge, id]
      split
      · rfl
      · rename_i hz
        have h1 : z ≠ spec.target := fun h => hz (h ▸ hti)
        have h2 : z ≠ s := fun h => hz (h ▸ hsi)
        simp [setB, emptyRow, h1, h2]
    · -- MATCH (s:L) ... [OPTIONAL] MATCH (s)-[:R]->(t:M)
      obtain ⟨kind, t, left, right, spec, rfl, hk, hsb, hhc, hts, hsc, hhop⟩ := secondBody?_inv hb
      rw [hhop]
      intro fsHop hfs hsup
      have ht := (hopCore?_inv hhc).2.1
      refine ⟨by simpa [ht] using hts, (hopCore?_inv hhc).1, ?_⟩
      rw [hsc] at hseed
      have hl := eval_peel G left emptyRow fsSeed hseed
      rw [eval_seedBody G hsb] at hl
      simp only [eval, hk, and_self, if_true, hl, Option.map_some', Option.bind_eq_bind,
        Option.some_bind]
      have per : ∀ l ∈ (seeds G b.seed b.labels).filter (allOk fsSeed),
          (eval G right (restrict l [b.seed])).map (applyRows kind l [t]) =
          some (let rs := (expandRow G spec l).filter (allOk fsHop)
                if decide (kind = .optional) = true ∧ rs.isEmpty then [l] else rs) := by
        intro l hl'
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hl').1
        rw [restrict_seed, eval_peel G right _ fsHop hfs, eval_hopCore G hhc hsup]
        simp only [Option.map_some', Option.some.injEq, applyRows]
        have keep : (List.filter (allOk fsHop) (expandRow G spec (setB emptyRow b.seed (.node x)))).map
            (merge (setB emptyRow b.seed (.node x)) · [t]) =
            List.filter (allOk fsHop) (expandRow G spec (setB emptyRow b.seed (.node x))) := by
          conv => rhs; rw [← List.map_id (List.filter _ _)]
          apply List.map_congr_left
          intro y hy
          obtain ⟨w, rfl⟩ := expandRow_shape G spec _ y (List.mem_filter.mp hy).1
          rw [← ht]; exact merge_set_self _ _ _
        by_cases hopt : kind = .optional
        · subst hopt
          simp only [decide_true, true_and]
          split
          · rw [merge_empty_seed _ _ _ hts]
          · exact keep
        · simp only [hopt, decide_false, Bool.false_eq_true, false_and, if_false, keep]
      rw [mapM_some per]
      simp [bodyRows, List.flatMap]

end CypherLean
