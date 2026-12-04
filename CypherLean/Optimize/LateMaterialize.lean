import CypherLean.Sql
import CypherLean.Proof.WellFormed
import CypherLean.Optimize.JoinElim

/-!
# Verified Late Materialization Out of `WITH RECURSIVE` Loops

Proves that on valid databases with referential integrity (`ValidDb m db` and
`RefIntegrity m db`):

1. **`recTrailStep_eq_lateMat`**: An edge-only recursive trail expansion
   (`recTrailStepKeys`) that carries only key tuples through `WITH RECURSIVE`
   and joins `targetTable` **once** outside the loop produces the exact same
   rows, multiplicities, and order as joining `targetTable` on every hop inside
   the recursion (`recTrailStep`).

2. **`evalReach_eq_edgeOnly`**: Deduplicated reachability (`evalReach`) over a
   referentially intact relationship table produces the exact same rows without
   joining `targetTable` at all (`evalReachEdgeOnly`), projecting `far` keys
   directly from `edgeTable`.

`Render.lean` uses `lateMatTrail m et near far tt tk` to emit late-materialized
`WITH RECURSIVE` CTEs for `recTrail`, `magicRecTrail`, and `reach`.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-- Check whether `(et, near, far, tt, tk)` is a referentially intact edge-to-target
relationship in `m` with unique target node keys, so every edge's `far` endpoint
matches a unique row in `tt` on `tk`. -/
def lateMatTrail (m : Mapping) (et : String) (near far : List String)
    (tt : String) (tk : List String) : Bool :=
  if !(m.nodes.map (·.label)).Nodup then false
  else
    m.edges.any fun em =>
      em.table == et &&
      m.nodes.any fun nm =>
        nm.table == tt && nm.key == tk && !nm.key.isEmpty &&
        ((nm.label == em.targetLabel && em.sourceKey == near && em.targetKey == far) ||
         (nm.label == em.sourceLabel && em.targetKey == near && em.sourceKey == far))

section
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Tag a target row with `"t."` column prefixes, matching `recTrailStep`. -/
def tagTargetRow (tr : Row α) : Row α :=
  fun c => match c.data with | 't' :: '.' :: rest => tr ⟨rest⟩ | _ => none

/-- Edge-only recursive trail step returning only the reached key tuples (no `targetTable` join). -/
def recTrailStepKeys (edges : List (Row α)) (near far edgeId : List String) :
    Nat → List (Option α) → List (List (Option α)) → List (List (Option α))
  | 0, _, _ => []
  | 1, curKey, usedIds =>
    edges.flatMap fun er =>
      let eid := edgeId.map er
      if keyEq curKey (near.map er) && !usedIds.contains eid then
        [far.map er]
      else []
  | k + 2, curKey, usedIds =>
    edges.flatMap fun er =>
      let eid := edgeId.map er
      if keyEq curKey (near.map er) && !usedIds.contains eid then
        recTrailStepKeys edges near far edgeId (k + 1) (far.map er) (usedIds ++ [eid])
      else []

/-- Late-materialized trail expansion: traverse edges on keys only, then join `targets` once. -/
def recTrailStepLateMat (edges targets : List (Row α)) (near far edgeId targetKey : List String)
    (k : Nat) (curKey : List (Option α)) (usedIds : List (List (Option α))) : List (Row α) :=
  (recTrailStepKeys edges near far edgeId k curKey usedIds).flatMap fun dstKey =>
    (targets.filter fun tr => keyEq dstKey (targetKey.map tr)).map tagTargetRow

/-- Edge-only reachability step (no `targetTable` join). -/
def reachStepKeys (edges : List (Row α)) (near far : List String)
    (frontier : List (List (Option α))) : List (List (Option α)) :=
  uniqueBy id (frontier ++ frontier.flatMap fun curKey =>
    edges.flatMap fun er =>
      if keyEq curKey (near.map er) then [far.map er] else [])

def reachFromNKeys (edges : List (Row α)) (near far : List String)
    (srcKey : List (Option α)) : Nat → List (List (Option α))
  | 0 =>
    uniqueBy id (edges.flatMap fun er =>
      if keyEq srcKey (near.map er) then [far.map er] else [])
  | n + 1 => reachStepKeys edges near far (reachFromNKeys edges near far srcKey n)

/-- Edge-only deduplicated reachability (no `targetTable` join). -/
def evalReachEdgeOnly (edges : List (Row α)) (near far targetKey : List String)
    (srcKey : List (Option α)) : List (Row α) :=
  if srcKey.any Option.isNone || srcKey.isEmpty then []
  else (reachFromNKeys edges near far srcKey edges.length).map (reachRow targetKey)

/-- On a valid database with referential integrity, `lateMatTrail` guarantees every edge row
in `db et` matches a unique target row in `db tt` on `far = tk`. -/
theorem lateMatTrail_unique_target {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db)
    {et tt : String} {near' far' tk : List String}
    (h : lateMatTrail m et near' far' tt tk = true) :
    ∀ er ∈ db et, ∃ tr ∈ db tt,
      (db tt).filter (fun r => keyEq (far'.map er) (tk.map r)) = [tr] ∧
      tk.map tr = far'.map er := by
  unfold lateMatTrail at h
  by_cases hnd : (m.nodes.map (·.label)).Nodup
  · simp only [hnd, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, Bool.or_eq_true] at h
    obtain ⟨em, hem, rfl, nm, hnm, ⟨⟨rfl, rfl⟩, _⟩, hdir⟩ := h
    intro er her
    have hri := href em hem er her
    have htr_ex : ∃ tr ∈ db nm.table, keyEq (nm.key.map tr) (far'.map er) = true := by
      rcases hdir with ⟨⟨hlbl, rfl⟩, rfl⟩ | ⟨⟨hlbl, rfl⟩, rfl⟩
      · obtain ⟨nt, hnt, hnt_lbl, tr, htr, hkeq⟩ := hri.2
        have heq : nt = nm := unique_node_by_label hnd hnt hnm (by rw [hnt_lbl, hlbl])
        subst heq; exact ⟨tr, htr, hkeq⟩
      · obtain ⟨ns, hns, hns_lbl, tr, htr, hkeq⟩ := hri.1
        have heq : ns = nm := unique_node_by_label hnd hns hnm (by rw [hns_lbl, hlbl])
        subst heq; exact ⟨tr, htr, hkeq⟩
    obtain ⟨tr, htr_mem, hkeq⟩ := htr_ex
    have hmap_eq : nm.key.map tr = far'.map er := ((keyEq_eq_iff _ _).mp hkeq).1
    have hpw := (hv.1 nm hnm).2
    refine ⟨tr, htr_mem, ?_, hmap_eq⟩
    have hfilt_unique : ∀ (rows : List (Row α)),
        rows.Pairwise (fun r₁ r₂ => nm.key.map r₁ ≠ nm.key.map r₂) →
        tr ∈ rows →
        rows.filter (fun r => keyEq (far'.map er) (nm.key.map r)) = [tr] := by
      intro rows hpw' hmem'
      induction rows with
      | nil => cases hmem'
      | cons a rest ih =>
        rw [List.pairwise_cons] at hpw'
        simp only [List.filter_cons]
        rcases List.mem_cons.mp hmem' with rfl | hmem''
        · have hself : keyEq (far'.map er) (nm.key.map tr) = true := by
            rw [keyEq_symm]; exact hkeq
          simp only [hself, ↓reduceIte]
          congr 1
          rw [List.filter_eq_nil_iff]
          intro r hr hkr
          have hreq := ((keyEq_eq_iff _ _).mp hkr).1
          exact hpw'.1 r hr (hmap_eq.trans hreq)
        · have ha : keyEq (far'.map er) (nm.key.map a) = false := by
            cases hka : keyEq (far'.map er) (nm.key.map a) with
            | false => rfl
            | true =>
              exfalso
              have hareq := ((keyEq_eq_iff _ _).mp hka).1
              exact hpw'.1 tr hmem'' (hareq.symm.trans hmap_eq.symm)
          simp only [ha, Bool.false_eq_true, ↓reduceIte]
          exact ih hpw'.2 hmem''
    exact hfilt_unique (db nm.table) hpw htr_mem
  · simp [hnd] at h

/-- **`recTrailStep_eq_lateMat`**: Edge-only recursion with a single outer target join
produces the exact same rows, multiplicities, and order as joining `targets` at every hop. -/
theorem recTrailStep_eq_lateMat {edges targets : List (Row α)} {near far eid tk : List String}
    (huniq : ∀ er ∈ edges, ∃ tr ∈ targets,
      targets.filter (fun r => keyEq (far.map er) (tk.map r)) = [tr] ∧
      tk.map tr = far.map er) :
    ∀ (k : Nat) (curKey : List (Option α)) (usedIds : List (List (Option α))),
      recTrailStep edges targets near far eid tk k curKey usedIds =
      recTrailStepLateMat edges targets near far eid tk k curKey usedIds
  | 0, _, _ => rfl
  | 1, curKey, usedIds => by
    simp only [recTrailStep, recTrailStepLateMat, recTrailStepKeys, List.flatMap_assoc]
    apply flatMap_congr'
    intro er _
    split
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
    · simp
  | k + 2, curKey, usedIds => by
    simp only [recTrailStep, recTrailStepLateMat, recTrailStepKeys, List.flatMap_assoc]
    apply flatMap_congr'
    intro er her
    split
    · obtain ⟨tr, _, hfilt, hmap⟩ := huniq er her
      rw [hfilt, List.flatMap_cons, List.flatMap_nil, List.append_nil, hmap]
      exact recTrailStep_eq_lateMat huniq (k + 1) (far.map er) (usedIds ++ [eid.map er])
    · simp

/-- **`reachStep_eq_edgeOnly`**: One step of reachability without joining `targets` equals
`reachStep` under referential integrity. -/
theorem reachStep_eq_edgeOnly {edges targets : List (Row α)} {near far tk : List String}
    (huniq : ∀ er ∈ edges, ∃ tr ∈ targets,
      targets.filter (fun r => keyEq (far.map er) (tk.map r)) = [tr] ∧
      tk.map tr = far.map er)
    (frontier : List (List (Option α))) :
    reachStep edges targets near far tk frontier = reachStepKeys edges near far frontier := by
  simp only [reachStep, reachStepKeys]
  congr 2
  apply flatMap_congr'; intro curKey _
  apply flatMap_congr'; intro er her
  split
  · obtain ⟨tr, _, hfilt, hmap⟩ := huniq er her
    rw [hfilt]; simp [hmap]
  · rfl

private theorem reachFromN_eq_edgeOnly {edges targets : List (Row α)} {near far tk : List String}
    (huniq : ∀ er ∈ edges, ∃ tr ∈ targets,
      targets.filter (fun r => keyEq (far.map er) (tk.map r)) = [tr] ∧
      tk.map tr = far.map er)
    (srcKey : List (Option α)) :
    ∀ n : Nat, reachFromN edges targets near far tk srcKey n = reachFromNKeys edges near far srcKey n
  | 0 => by
    simp only [reachFromN, reachFromNKeys]
    congr 1
    apply flatMap_congr'; intro er her
    split
    · obtain ⟨tr, _, hfilt, hmap⟩ := huniq er her
      rw [hfilt]; simp [hmap]
    · rfl
  | n + 1 => by
    simp only [reachFromN, reachFromNKeys, reachFromN_eq_edgeOnly huniq srcKey n]
    exact reachStep_eq_edgeOnly huniq _

/-- **`evalReach_eq_edgeOnly`**: Deduplicated reachability needs no `targetTable` join at all
on valid databases with referential integrity. -/
theorem evalReach_eq_edgeOnly {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db)
    {et : String} {near far : List String} {tt : String} {tk : List String}
    (h : lateMatTrail m et near far tt tk = true) (srcKey : List (Option α)) :
    evalReach (db et) (db tt) near far tk srcKey =
    evalReachEdgeOnly (db et) near far tk srcKey := by
  have huniq := lateMatTrail_unique_target hv href h
  unfold evalReach evalReachEdgeOnly
  split
  · rfl
  · simp only [reachFromN_eq_edgeOnly huniq]

end

end CypherLean.Sql
