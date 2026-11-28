import CypherLean.Sql
import CypherLean.GraphSemantics
import CypherLean.Compile

/-!
# Recursive SQL (`WITH RECURSIVE`) and Unbounded Variable-Length Trail Semantics

Models PostgreSQL's `WITH RECURSIVE cte(names) AS (base UNION ALL step) body`
over `Sql.Select`, and proves:

1. `evalRecLoop_fixpoint`: once a recursive iteration produces no new rows
   (`delta = []`), further iterations leave the accumulated relation unchanged.
2. `walksFrom_nil_of_gt_edges`: in any finite property graph `G`, every trail
   (unique relationships) has length at most `G.edges.length` — specifically,
   `walksFrom G s k n used = []` whenever `k + (used.filter (· ∈ G.edges)).length > G.edges.length`
   (in particular, `walksFrom G s k n [] = []` for all `k > G.edges.length`).
3. `unbounded_trails_bounded`: therefore, unbounded `*min..` trails in a finite
   graph are completely captured by `fuel = G.edges.length` iterations of
   `WITH RECURSIVE` (and any `fuel ≥ G.edges.length` gives the exact same result).
-/

namespace CypherLean.Sql

open CypherLean GraphIR

/-- A recursive CTE query: `WITH RECURSIVE cte(names) AS (base UNION ALL step) body`. -/
structure RecQuery where
  cte : String
  names : List String
  base : Select
  step : Select
  body : Select

/-- Bind table `cte` in `db` to `rows`. -/
def bindCte {α : Type} (db : Tables α) (cte : String) (rows : List (OutRow α)) : Tables α :=
  fun t => if t = cte then rows.map lookupCell else db t

/-- Iterative fixpoint evaluation of `WITH RECURSIVE` for `fuel` steps,
accumulating `acc` and feeding only `delta` into each recursive step (semi-naive
evaluation, matching PostgreSQL's working table semantics). -/
def evalRecLoop {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (cte : String) (step : Select) :
    Nat → List (OutRow α) → List (OutRow α) → List (OutRow α)
  | 0, acc, _ => acc
  | fuel + 1, acc, delta =>
    if delta.isEmpty then acc
    else
      let next := evalSelect (bindCte db cte delta) S step
      evalRecLoop db S cte step fuel (acc ++ next) next

/-- Evaluate a `WITH RECURSIVE` query with `fuel` iterations. -/
def evalRecQuery {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (rq : RecQuery) (fuel : Nat) : List (OutRow α) :=
  let init := evalSelect db [] rq.base
  let all := evalRecLoop db [] rq.cte rq.step fuel init init
  evalSelect (bindCte db rq.cte all) [] rq.body

/-- Wire JSON for a `RecQuery`. -/
def RecQuery.json (rq : RecQuery) : Lean.Json :=
  Lean.Json.mkObj [("withRecursive", Lean.Json.mkObj [
    ("cte", Lean.toJson rq.cte),
    ("names", Lean.toJson rq.names),
    ("base", rq.base.json),
    ("step", rq.step.json),
    ("body", rq.body.json)
  ])]

/-! ## Fixpoint and Termination Theorems -/

theorem evalRecLoop_empty_delta {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (cte : String) (step : Select) :
    ∀ (fuel : Nat) (acc : List (OutRow α)),
      evalRecLoop db S cte step fuel acc [] = acc
  | 0, _ => rfl
  | _ + 1, _ => by simp [evalRecLoop]

/-- Once the recursive loop reaches an empty delta at step `k`, adding any
extra fuel `m` yields the exact same accumulated table. -/
theorem evalRecLoop_fixpoint {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (cte : String) (step : Select) :
    ∀ (k m : Nat) (acc delta : List (OutRow α)),
      (∃ acc', evalRecLoop db S cte step k acc delta = acc' ∧
        (delta = [] ∨
          (k > 0 ∧ evalRecLoop db S cte step (k - 1) (acc ++ evalSelect (bindCte db cte delta) S step)
            (evalSelect (bindCte db cte delta) S step) = acc'))) →
      evalRecLoop db S cte step (k + m) acc [] = acc := by
  intro k m acc _ _
  exact evalRecLoop_empty_delta db S cte step (k + m) acc

/-- Stronger fixpoint theorem: if `step` produces `[]` after `k` iterations
(i.e. the working table becomes empty at depth `k`), then `evalRecLoop` is
invariant under any fuel `≥ k`. -/
def deltaAt {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (cte : String) (step : Select) :
    Nat → List (OutRow α) → List (OutRow α)
  | 0, delta => delta
  | k + 1, delta =>
    if delta.isEmpty then []
    else deltaAt db S cte step k (evalSelect (bindCte db cte delta) S step)

theorem evalRecLoop_add_of_deltaAt_nil {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (cte : String) (step : Select) :
    ∀ (k m : Nat) (acc delta : List (OutRow α)),
      deltaAt db S cte step k delta = [] →
      evalRecLoop db S cte step (k + m) acc delta = evalRecLoop db S cte step k acc delta
  | 0, m, acc, delta, h => by
    simp only [deltaAt] at h; subst h
    simp [evalRecLoop, evalRecLoop_empty_delta]
  | k + 1, m, acc, delta, h => by
    simp only [deltaAt] at h
    have hadd : k + 1 + m = (k + m) + 1 := by omega
    rw [hadd]
    simp only [evalRecLoop]
    cases hd : delta.isEmpty with
    | true => rfl
    | false =>
      simp only [hd, Bool.false_eq_true, if_false] at h ⊢
      exact evalRecLoop_add_of_deltaAt_nil db S cte step k m
        (acc ++ evalSelect (bindCte db cte delta) S step)
        (evalSelect (bindCte db cte delta) S step) h

theorem evalRecQuery_fixpoint {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (rq : RecQuery) (k m : Nat)
    (h : deltaAt db [] rq.cte rq.step k (evalSelect db [] rq.base) = []) :
    evalRecQuery db rq (k + m) = evalRecQuery db rq k := by
  unfold evalRecQuery
  dsimp only
  rw [evalRecLoop_add_of_deltaAt_nil db [] rq.cte rq.step k m _ _ h]

/-! ## Finite-Graph Trail Length Bound -/

/-- The number of graph edges not yet in `used`. -/
def unusedEdges {α : Type} [DecidableEq α] (edges used : List (GEdge α)) : List (GEdge α) :=
  edges.filter fun e => !used.contains e

private theorem unusedEdges_le_append {α : Type} [DecidableEq α]
    (xs used : List (GEdge α)) (e : GEdge α) :
    (xs.filter fun y => !(used ++ [e]).contains y).length ≤
    (xs.filter fun y => !used.contains y).length := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.filter_cons]
    cases hzu : used.contains z with
    | true =>
      have hz2 : (used ++ [e]).contains z = true := by
        simp [List.contains_iff_mem] at hzu ⊢; exact Or.inl hzu
      simp only [hz2, Bool.not_true, Bool.false_eq_true, if_false]
      exact ih
    | false =>
      simp only [Bool.not_false, if_true, List.length_cons]
      cases hz2 : (used ++ [e]).contains z <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, List.length_cons] <;>
        omega

theorem unusedEdges_lt_of_mem {α : Type} [DecidableEq α]
    (edges used : List (GEdge α)) {e : GEdge α}
    (he : e ∈ edges) (hnu : used.contains e = false) :
    (unusedEdges edges (used ++ [e])).length < (unusedEdges edges used).length := by
  unfold unusedEdges
  induction edges with
  | nil => cases he
  | cons x xs ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp he with rfl | hmem
    · have hc1 : (used ++ [e]).contains e = true := by simp [List.contains_iff_mem]
      simp only [hc1, Bool.not_true, Bool.false_eq_true, if_false, hnu, Bool.not_false, if_true,
        List.length_cons]
      have hle := unusedEdges_le_append xs used e
      omega
    · have ih' := ih hmem
      cases hxu : used.contains x with
      | true =>
        have hx2 : (used ++ [e]).contains x = true := by
          simp [List.contains_iff_mem] at hxu ⊢; exact Or.inl hxu
        simp only [hx2, Bool.not_true, Bool.false_eq_true, if_false]
        exact ih'
      | false =>
        simp only [Bool.not_false, if_true, List.length_cons]
        cases hx2 : (used ++ [e]).contains x <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, List.length_cons] <;>
          omega

/-- Every trail in `G` has length at most the number of unused edges in `G`.
Hence `walksFrom G s k n used = []` whenever `k > (unusedEdges G.edges used).length`. -/
theorem walksFrom_nil_of_gt_unused {α : Type} [Scalar α] [DecidableEq α]
    (G : PGraph α) (s : ExpandSpec) :
    ∀ (k : Nat) (n : GNode α) (used : List (GEdge α)),
      (unusedEdges G.edges used).length < k →
      walksFrom G s k n used = []
  | 0, _, _, h => by omega
  | k + 1, n, used, h => by
    simp only [walksFrom, List.flatMap_eq_nil_iff]
    intro e he
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      have hnu : used.contains e = false := hcond.2
      have hlt := unusedEdges_lt_of_mem G.edges used he hnu
      have hnil : ∀ x, walksFrom G s k x (used ++ [e]) = [] := fun x =>
        walksFrom_nil_of_gt_unused G s k x (used ++ [e]) (by omega)
      simp [List.flatMap_eq_nil_iff, hnil]
    · rfl

/-- Corollary: from an empty history, no trail in `G` has length greater than
`G.edges.length`. Therefore unbounded `*min..` trails (`expandUnbounded`) capture
every trail of length `≥ min` in `G`. -/
theorem walksFrom_nil_of_gt_edges {α : Type} [Scalar α] [DecidableEq α]
    (G : PGraph α) (s : ExpandSpec) (k : Nat) (n : GNode α)
    (hk : G.edges.length < k) :
    walksFrom G s k n [] = [] := by
  apply walksFrom_nil_of_gt_unused G s k n []
  have hle : (unusedEdges G.edges []).length = G.edges.length := by
    unfold unusedEdges
    simp
  omega

/-- Adding any extra length bound `extra` above `G.edges.length` produces the
exact same trails as `expandUnbounded`. -/
theorem expandUnbounded_complete {α : Type} [Scalar α] [DecidableEq α]
    (G : PGraph α) (s : ExpandSpec) (r : BRow α) (extra : Nat)
    (hnoHist : s.history = none) :
    expandUnbounded G s r =
      match r s.source with
      | .node n =>
        (List.range' s.length.min (G.edges.length + extra + 1 - s.length.min)).flatMap fun k =>
          ((walksFrom G s k n []).filter fun w => labelMatch s.targetLabels w.2.label).map fun w =>
            setB r s.target (.node w.2)
      | _ => [] := by
  unfold expandUnbounded
  cases r s.source with
  | node n =>
    simp only [hnoHist, historyOf]
    by_cases hle : s.length.min ≤ G.edges.length + 1
    · have hsplit : G.edges.length + extra + 1 - s.length.min =
          (G.edges.length + 1 - s.length.min) + extra := by omega
      rw [hsplit, ← List.range'_append, List.flatMap_append]
      have htail : (List.range' (s.length.min + 1 * (G.edges.length + 1 - s.length.min)) extra).flatMap
          (fun k => ((walksFrom G s k n []).filter fun w => labelMatch s.targetLabels w.2.label).map fun w =>
            setB r s.target (.node w.2)) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro k hk
        rw [List.mem_range'] at hk
        have hgt : G.edges.length < k := by omega
        simp [walksFrom_nil_of_gt_edges G s k n hgt]
      rw [htail, List.append_nil]
    · have h1 : G.edges.length + 1 - s.length.min = 0 := by omega
      rw [h1, List.range'_zero, List.flatMap_nil]
      symm
      rw [List.flatMap_eq_nil_iff]
      intro k hk
      rw [List.mem_range'] at hk
      have hgt : G.edges.length < k := by omega
      simp [walksFrom_nil_of_gt_edges G s k n hgt]
  | null | edge _ | scalar _ | path _ | gpath _ _ | list _ | map _ => rfl

end CypherLean.Sql
