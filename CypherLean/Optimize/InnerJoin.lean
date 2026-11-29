import CypherLean.Optimize.MagicSets

/-!
# Placing inner join predicates

The SQL renderer consumes a physical FROM plan. Its entries retain the original
positions, and an ordinary item with nonempty join predicates becomes an
`INNER JOIN ... ON`. A WHERE conjunct can move to an inner join when it uses
both sides and all of its columns are available at that point.
-/

namespace CypherLean.Sql

open CypherLean

private def readsLeft (lvl pos : Nat) : Expr → Bool
  | .col l p _ => l == lvl && p < pos
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    readsLeft lvl pos a || readsLeft lvl pos b
  | .not a | .isNull a | .isNotNull a | .abs a => readsLeft lvl pos a
  | _ => false

private def joinPredicate (lvl pos : Nat) (e : Expr) : Bool :=
  e.noPosFrom lvl (pos + 1) && !e.noPosFrom lvl pos && readsLeft lvl pos e && seedFilterSafe e

/-- Each FROM entry is paired with the conjuncts placed in its ON clause.
Existing left joins carry their own ON condition and receive no extra conjuncts. -/
def placeJoinPredicates (lvl : Nat) : Nat → List From → List Expr →
    List (From × List Expr) × List Expr
  | _, [], filter => ([], filter)
  | pos, .item i :: rest, filter =>
    let joins := filter.filter (joinPredicate lvl pos)
    let residual := filter.filter (fun e => !joinPredicate lvl pos e)
    let (froms, where_) := placeJoinPredicates lvl (pos + 1) rest residual
    ((.item i, joins) :: froms, where_)
  | pos, .leftJoin is on :: rest, filter =>
    let (froms, where_) := placeJoinPredicates lvl (pos + is.length) rest filter
    ((.leftJoin is on, []) :: froms, where_)

/-- Split conjunctions before deciding where each predicate can be placed. -/
def planJoinPredicates (lvl : Nat) (froms : List From) (filter : List Expr) :
    List (From × List Expr) × List Expr :=
  placeJoinPredicates lvl 0 froms (simplifyFilters filter)

section
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Physical FROM semantics. Both ON and WHERE keep exactly the rows for
which their predicates evaluate to true under SQL three-valued logic. -/
def evalJoinedFroms (db : Tables α) (S : Stack α) :
    List (From × List Expr) → List (Level α) → List (Level α)
  | [], acc => acc
  | (f, on) :: rest, acc =>
    evalJoinedFroms db S rest ((evalFroms db S [f] acc).filter fun lv =>
      holdsAll db (S ++ [lv]) on)

private theorem holdsAll_partition (db : Tables α) (S : Stack α) (p : Expr → Bool) :
    ∀ es : List Expr, holdsAll db S es =
      (holdsAll db S (es.filter p) && holdsAll db S (es.filter fun e => !p e))
  | [] => rfl
  | e :: es => by
    cases h : p e <;> simp [List.filter_cons, h, holdsAll, holdsAll_partition db S p es,
      Bool.and_assoc, Bool.and_left_comm]

private theorem holdsAll_prefix (db : Tables α) (S : Stack α) (lv ext : Level α) :
    ∀ es : List Expr, (∀ e ∈ es, e.noPosFrom S.length lv.length = true) →
      holdsAll db (S ++ [lv ++ ext]) es = holdsAll db (S ++ [lv]) es
  | [], _ => rfl
  | e :: es, h => by
    simp only [holdsAll, evalExpr_noPosFrom db S lv ext e (h e (List.mem_cons_self ..)),
      holdsAll_prefix db S lv ext es (fun x hx => h x (List.mem_cons_of_mem e hx))]

private theorem placeJoinPredicates_sound_aux (db : Tables α) (S : Stack α) :
    ∀ (froms : List From) (pos : Nat) (acc : List (Level α)) (filter : List Expr),
      (∀ lv ∈ acc, lv.length = pos) →
      let plan := placeJoinPredicates S.length pos froms filter
      (evalJoinedFroms db S plan.1 acc).filter (fun lv => holdsAll db (S ++ [lv]) plan.2) =
        (evalFroms db S froms acc).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
  intro froms
  induction froms with
  | nil => intro pos acc filter _; rfl
  | cons f rest ih =>
    intro pos acc filter hacc
    cases f with
    | leftJoin is on =>
      let next := evalFroms db S [.leftJoin is on] acc
      have hnext : ∀ lv ∈ next, lv.length = pos + is.length := by
        intro lv h
        simpa [next, width, From.width, evalFroms] using
          evalFroms_width_eq db S [.leftJoin is on] pos acc hacc lv h
      simp only [placeJoinPredicates, evalJoinedFroms, holdsAll]
      rw [List.filter_eq_self.mpr (fun _ _ => rfl), ih (pos + is.length) next filter hnext]
      rfl
    | item i =>
      let next := evalFroms db S [.item i] acc
      let p := joinPredicate S.length pos
      let joins := filter.filter p
      let where_ := filter.filter fun e => !p e
      let keep (lv : Level α) := holdsAll db (S ++ [lv]) joins
      have hnext : ∀ lv ∈ next, lv.length = pos + 1 := by
        intro lv h
        simpa [next, width, From.width, evalFroms] using
          evalFroms_width_eq db S [.item i] pos acc hacc lv h
      change (evalJoinedFroms db S (placeJoinPredicates S.length (pos + 1) rest where_).1
        (next.filter keep)).filter
          (fun lv => holdsAll db (S ++ [lv]) (placeJoinPredicates S.length (pos + 1) rest where_).2) =
        (evalFroms db S rest next).filter (fun lv => holdsAll db (S ++ [lv]) filter)
      rw [ih (pos + 1) (next.filter keep) where_ (fun lv h => hnext lv (List.mem_filter.mp h).1)]
      rw [evalFroms_filter_comm db S rest keep next]
      · rw [List.filter_filter]
        apply List.filter_congr
        intro lv _
        simpa only [keep, joins, where_, Bool.and_comm] using
          (holdsAll_partition db (S ++ [lv]) p filter).symm
      · intro lv h ext
        apply holdsAll_prefix
        intro e he
        have he' := (List.mem_filter.mp he).2
        rw [hnext lv h]
        simp only [p, joinPredicate, Bool.and_eq_true] at he'
        exact he'.1.1.1

/-- Join placement preserves every WHERE-filtered FROM row, including its
multipity and modeled order, at any nesting level. The rest of SELECT can
consume exactly the same list for grouping, projection, sorting and slicing. -/
theorem placeJoinPredicates_sound (db : Tables α) (S : Stack α) (froms : List From)
    (filter : List Expr) :
    let plan := placeJoinPredicates S.length 0 froms filter
    (evalJoinedFroms db S plan.1 [[]]).filter (fun lv => holdsAll db (S ++ [lv]) plan.2) =
      (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) :=
  placeJoinPredicates_sound_aux db S froms 0 [[]] filter (by simp)

theorem planJoinPredicates_sound (db : Tables α) (S : Stack α) (froms : List From)
    (filter : List Expr) :
    let plan := planJoinPredicates S.length froms filter
    (evalJoinedFroms db S plan.1 [[]]).filter (fun lv => holdsAll db (S ++ [lv]) plan.2) =
      (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
  simp only [planJoinPredicates]
  rw [placeJoinPredicates_sound]
  simp only [holdsAll_simplifyFilters]

end

end CypherLean.Sql
