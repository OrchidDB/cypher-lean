import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Optimize.NotNullFold

/-!
# Unified Derived Plan Properties (`cost.metadata`)

Derives and propagates relational plan properties bottom-up through SQL queries:

- `uniqueKeys` — sets of output column names that uniquely identify rows
- `nonNullCols` — output columns guaranteed non-NULL
- `constCols` — output columns guaranteed equal to a constant literal
- `functionalDeps` — functional dependencies `det → dep` among output columns
- `providedOrder` — output sort order `(col, asc)`
- `maxRows` — upper bound on output row count (e.g. `some 0`, `some 1` for ungrouped
  aggregates, `some k` for `LIMIT k`)

Soundness (`deriveQueryProps_sound`) is proved under `ValidDb m db` and `NotNullDb m db`.
A verified consumer pass `propsSimplify` uses these properties to drop redundant `DISTINCT`
clauses and fold provably empty (`maxRows = some 0`) subqueries, with `propsSimplify_sound`
and `propsSimplify_outputNames`.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-- Unified derived relational properties for a SQL plan node. -/
structure PlanProps where
  /-- Sets of output column names that uniquely identify rows. -/
  uniqueKeys : List (List String) := []
  /-- Output columns guaranteed non-NULL. -/
  nonNullCols : List String := []
  /-- Output columns guaranteed equal to a constant literal. -/
  constCols : List (String × Lit) := []
  /-- Functional dependencies `det → dep` among output columns. -/
  functionalDeps : List (List String × String) := []
  /-- Output sort order `(col, asc)`. -/
  providedOrder : List (String × Bool) := []
  /-- Upper bound on output row count. -/
  maxRows : Option Nat := none
  deriving Repr, DecidableEq

/-! ## Internal helpers -/

/-- Decidable check that a list of strings has no duplicates. -/
private def pp_nodupStrings : List String → Bool
  | [] => true
  | s :: rest => !rest.contains s && pp_nodupStrings rest

/-- Check whether every `UNION ALL` in `q` has matching branch arities so every
evaluated row has exact column names `q.outputNames`. -/
private def pp_rowNamesExact : Select → Bool
  | .mk .. => true
  | .unionAll names a b =>
    names.length == a.outputNames.length &&
    names.length == b.outputNames.length &&
    pp_rowNamesExact a && pp_rowNamesExact b

/-- Collect `(position, item)` for guaranteed inner `FROM` items (skipping `LEFT JOIN`,
whose right-hand items may be NULL-extended). -/
private def pp_innerItems : List From → Nat → List (Nat × Item)
  | [], _ => []
  | .item it :: rest, pos => (pos, it) :: pp_innerItems rest (pos + 1)
  | .leftJoin items _ :: rest, pos => pp_innerItems rest (pos + items.length)

/-- Check whether column `col` of base table `tname` is guaranteed non-NULL by
`NotNullDb` (schema `NOT NULL`) or `ValidDb` (node PK / edge ID). -/
private def pp_isBaseTableNonNull (m : Mapping) (tname col : String) : Bool :=
  isNotNullCol m tname col ||
  m.nodes.any (fun nm => nm.table == tname && nm.key.contains col) ||
  m.edges.any (fun em => em.table == tname && em.id.contains col)

/-- Primary/unique key column lists of base table `tname` declared in `m`. -/
private def pp_baseTableUniqueKeys (m : Mapping) (tname : String) : List (List String) :=
  (m.nodes.filterMap fun nm =>
    if nm.table == tname && !nm.key.isEmpty then some nm.key else none) ++
  (m.edges.filterMap fun em =>
    if em.table == tname && !em.id.isEmpty then some em.id else none)

/-- Extract `(pos, col, lit)` equalities from `WHERE` predicates at level `lvl`. -/
private def pp_filterConstCols (lvl : Nat) : List Expr → List (Nat × String × Lit)
  | [] => []
  | .cmp .eq (.col l p c) (.lit v) :: rest =>
    if l == lvl then (p, c, v) :: pp_filterConstCols lvl rest else pp_filterConstCols lvl rest
  | .cmp .eq (.lit v) (.col l p c) :: rest =>
    if l == lvl then (p, c, v) :: pp_filterConstCols lvl rest else pp_filterConstCols lvl rest
  | _ :: rest => pp_filterConstCols lvl rest

/-- Extract `(pos, col)` non-NULL facts from `WHERE` predicates at level `lvl`. -/
private def pp_filterNonNullCols (lvl : Nat) : List Expr → List (Nat × String)
  | [] => []
  | .cmp .eq (.col l p c) (.lit _) :: rest =>
    if l == lvl then (p, c) :: pp_filterNonNullCols lvl rest else pp_filterNonNullCols lvl rest
  | .cmp .eq (.lit _) (.col l p c) :: rest =>
    if l == lvl then (p, c) :: pp_filterNonNullCols lvl rest else pp_filterNonNullCols lvl rest
  | .isNotNull (.col l p c) :: rest =>
    if l == lvl then (p, c) :: pp_filterNonNullCols lvl rest else pp_filterNonNullCols lvl rest
  | _ :: rest => pp_filterNonNullCols lvl rest

/-- Whether `WHERE` contains a statically false predicate (`FALSE` or `NULL`). -/
private def pp_filterUnsat : List Expr → Bool
  | [] => false
  | .lit (.bool false) :: _ => true
  | .lit .null :: _ => true
  | _ :: rest => pp_filterUnsat rest

/-- Whether a literal is guaranteed to evaluate to a non-NULL scalar under `Scalar`. -/
private def pp_litNonNull : Lit → Bool
  | .bool _ | .int _ | .string _ => true
  | .null | .float _ => false

/-- Whether an aggregate function always returns a non-NULL cell (`aggCells`). -/
private def pp_aggNonNull : AggFn → Bool
  | .countStar | .count | .countDistinct | .sum | .collectList | .collect | .collectDistinct => true
  | .avg | .min | .max => false

/-- Whether an expression always evaluates to a non-NULL cell regardless of row values. -/
private def pp_exprAlwaysNonNull : Expr → Bool
  | .lit v => pp_litNonNull v
  | .countStar | .isNull _ | .isNotNull _ | .exists _ | .array _ => true
  | .agg fn _ => pp_aggNonNull fn
  | _ => false

/-- Find the output column name projecting `.col lvl pos col` in `items`. -/
private def pp_findProjectedCol (lvl pos : Nat) (col : String) : List (Expr × String) → Option String
  | [] => none
  | (.col l p c, outName) :: rest =>
    if l == lvl && p == pos && c == col then some outName
    else pp_findProjectedCol lvl pos col rest
  | _ :: rest => pp_findProjectedCol lvl pos col rest

/-- Map a key column list at `(lvl, pos)` to projected output column names, if all are projected. -/
private def pp_projectKey (lvl pos : Nat) (items : List (Expr × String)) :
    List String → Option (List String)
  | [] => some []
  | c :: cs => do
    let outC ← pp_findProjectedCol lvl pos c items
    let outCs ← pp_projectKey lvl pos items cs
    some (outC :: outCs)

/-- Find an output column name projecting a grouping key expression (`col` or `lit`). -/
private def pp_matchGroupKey (items : List (Expr × String)) : Expr → Option String
  | .col l p c => pp_findProjectedCol l p c items
  | .lit v =>
    match items.find? (fun p => match p.1 with | .lit v' => v' == v | _ => false) with
    | some (_, outName) => some outName
    | none => none
  | _ => none

/-- Map a `GROUP BY` key list to projected output column names, if all keys are projected. -/
private def pp_matchGroupKeys (items : List (Expr × String)) : List Expr → Option (List String)
  | [] => some []
  | k :: ks => do
    let outK ← pp_matchGroupKey items k
    let outKs ← pp_matchGroupKeys items ks
    some (outK :: outKs)

/-- Tighten an optional row-count upper bound by `OFFSET off` and `LIMIT lim`. -/
private def pp_applyWindowMaxRows (off : Nat) (lim : Option Nat) (mx : Option Nat) : Option Nat :=
  let afterOff := mx.map (· - off)
  match lim, afterOff with
  | some n, some m => some (Nat.min m n)
  | some n, none => some n
  | none, m => m

/-- Add two optional row-count upper bounds (for `UNION ALL`). -/
private def pp_addMaxRows : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

/-- Derive `providedOrder` from `ORDER BY` ordinals and output column names. -/
private def pp_orderFromOrdinals (outNames : List String)
    (ord : List (Nat × SortDir × NullsOrder)) : List (String × Bool) :=
  ord.filterMap fun (idx, dir, _) =>
    (outNames[idx]?).map fun col => (col, dir == .asc)

/-- Derive functional dependencies from unique keys and constant columns. -/
private def pp_deriveFDs (outNames : List String) (uniqueKeys : List (List String))
    (constCols : List (String × Lit)) : List (List String × String) :=
  let keyFDs := uniqueKeys.flatMap fun uk =>
    (outNames.filter fun c => !uk.contains c).map fun c => (uk, c)
  let constFDs := constCols.map fun (c, _) => ([], c)
  keyFDs ++ constFDs

/-- Intersect `nonNullCols` across two aligned `UNION ALL` branches. -/
private def pp_unionNonNull (names an bn : List String) (nnA nnB : List String) : List String :=
  ((names.zip an).zip bn).filterMap fun ((nm, na), nb) =>
    if nnA.contains na && nnB.contains nb then some nm else none

/-- Intersect `constCols` across two aligned `UNION ALL` branches. -/
private def pp_unionConstCols (names an bn : List String)
    (ccA ccB : List (String × Lit)) : List (String × Lit) :=
  ((names.zip an).zip bn).filterMap fun ((nm, na), nb) =>
    match ccA.find? (·.1 == na), ccB.find? (·.1 == nb) with
    | some (_, va), some (_, vb) => if va == vb then some (nm, va) else none
    | _, _ => none

/-! ## Bottom-up property derivation -/

/- Derive `PlanProps` for a `Select` evaluated at stack depth `lvl`, together with
`pp_deriveFromsProps` collecting derived-table properties from inner `FROM` items. -/
mutual
def pp_deriveFromsProps (m : Mapping) (lvl : Nat) : List From → Nat → List (Nat × PlanProps)
  | [], _ => []
  | .item (.derived sub) :: rest, pos =>
    (pos, pp_deriveSelectProps m lvl sub) :: pp_deriveFromsProps m lvl rest (pos + 1)
  | .item _ :: rest, pos => pp_deriveFromsProps m lvl rest (pos + 1)
  | .leftJoin items _ :: rest, pos => pp_deriveFromsProps m lvl rest (pos + items.length)

def pp_deriveSelectProps (m : Mapping) (lvl : Nat) : Select → PlanProps
  | .mk d items froms filter grp ord off lim =>
    let outNames := items.map Prod.snd
    let uniqueNames := pp_nodupStrings outNames
    let innerIts := pp_innerItems froms 0
    let innerProps : List (Nat × PlanProps) := pp_deriveFromsProps m lvl froms 0
    let fConsts := pp_filterConstCols lvl filter
    let fNonNull := pp_filterNonNullCols lvl filter
    let isColNonNull (p : Nat) (c : String) : Bool :=
      fNonNull.any (fun (p', c') => p' == p && c' == c) ||
      innerIts.any (fun (p', it) =>
        p' == p && match it with
          | .table tname => pp_isBaseTableNonNull m tname c
          | _ => false) ||
      innerProps.any (fun (p', sp) => p' == p && sp.nonNullCols.contains c)
    let findColConst (p : Nat) (c : String) : Option Lit :=
      match fConsts.find? (fun (p', c', _) => p' == p && c' == c) with
      | some (_, _, v) => some v
      | none =>
        innerProps.findSome? fun (p', sp) =>
          if p' == p then (sp.constCols.find? (·.1 == c)).map Prod.snd else none
    -- Base row-count upper bound from single derived source or unsatisfiable WHERE
    let srcMaxRows : Option Nat :=
      if pp_filterUnsat filter then some 0
      else match froms with
        | [.item (.derived sub)] => (pp_deriveSelectProps m lvl sub).maxRows
        | _ => none
    -- Properties before DISTINCT / ORDER BY / OFFSET / LIMIT
    let preUniqueKeys : List (List String) :=
      match grp with
      | some [] => if uniqueNames then [outNames] else []
      | _ => if !uniqueNames then []
        else match grp with
          | none =>
            match froms with
            | [.item (.table tname)] =>
              (pp_baseTableUniqueKeys m tname).filterMap (pp_projectKey lvl 0 items)
            | [.item (.derived sub)] =>
              (pp_deriveSelectProps m lvl sub).uniqueKeys.filterMap (pp_projectKey lvl 0 items)
            | _ => []
          | some ks =>
            match pp_matchGroupKeys items ks with
            | some outKs => [outKs]
            | none => []
    let nonNullCols : List String :=
      match grp with
      | some [] =>
        if uniqueNames then
          items.filterMap fun (e, n) => if pp_exprAlwaysNonNull e then some n else none
        else []
      | _ =>
        if uniqueNames then
          items.filterMap fun (e, n) =>
            if pp_exprAlwaysNonNull e then some n
            else match e with
              | .col l p c => if l == lvl && isColNonNull p c then some n else none
              | _ => none
        else []
    let constCols : List (String × Lit) :=
      match grp with
      | some [] =>
        if uniqueNames then
          items.filterMap fun (e, n) => match e with | .lit v => some (n, v) | _ => none
        else []
      | _ =>
        if uniqueNames then
          items.filterMap fun (e, n) =>
            match e with
            | .lit v => some (n, v)
            | .col l p c =>
              if l == lvl then (findColConst p c).map (n, ·) else none
            | _ => none
        else []
    let preMaxRows : Option Nat :=
      match grp with
      | some [] => some 1
      | _ => srcMaxRows
    let uksAfterDistinct :=
      if d && uniqueNames then
        if preUniqueKeys.contains outNames then preUniqueKeys else outNames :: preUniqueKeys
      else preUniqueKeys
    let finalMaxRows := pp_applyWindowMaxRows off lim preMaxRows
    let finalUks :=
      if finalMaxRows == some 0 && uksAfterDistinct.isEmpty then [outNames]
      else uksAfterDistinct
    let providedOrder := pp_orderFromOrdinals outNames ord
    let fds := pp_deriveFDs outNames finalUks constCols
    { uniqueKeys := finalUks
      nonNullCols := nonNullCols
      constCols := constCols
      functionalDeps := fds
      providedOrder := providedOrder
      maxRows := finalMaxRows }
  | .unionAll names a b =>
    let pa := pp_deriveSelectProps m lvl a
    let pb := pp_deriveSelectProps m lvl b
    let an := a.outputNames
    let bn := b.outputNames
    let aligned :=
      names.length == an.length && names.length == bn.length &&
      pp_nodupStrings names && pp_nodupStrings an && pp_nodupStrings bn &&
      pp_rowNamesExact a && pp_rowNamesExact b
    let nn := if aligned then pp_unionNonNull names an bn pa.nonNullCols pb.nonNullCols else []
    let cc := if aligned then pp_unionConstCols names an bn pa.constCols pb.constCols else []
    let mx := pp_addMaxRows pa.maxRows pb.maxRows
    let uks := if mx == some 0 then [names] else []
    let fds := pp_deriveFDs names uks cc
    { uniqueKeys := uks
      nonNullCols := nn
      constCols := cc
      functionalDeps := fds
      providedOrder := []
      maxRows := mx }
end

/-- Derive `PlanProps` for a top-level `Select`. -/
def deriveSelectProps (m : Mapping) (s : Select) : PlanProps :=
  pp_deriveSelectProps m 0 s

/-- Derive `PlanProps` for a top-level `Query`. -/
def deriveQueryProps (m : Mapping) (q : Query) : PlanProps :=
  deriveSelectProps m q

/-! ## Semantic soundness predicate -/

/-- Semantic soundness of derived `PlanProps` with respect to evaluated output rows:
- every key in `uniqueKeys` uniquely identifies rows in `rows`
- every column in `nonNullCols` is non-NULL in every row
- every `(col, lit)` in `constCols` equals `Scalar.ofLit lit` in every row
- if `maxRows = some n`, then `rows.length ≤ n` -/
def PropsSound {α : Type} [Scalar α] [DecidableEq α]
    (_m : Mapping) (_db : Tables α) (rows : List (OutRow α)) (p : PlanProps) : Prop :=
  (∀ k ∈ p.uniqueKeys, (rows.map fun r => k.map (lookupCell r)).Nodup) ∧
  (∀ c ∈ p.nonNullCols, ∀ r ∈ rows, (lookupCell r c).isSome = true) ∧
  (∀ cl ∈ p.constCols, ∀ r ∈ rows, lookupCell r cl.1 = Scalar.ofLit cl.2) ∧
  (∀ n, p.maxRows = some n → rows.length ≤ n)

/-! ## Soundness proofs -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem pp_nodupStrings_sound :
    ∀ {xs : List String}, pp_nodupStrings xs = true → xs.Nodup
  | [], _ => .nil
  | s :: rest, h => by
    simp only [pp_nodupStrings, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨by simpa [List.contains_iff_mem] using h.1, pp_nodupStrings_sound h.2⟩

private theorem pp_insertBy_perm {β : Type} (lt : β → β → Bool) (x : β) :
    ∀ l : List β, (insertBy lt x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    simp only [insertBy]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y (pp_insertBy_perm lt x ys)).trans (List.Perm.swap x y ys)

private theorem pp_sortBy_perm {β : Type} (lt : β → β → Bool) (l : List β) :
    (sortBy lt l).Perm l := by
  suffices ∀ acc : List β, (l.foldl (fun a x => insertBy lt x a) acc).Perm (acc ++ l) by
    simpa [sortBy] using this []
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    rw [List.foldl_cons]
    refine (ih (insertBy lt x acc)).trans ?_
    have h1 := List.Perm.append_right xs (pp_insertBy_perm lt x acc)
    refine h1.trans ?_
    have h2 : (x :: acc) ++ xs = x :: (acc ++ xs) := rfl
    rw [h2]
    exact List.perm_middle.symm

private theorem pp_orderRows_perm (ord : List (Nat × SortDir × NullsOrder)) (rows : List (OutRow α)) :
    (orderRows ord rows).Perm rows :=
  pp_sortBy_perm _ rows

private theorem pp_uniqueBy_id_of_nodup {β : Type} [DecidableEq β] :
    ∀ {l : List β}, l.Nodup → uniqueBy id l = l
  | [], _ => rfl
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [uniqueBy]
    have hfalse : xs.any (fun y => decide (id y = id x)) = false := by
      cases h : xs.any (fun y => decide (id y = id x)) with
      | false => rfl
      | true =>
        exfalso
        simp only [List.any_eq_true, id, decide_eq_true_eq] at h
        obtain ⟨y, hy, rfl⟩ := h
        exact hnd.1 hy
    rw [hfalse]
    simp [pp_uniqueBy_id_of_nodup hnd.2]

private theorem pp_nodup_of_map {β γ : Type} (f : β → γ) :
    ∀ {l : List β}, (l.map f).Nodup → l.Nodup
  | [], _ => .nil
  | x :: xs, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    exact List.nodup_cons.mpr ⟨fun hx => hnd.1 (List.mem_map.mpr ⟨x, hx, rfl⟩), pp_nodup_of_map f hnd.2⟩

private theorem pp_nodup_map_take {β γ : Type} (f : β → γ) (n : Nat) {l : List β}
    (h : (l.map f).Nodup) : ((l.take n).map f).Nodup := by
  rw [List.map_take]
  exact h.sublist (List.take_sublist n (l.map f))

private theorem pp_nodup_map_drop {β γ : Type} (f : β → γ) (n : Nat) {l : List β}
    (h : (l.map f).Nodup) : ((l.drop n).map f).Nodup := by
  rw [List.map_drop]
  exact h.sublist (List.drop_sublist n (l.map f))

private theorem pp_nodup_map_window {β γ : Type} (f : β → γ) (off : Nat) (lim : Option Nat)
    {l : List β} (h : (l.map f).Nodup) : ((window off lim l).map f).Nodup := by
  cases lim with
  | none => exact pp_nodup_map_drop f off h
  | some n => exact pp_nodup_map_take f n (pp_nodup_map_drop f off h)

private theorem pp_mem_window {β : Type} {off : Nat} {lim : Option Nat} {l : List β} {x : β}
    (h : x ∈ window off lim l) : x ∈ l := by
  cases lim with
  | none => exact List.mem_of_mem_drop h
  | some n => exact List.mem_of_mem_drop (List.mem_of_mem_take h)

private theorem pp_length_window_le (off : Nat) (lim : Option Nat) {l : List β}
    {mx : Option Nat} (hmx : ∀ k, mx = some k → l.length ≤ k) :
    ∀ n, pp_applyWindowMaxRows off lim mx = some n → (window off lim l).length ≤ n := by
  intro n hn
  cases lim with
  | none =>
    cases mx with
    | none => simp [pp_applyWindowMaxRows] at hn
    | some m =>
      simp only [pp_applyWindowMaxRows, Option.map] at hn
      cases hn
      have hl := hmx m rfl
      simp only [window, List.length_drop]
      omega
  | some k =>
    cases mx with
    | none =>
      simp only [pp_applyWindowMaxRows, Option.map] at hn
      cases hn
      simp only [window, List.length_take]
      exact Nat.min_le_left _ _
    | some m =>
      simp only [pp_applyWindowMaxRows, Option.map] at hn
      cases hn
      have hl := hmx m rfl
      simp only [window, List.length_take, List.length_drop, Nat.min_def]
      split <;> split <;> omega

private theorem pp_evalSelect_row_names (db : Tables α) :
    ∀ (S : Stack α) (q : Select),
      pp_rowNamesExact q = true →
      ∀ r ∈ evalSelect db S q, r.map Prod.fst = q.outputNames
  | S, .mk d items froms filter grp ord off lim, _, r, hr => by
    unfold evalSelect at hr
    have hr1 := (pp_orderRows_perm ord _).mem_iff.mp (pp_mem_window hr)
    have hr2 : r ∈ (match grp with
        | none => ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map fun lv => (lv, [lv])
        | some [] => [(((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).headD [],
            (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)]
        | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks)
            ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)).map fun (g : List (Level α)) => (g.headD [], g)).map
        (fun (p : Level α × List (Level α)) => evalItems db (S ++ [p.1]) p.2 items) := by
      cases d with
      | false => exact hr1
      | true => exact mem_uniqueBy_id.mp hr1
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr2
    exact evalItems_map_fst db (S ++ [p.1]) p.2 items
  | S, .unionAll names a b, hex, r, hr => by
    simp only [pp_rowNamesExact, Bool.and_eq_true, beq_iff_eq] at hex
    obtain ⟨⟨⟨hla, hlb⟩, hexa⟩, hexb⟩ := hex
    simp only [evalSelect, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨ra, hra, rfl⟩ | ⟨rb, hrb, rfl⟩
    · have ha := pp_evalSelect_row_names db S a hexa ra hra
      have hlen : (ra.map Prod.snd).length = names.length := by
        have := congrArg List.length ha
        simp only [List.length_map] at this ⊢
        omega
      simp [Select.outputNames, List.map_fst_zip (by omega : names.length ≤ (ra.map Prod.snd).length)]
    · have hb := pp_evalSelect_row_names db S b hexb rb hrb
      have hlen : (rb.map Prod.snd).length = names.length := by
        have := congrArg List.length hb
        simp only [List.length_map] at this ⊢
        omega
      simp [Select.outputNames, List.map_fst_zip (by omega : names.length ≤ (rb.map Prod.snd).length)]

private theorem pp_evalFroms_innerItems (db : Tables α) (S : Stack α) :
    ∀ (froms : List From) (pos : Nat) (known : List (Nat × Item)) (acc : List (Level α)),
      (∀ lv ∈ acc, lv.length = pos ∧
        ∀ p it, (p, it) ∈ known → ∃ lv0, ∃ r ∈ evalItem db S lv0 it, lv[p]? = some r) →
      ∀ lv ∈ evalFroms db S froms acc,
        ∀ p it, (p, it) ∈ known ++ pp_innerItems froms pos →
          ∃ lv0, ∃ r ∈ evalItem db S lv0 it, lv[p]? = some r
  | [], _, _, _, hacc, lv, hlv => by
    intro p it hmem
    simp only [evalFroms] at hlv
    simp only [pp_innerItems, List.append_nil] at hmem
    exact (hacc lv hlv).2 p it hmem
  | .item it0 :: rest, pos, known, acc, hacc, lv, hlv => by
    simp only [evalFroms, pp_innerItems] at hlv ⊢
    have hnext : ∀ lv' ∈ acc.flatMap (fun lv => (evalItem db S lv it0).map (fun r => lv ++ [r])),
        lv'.length = pos + 1 ∧
        ∀ p it, (p, it) ∈ known ++ [(pos, it0)] →
          ∃ lv0, ∃ r ∈ evalItem db S lv0 it, lv'[p]? = some r := by
      intro lv' hlv'
      obtain ⟨lv0, hlv0, hmap⟩ := List.mem_flatMap.mp hlv'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmap
      have ⟨hlen, hk⟩ := hacc lv0 hlv0
      refine ⟨by simp [hlen], fun p it hpit => ?_⟩
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hpit
      rcases hpit with hpit | ⟨rfl, rfl⟩
      · obtain ⟨lv1, r0, hr0, hget⟩ := hk p it hpit
        have hlt : p < lv0.length := by
          cases hlt' : Nat.decLt p lv0.length with
          | isTrue h => exact h
          | isFalse h =>
            rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
            cases hget
        exact ⟨lv1, r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩
      · exact ⟨lv0, r, hr, by simp [hlen]⟩
    have hrec := pp_evalFroms_innerItems db S rest (pos + 1) (known ++ [(pos, it0)]) _ hnext lv hlv
    intro p it hmem
    apply hrec p it
    simpa [List.append_assoc] using hmem
  | .leftJoin items on :: rest, pos, known, acc, hacc, lv, hlv => by
    simp only [evalFroms, pp_innerItems] at hlv ⊢
    have hcross : ∀ (its : List Item) (n : Nat) (a : List (Level α)),
        (∀ e ∈ a, e.length = n ∧
          ∀ p it, (p, it) ∈ known → ∃ lv0, ∃ r ∈ evalItem db S lv0 it, e[p]? = some r) →
        ∀ e ∈ crossItems db S its a,
          e.length = n + its.length ∧
          ∀ p it, (p, it) ∈ known → ∃ lv0, ∃ r ∈ evalItem db S lv0 it, e[p]? = some r := by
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
          refine ⟨by simp [hlen0], fun p it' hpit => ?_⟩
          obtain ⟨lv1, r0, hr0, hget⟩ := hk0 p it' hpit
          have hlt : p < e0.length := by
            cases hlt' : Nat.decLt p e0.length with
            | isTrue h => exact h
            | isFalse h =>
              rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
              cases hget
          exact ⟨lv1, r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩) e he
        exact ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep.1, hstep.2⟩
    have hnext : ∀ lv' ∈ acc.flatMap (fun lv =>
        let ms := (crossItems db S items [lv]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] on)
        if ms.isEmpty then [lv ++ items.map fun _ => nullRow] else ms),
        lv'.length = pos + items.length ∧
        ∀ p it, (p, it) ∈ known → ∃ lv0, ∃ r ∈ evalItem db S lv0 it, lv'[p]? = some r := by
      intro lv' hlv'
      obtain ⟨lv0, hlv0, hbranch⟩ := List.mem_flatMap.mp hlv'
      have ⟨hlen, hk⟩ := hacc lv0 hlv0
      dsimp only at hbranch
      split at hbranch
      · simp only [List.mem_singleton] at hbranch
        subst hbranch
        refine ⟨by simp [hlen], fun p it hpit => ?_⟩
        obtain ⟨lv1, r0, hr0, hget⟩ := hk p it hpit
        have hlt : p < lv0.length := by
          cases hlt' : Nat.decLt p lv0.length with
          | isTrue h => exact h
          | isFalse h =>
            rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
            cases hget
        exact ⟨lv1, r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩
      · have hmem := (List.mem_filter.mp hbranch).1
        exact hcross items pos [lv0] (by intro e he; simp at he; subst he; exact ⟨hlen, hk⟩) lv' hmem
    exact pp_evalFroms_innerItems db S rest (pos + items.length) known _ hnext lv hlv

private theorem pp_filterConstCols_sound (db : Tables α) (S : Stack α) (lv : Level α) :
    ∀ {fs : List Expr} {p : Nat} {c : String} {v : Lit},
      holdsAll db (S ++ [lv]) fs = true →
      (p, c, v) ∈ pp_filterConstCols S.length fs →
      lookupCol (S ++ [lv]) S.length p c = Scalar.ofLit v ∧
      (lookupCol (S ++ [lv]) S.length p c).isSome = true
  | [], _, _, _, _, hmem => by cases hmem
  | f :: rest, p, c, v, hhold, hmem => by
    simp only [holdsAll, Bool.and_eq_true] at hhold
    cases f with
    | cmp op a b =>
      cases op with
      | eq =>
        cases a with
        | col l1 p1 c1 =>
          cases b with
          | lit v1 =>
            simp only [pp_filterConstCols] at hmem
            split at hmem
            · rename_i hl
              have hl' : l1 = S.length := beq_iff_eq.mp hl
              subst hl'
              rcases List.mem_cons.mp hmem with h1 | h2
              · cases h1
                have htrue := hhold.1
                simp only [evalExpr] at htrue
                obtain ⟨x, hx1, hx2⟩ := (isTrue_cmpCell_eq_iff _ _).mp htrue
                exact ⟨hx1.trans hx2.symm, by simp [hx1]⟩
              · exact pp_filterConstCols_sound db S lv hhold.2 h2
            · exact pp_filterConstCols_sound db S lv hhold.2 hmem
          | _ => exact pp_filterConstCols_sound db S lv hhold.2 hmem
        | lit v1 =>
          cases b with
          | col l1 p1 c1 =>
            simp only [pp_filterConstCols] at hmem
            split at hmem
            · rename_i hl
              have hl' : l1 = S.length := beq_iff_eq.mp hl
              subst hl'
              rcases List.mem_cons.mp hmem with h1 | h2
              · cases h1
                have htrue := hhold.1
                simp only [evalExpr] at htrue
                obtain ⟨x, hx1, hx2⟩ := (isTrue_cmpCell_eq_iff _ _).mp htrue
                exact ⟨hx2.trans hx1.symm, by simp [hx2]⟩
              · exact pp_filterConstCols_sound db S lv hhold.2 h2
            · exact pp_filterConstCols_sound db S lv hhold.2 hmem
          | _ => exact pp_filterConstCols_sound db S lv hhold.2 hmem
        | _ => exact pp_filterConstCols_sound db S lv hhold.2 hmem
      | _ => exact pp_filterConstCols_sound db S lv hhold.2 hmem
    | _ => exact pp_filterConstCols_sound db S lv hhold.2 hmem

private theorem pp_filterNonNullCols_sound (db : Tables α) (S : Stack α) (lv : Level α) :
    ∀ {fs : List Expr} {p : Nat} {c : String},
      holdsAll db (S ++ [lv]) fs = true →
      (p, c) ∈ pp_filterNonNullCols S.length fs →
      (lookupCol (S ++ [lv]) S.length p c).isSome = true
  | [], _, _, _, hmem => by cases hmem
  | f :: rest, p, c, hhold, hmem => by
    simp only [holdsAll, Bool.and_eq_true] at hhold
    cases f with
    | cmp op a b =>
      cases op with
      | eq =>
        cases a with
        | col l1 p1 c1 =>
          cases b with
          | lit v1 =>
            simp only [pp_filterNonNullCols] at hmem
            split at hmem
            · rename_i hl
              have hl' : l1 = S.length := beq_iff_eq.mp hl
              subst hl'
              rcases List.mem_cons.mp hmem with h1 | h2
              · cases h1
                have htrue := hhold.1
                simp only [evalExpr] at htrue
                obtain ⟨x, hx1, _⟩ := (isTrue_cmpCell_eq_iff _ _).mp htrue
                simp [hx1]
              · exact pp_filterNonNullCols_sound db S lv hhold.2 h2
            · exact pp_filterNonNullCols_sound db S lv hhold.2 hmem
          | _ => exact pp_filterNonNullCols_sound db S lv hhold.2 hmem
        | lit v1 =>
          cases b with
          | col l1 p1 c1 =>
            simp only [pp_filterNonNullCols] at hmem
            split at hmem
            · rename_i hl
              have hl' : l1 = S.length := beq_iff_eq.mp hl
              subst hl'
              rcases List.mem_cons.mp hmem with h1 | h2
              · cases h1
                have htrue := hhold.1
                simp only [evalExpr] at htrue
                obtain ⟨x, _, hx2⟩ := (isTrue_cmpCell_eq_iff _ _).mp htrue
                simp [hx2]
              · exact pp_filterNonNullCols_sound db S lv hhold.2 h2
            · exact pp_filterNonNullCols_sound db S lv hhold.2 hmem
          | _ => exact pp_filterNonNullCols_sound db S lv hhold.2 hmem
        | _ => exact pp_filterNonNullCols_sound db S lv hhold.2 hmem
      | _ => exact pp_filterNonNullCols_sound db S lv hhold.2 hmem
    | isNotNull a =>
      cases a with
      | col l1 p1 c1 =>
        simp only [pp_filterNonNullCols] at hmem
        split at hmem
        · rename_i hl
          have hl' : l1 = S.length := beq_iff_eq.mp hl
          subst hl'
          rcases List.mem_cons.mp hmem with h1 | h2
          · cases h1
            have htrue := hhold.1
            simpa [evalExpr, isTrue, truthOf, Scalar.truth_ofBool] using htrue
          · exact pp_filterNonNullCols_sound db S lv hhold.2 h2
        · exact pp_filterNonNullCols_sound db S lv hhold.2 hmem
      | _ => exact pp_filterNonNullCols_sound db S lv hhold.2 hmem
    | _ => exact pp_filterNonNullCols_sound db S lv hhold.2 hmem

private theorem pp_filterUnsat_sound (db : Tables α) (S : Stack α) :
    ∀ {fs : List Expr}, pp_filterUnsat fs = true → holdsAll db S fs = false
  | [], h => by simp [pp_filterUnsat] at h
  | f :: rest, h => by
    cases f with
    | lit v =>
      cases v with
      | bool b =>
        cases b with
        | false => simp [holdsAll, evalExpr, Scalar.ofLit_bool, isTrue_ofBool]
        | true =>
          simp only [pp_filterUnsat] at h
          simp [holdsAll, pp_filterUnsat_sound db S h]
      | null => simp [holdsAll, evalExpr, Scalar.ofLit_null, isTrue, truthOf]
      | int _ | float _ | string _ =>
        simp only [pp_filterUnsat] at h
        simp [holdsAll, pp_filterUnsat_sound db S h]
    | _ =>
      simp only [pp_filterUnsat] at h
      simp [holdsAll, pp_filterUnsat_sound db S h]

private theorem pp_exprAlwaysNonNull_sound (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ {e : Expr}, pp_exprAlwaysNonNull e = true → (evalExpr db S grp e).isSome = true
  | .lit v, h => by
    cases v with
    | bool b => simp [evalExpr, Scalar.ofLit_bool]
    | int i => simp [evalExpr, Scalar.ofLit_int_isSome]
    | string s => simp [evalExpr, Scalar.ofLit_string_isSome]
    | null | float _ => simp [pp_exprAlwaysNonNull, pp_litNonNull] at h
  | .countStar, _ => by simp [evalExpr]
  | .isNull _, _ => by simp [evalExpr]
  | .isNotNull _, _ => by simp [evalExpr]
  | .exists _, _ => by simp [evalExpr]
  | .array _, _ => by simp [evalExpr]
  | .agg fn _, h => by
    cases fn <;> simp [pp_exprAlwaysNonNull, pp_aggNonNull, evalExpr, aggCells] at h ⊢
  | .col .., h | .cmp .., h | .arith .., h | .and .., h | .or .., h | .not .., h
  | .caseWhen .., h | .size .., h | .abs .., h | .strPred .., h | .fn .., h | .sub .., h => by
    simp [pp_exprAlwaysNonNull] at h

private theorem pp_isBaseTableNonNull_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (hnn : NotNullDb m db)
    {tname col : String} {r : Row α} (hr : r ∈ db tname)
    (h : pp_isBaseTableNonNull m tname col = true) :
    (r col).isSome = true := by
  simp only [pp_isBaseTableNonNull, Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · simp only [isNotNullCol, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
    obtain ⟨tm, htm, rfl, cm, hcm, rfl, hnull⟩ := h1
    exact hnn tm htm r hr cm hcm hnull
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h2
    obtain ⟨nm, hnm, rfl, hc⟩ := h2
    exact (hv.1 nm hnm).1 r hr col hc
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h3
    obtain ⟨em, hem, rfl, hc⟩ := h3
    exact (hv.2 em hem).1 r hr col hc

private theorem pp_baseTableUniqueKeys_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) {tname : String} {k : List String}
    (hk : k ∈ pp_baseTableUniqueKeys m tname) :
    ((db tname).map fun r => k.map r).Nodup := by
  simp only [pp_baseTableUniqueKeys, List.mem_append, List.mem_filterMap] at hk
  rcases hk with ⟨nm, hnm, h⟩ | ⟨em, hem, h⟩
  · split at h
    · rename_i hcond
      simp only [Option.some.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, _⟩ := hcond
      subst h
      exact List.pairwise_map.mpr (hv.1 nm hnm).2
    · cases h
  · split at h
    · rename_i hcond
      simp only [Option.some.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, _⟩ := hcond
      subst h
      exact List.pairwise_map.mpr (hv.2 em hem).2.1
    · cases h

private theorem pp_findProjectedCol_mem {lvl pos : Nat} {col outName : String} :
    ∀ {items : List (Expr × String)},
      pp_findProjectedCol lvl pos col items = some outName →
      (.col lvl pos col, outName) ∈ items
  | [], h => by cases h
  | (e, n) :: rest, h => by
    cases e with
    | col l p c =>
      simp only [pp_findProjectedCol] at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcond
        cases h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (pp_findProjectedCol_mem h)
    | _ => exact List.mem_cons_of_mem _ (pp_findProjectedCol_mem h)

private theorem pp_projectKey_eval (db : Tables α) (S : Stack α) (lv : Level α)
    (grp : List (Level α)) {pos : Nat} {items : List (Expr × String)}
    (hnd : (items.map Prod.snd).Nodup) :
    ∀ {ks outKs : List String},
      pp_projectKey S.length pos items ks = some outKs →
      outKs.map (lookupCell (evalItems db (S ++ [lv]) grp items)) =
        ks.map (fun c => lookupCol (S ++ [lv]) S.length pos c)
  | [], outKs, h => by cases h; rfl
  | c :: cs, outKs, h => by
    simp only [pp_projectKey, Option.bind_eq_bind] at h
    cases hc : pp_findProjectedCol S.length pos c items with
    | none => simp [hc] at h
    | some outC =>
      rw [hc] at h
      cases hcs : pp_projectKey S.length pos items cs with
      | none => simp [hcs] at h
      | some outCs =>
        rw [hcs] at h; cases h
        have hmem := pp_findProjectedCol_mem hc
        have hcell : lookupCell (evalItems db (S ++ [lv]) grp items) outC =
            lookupCol (S ++ [lv]) S.length pos c := by
          have hnd' : ((evalItems db (S ++ [lv]) grp items).map Prod.fst).Nodup := by
            rw [evalItems_map_fst]; exact hnd
          have hpair : (outC, evalExpr db (S ++ [lv]) grp (.col S.length pos c)) ∈
              evalItems db (S ++ [lv]) grp items := by
            rw [evalItems_eq]
            exact List.mem_map.mpr ⟨(.col S.length pos c, outC), hmem, rfl⟩
          exact lookupCell_nodup_mem hnd' hpair
        simp only [List.map_cons, hcell, pp_projectKey_eval db S lv grp hnd hcs]

private theorem pp_matchGroupKey_eval (db : Tables α) (S : Stack α) (grp : List (Level α))
    {items : List (Expr × String)} (hnd : (items.map Prod.snd).Nodup)
    {k : Expr} {outK : String} (h : pp_matchGroupKey items k = some outK) :
    lookupCell (evalItems db S grp items) outK = evalExpr db S [] k := by
  have hnd' : ((evalItems db S grp items).map Prod.fst).Nodup := by
    rw [evalItems_map_fst]; exact hnd
  cases k with
  | col l p c =>
    have hmem := pp_findProjectedCol_mem h
    have hpair : (outK, evalExpr db S grp (.col l p c)) ∈ evalItems db S grp items := by
      rw [evalItems_eq]
      exact List.mem_map.mpr ⟨(.col l p c, outK), hmem, rfl⟩
    exact lookupCell_nodup_mem hnd' hpair
  | lit v =>
    simp only [pp_matchGroupKey] at h
    cases hf : items.find? (fun p => match p.1 with | .lit v' => v' == v | _ => false) with
    | none => simp [hf] at h
    | some pair =>
      rw [hf] at h; cases h
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      cases hp1 : pair.1 with
      | lit v' =>
        simp only [hp1, beq_iff_eq] at hpred
        subst hpred
        have hpair : (pair.2, evalExpr db S grp (.lit v')) ∈ evalItems db S grp items := by
          rw [evalItems_eq]
          exact List.mem_map.mpr ⟨pair, hmem, by simp [hp1]⟩
        exact lookupCell_nodup_mem hnd' hpair
      | _ => simp [hp1] at hpred
  | _ => simp [pp_matchGroupKey] at h

private theorem pp_matchGroupKeys_eval (db : Tables α) (S : Stack α) (grp : List (Level α))
    {items : List (Expr × String)} (hnd : (items.map Prod.snd).Nodup) :
    ∀ {ks : List Expr} {outKs : List String},
      pp_matchGroupKeys items ks = some outKs →
      outKs.map (lookupCell (evalItems db S grp items)) = evalKeys db S ks
  | [], outKs, h => by cases h; rfl
  | k :: ks, outKs, h => by
    simp only [pp_matchGroupKeys, Option.bind_eq_bind] at h
    cases hk : pp_matchGroupKey items k with
    | none => simp [hk] at h
    | some outK =>
      rw [hk] at h
      cases hks : pp_matchGroupKeys items ks with
      | none => simp [hks] at h
      | some outKs' =>
        rw [hks] at h; cases h
        simp only [List.map_cons, evalKeys,
          pp_matchGroupKey_eval db S grp hnd hk,
          pp_matchGroupKeys_eval db S grp hnd hks]

private theorem pp_groupBy_length_le {β γ : Type} [DecidableEq β] (key : γ → β) (xs : List γ) :
    (groupBy key xs).length ≤ xs.length := by
  suffices ∀ (n : Nat) (xs : List γ), xs.length ≤ n → (groupBy key xs).length ≤ xs.length by
    exact this xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hl
    cases xs with
    | nil => simp [groupBy]
    | cons _ _ => simp at hl
  | succ m ih =>
    intro xs hl
    cases xs with
    | nil => simp [groupBy]
    | cons x rest =>
      simp only [groupBy, List.length_cons]
      have h1 := List.length_filter_le (fun y => !decide (key y = key x)) rest
      have h2 := ih _ (Nat.le_trans h1 (by simp at hl; omega))
      omega

private theorem pp_groupBy_head_key_nodup {β γ : Type} [DecidableEq β] (key : γ → β) (d : γ)
    (xs : List γ) :
    ((groupBy key xs).map fun g => key (g.headD d)).Nodup := by
  suffices ∀ (n : Nat) (xs : List γ), xs.length ≤ n →
      ((groupBy key xs).map fun g => key (g.headD d)).Nodup by
    exact this xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hl
    cases xs with
    | nil => simp [groupBy]
    | cons _ _ => simp at hl
  | succ m ih =>
    intro xs hl
    cases xs with
    | nil => simp [groupBy]
    | cons x rest =>
      simp only [groupBy, List.map_cons, List.headD_cons]
      refine List.nodup_cons.mpr ⟨?_, ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))⟩
      intro hmem
      obtain ⟨g, hg, hkeq⟩ := List.mem_map.mp hmem
      have hne := groupBy_nonempty key _ g hg
      cases g with
      | nil => exact hne rfl
      | cons y ys =>
        have hy := groupBy_mem_subset key _ (y :: ys) hg y List.mem_cons_self
        have hfilt := (List.mem_filter.mp hy).2
        simp only [List.headD_cons] at hkeq
        simp [hkeq] at hfilt

private theorem pp_outRow_eq_of_lookupCell_eq {names : List String} (hnd : names.Nodup)
    {r₁ r₂ : OutRow α} (h1 : r₁.map Prod.fst = names) (h2 : r₂.map Prod.fst = names)
    (hcells : names.map (lookupCell r₁) = names.map (lookupCell r₂)) : r₁ = r₂ := by
  have hlen1 : r₁.length = names.length := by
    have := congrArg List.length h1; simpa using this
  have hlen2 : r₂.length = names.length := by
    have := congrArg List.length h2; simpa using this
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hi : i < names.length := by omega
  have hf1 : r₁[i].1 = names[i] := by
    have := congrArg (fun l => l[i]?) h1
    simp [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi] at this
    exact this
  have hf2 : r₂[i].1 = names[i] := by
    have := congrArg (fun l => l[i]?) h2
    simp [List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem hi] at this
    exact this
  have hmem1 : (names[i], r₁[i].2) ∈ r₁ := by
    rw [← hf1]; exact List.getElem_mem hi1
  have hmem2 : (names[i], r₂[i].2) ∈ r₂ := by
    rw [← hf2]; exact List.getElem_mem hi2
  have hl1 : lookupCell r₁ names[i] = r₁[i].2 :=
    lookupCell_nodup_mem (h1 ▸ hnd) hmem1
  have hl2 : lookupCell r₂ names[i] = r₂[i].2 :=
    lookupCell_nodup_mem (h2 ▸ hnd) hmem2
  have hci : lookupCell r₁ names[i] = lookupCell r₂ names[i] := by
    have := congrArg (fun l => l[i]?) hcells
    simp [List.getElem?_eq_getElem hi] at this
    exact this
  exact Prod.ext (hf1.trans hf2.symm) (hl1.symm.trans (hci.trans hl2))

private theorem pp_nodup_uniqueBy_names {names : List String} (hnd : names.Nodup)
    {rows : List (OutRow α)} (hnames : ∀ r ∈ rows, r.map Prod.fst = names) :
    ((uniqueBy id rows).map fun r => names.map (lookupCell r)).Nodup := by
  have hnd_u : (uniqueBy id rows).Nodup := uniqueBy_id_nodup rows
  have hsub : ∀ r ∈ uniqueBy id rows, r.map Prod.fst = names := fun r hr =>
    hnames r (mem_uniqueBy_id.mp hr)
  generalize hu : uniqueBy id rows = u at hnd_u hsub
  clear hu hnames rows
  induction u with
  | nil => exact .nil
  | cons r rest ih =>
    rw [List.nodup_cons] at hnd_u
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd_u.2 (fun r' hr' => hsub r' (List.mem_cons_of_mem _ hr'))⟩
    intro hmem
    obtain ⟨r', hr', heq⟩ := List.mem_map.mp hmem
    have hreq : r' = r :=
      pp_outRow_eq_of_lookupCell_eq hnd (hsub r' (List.mem_cons_of_mem _ hr'))
        (hsub r List.mem_cons_self) heq
    exact hnd_u.1 (hreq ▸ hr')

private theorem pp_filter_nodup_map {β γ : Type} (f : β → γ) (p : β → Bool) :
    ∀ {xs : List β}, (xs.map f).Nodup → ((xs.filter p).map f).Nodup
  | [], _ => .nil
  | x :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, pp_filter_nodup_map f p hnd.2⟩
      intro hmem
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
      exact hnd.1 (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, heq⟩)
    · exact pp_filter_nodup_map f p hnd.2

private theorem pp_lookupCell_zip_snd {names srcNames : List String} (hndN : names.Nodup)
    (hndS : srcNames.Nodup) (hlen : names.length = srcNames.length)
    {row : OutRow α} (hrow : row.map Prod.fst = srcNames)
    {i : Nat} (hi : i < names.length) :
    lookupCell (names.zip (row.map Prod.snd)) names[i] = lookupCell row srcNames[i] := by
  have hlenR : row.length = srcNames.length := by
    have := congrArg List.length hrow; simpa using this
  have hiS : i < srcNames.length := by omega
  have hiR : i < row.length := by omega
  have hpairN : (names[i], row[i].2) ∈ names.zip (row.map Prod.snd) := by
    have hiZ : i < (names.zip (row.map Prod.snd)).length := by simp; omega
    have hget : (names.zip (row.map Prod.snd))[i] = (names[i], row[i].2) := by
      simp [List.getElem_zip]
    rw [← hget]
    exact List.getElem_mem hiZ
  have hndZ : ((names.zip (row.map Prod.snd)).map Prod.fst).Nodup := by
    rw [List.map_fst_zip (by simp; omega)]
    exact hndN
  have hl1 : lookupCell (names.zip (row.map Prod.snd)) names[i] = row[i].2 :=
    lookupCell_nodup_mem hndZ hpairN
  have hfS : row[i].1 = srcNames[i] := by
    have := congrArg (fun l => l[i]?) hrow
    simp [List.getElem?_eq_getElem hiR, List.getElem?_eq_getElem hiS] at this
    exact this
  have hpairS : (srcNames[i], row[i].2) ∈ row := by
    rw [← hfS]; exact List.getElem_mem hiR
  have hl2 : lookupCell row srcNames[i] = row[i].2 :=
    lookupCell_nodup_mem (hrow ▸ hndS) hpairS
  exact hl1.trans hl2.symm

private theorem pp_mem_zip3_index {β γ δ : Type} {xs : List β} {ys : List γ} {zs : List δ}
    {a : β} {b : γ} {c : δ} (h : ((a, b), c) ∈ (xs.zip ys).zip zs) :
    ∃ i, ∃ (h1 : i < xs.length) (h2 : i < ys.length) (h3 : i < zs.length),
      xs[i] = a ∧ ys[i] = b ∧ zs[i] = c := by
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem h
  simp only [List.length_zip, Nat.lt_min] at hi
  have h1 : i < xs.length := hi.1.1
  have h2 : i < ys.length := hi.1.2
  have h3 : i < zs.length := hi.2
  simp only [List.getElem_zip, Prod.mk.injEq] at hget
  exact ⟨i, h1, h2, h3, hget.1.1, hget.1.2, hget.2⟩

private theorem pp_deriveFromsProps_mem (m : Mapping) (lvl : Nat) :
    ∀ (froms : List From) (pos : Nat) (p : Nat) (sp : PlanProps),
      (p, sp) ∈ pp_deriveFromsProps m lvl froms pos →
      ∃ sub, (p, Item.derived sub) ∈ pp_innerItems froms pos ∧ sp = pp_deriveSelectProps m lvl sub
  | [], _, _, _, h => by cases h
  | .item (.derived sub) :: rest, pos, p, sp, h => by
    simp only [pp_deriveFromsProps, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hrest
    · exact ⟨sub, List.mem_cons_self, rfl⟩
    · obtain ⟨s', hs', heq⟩ := pp_deriveFromsProps_mem m lvl rest (pos + 1) p sp hrest
      exact ⟨s', List.mem_cons_of_mem _ hs', heq⟩
  | .item (.table _) :: rest, pos, p, sp, h
  | .item (.lateral _) :: rest, pos, p, sp, h
  | .item (.unnest _) :: rest, pos, p, sp, h
  | .item (.recTrail ..) :: rest, pos, p, sp, h
  | .item (.magicRecTrail ..) :: rest, pos, p, sp, h
  | .item (.reach ..) :: rest, pos, p, sp, h
  | .item (.minDepthReach ..) :: rest, pos, p, sp, h
  | .item (.windowAgg ..) :: rest, pos, p, sp, h => by
    simp only [pp_deriveFromsProps] at h
    obtain ⟨s', hs', heq⟩ := pp_deriveFromsProps_mem m lvl rest (pos + 1) p sp h
    exact ⟨s', List.mem_cons_of_mem _ hs', heq⟩
  | .leftJoin items _ :: rest, pos, p, sp, h => by
    simp only [pp_deriveFromsProps] at h
    exact pp_deriveFromsProps_mem m lvl rest (pos + items.length) p sp h

/-- Core soundness theorem for `pp_deriveSelectProps` at arbitrary stack `S`. -/
theorem pp_deriveSelectProps_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (hnn : NotNullDb m db) (q : Select) (S : Stack α) :
    PropsSound m db (evalSelect db S q) (pp_deriveSelectProps m S.length q) := by
  match q with
  | .mk d items froms filter grp ord off lim =>
    -- Unfold `evalSelect` into its stages
    let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
    let groups : List (Level α × List (Level α)) := match grp with
      | none => kept.map fun lv => (lv, [lv])
      | some [] => [(kept.headD [], kept)]
      | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks) kept).map fun g => (g.headD [], g)
    let out0 := groups.map fun p => evalItems db (S ++ [p.1]) p.2 items
    let out1 := if d then uniqueBy id out0 else out0
    let out2 := orderRows ord out1
    let res := window off lim out2
    unfold evalSelect
    change PropsSound m db res (pp_deriveSelectProps m S.length (.mk d items froms filter grp ord off lim))
    have hinner : ∀ lv ∈ evalFroms db S froms [[]],
        ∀ p it, (p, it) ∈ pp_innerItems froms 0 →
          ∃ lv0, ∃ r ∈ evalItem db S lv0 it, lv[p]? = some r := by
      intro lv hlv p it hmem
      exact pp_evalFroms_innerItems db S froms 0 [] [[]]
        (by intro lv0 h0; simp at h0; subst h0; exact ⟨rfl, fun _ _ h => by cases h⟩)
        lv hlv p it hmem
    -- Inductive soundness for any `.derived sub` in `froms`
    have hderived_sound : ∀ p sub, (p, Item.derived sub) ∈ pp_innerItems froms 0 →
        PropsSound m db (evalSelect db S sub) (pp_deriveSelectProps m S.length sub) := by
      intro p sub hmem
      have hsub_lt : sizeOf sub < sizeOf (Select.mk d items froms filter grp ord off lim) := by
        have aux : ∀ (fs : List From) (pos : Nat),
            (p, Item.derived sub) ∈ pp_innerItems fs pos → sizeOf sub < sizeOf fs := by
          intro fs
          induction fs with
          | nil => intro _ h; cases h
          | cons f rest ih =>
            intro pos h
            cases f with
            | item it =>
              simp only [pp_innerItems, List.mem_cons, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩ | hrest
              · simp; omega
              · have := ih (pos + 1) hrest; simp; omega
            | leftJoin its on =>
              simp only [pp_innerItems] at h
              have := ih (pos + its.length) h; simp; omega
        have := aux froms 0 hmem
        simp; omega
      exact pp_deriveSelectProps_sound hv hnn sub S
    -- Helper: for any `lv ∈ kept`, `isColNonNull` and `findColConst` are sound
    let innerIts := pp_innerItems froms 0
    let innerProps : List (Nat × PlanProps) := pp_deriveFromsProps m S.length froms 0
    let fConsts := pp_filterConstCols S.length filter
    let fNonNull := pp_filterNonNullCols S.length filter
    have hinnerProps_mem : ∀ p sp, (p, sp) ∈ innerProps →
        ∃ sub, (p, Item.derived sub) ∈ innerIts ∧ sp = pp_deriveSelectProps m S.length sub :=
      pp_deriveFromsProps_mem m S.length froms 0
    have hcol_nonNull : ∀ lv ∈ kept, ∀ p c,
        (fNonNull.any (fun (p', c') => p' == p && c' == c) ||
         innerIts.any (fun (p', it) =>
           p' == p && match it with
             | .table tname => pp_isBaseTableNonNull m tname c
             | _ => false) ||
         innerProps.any (fun (p', sp) => p' == p && sp.nonNullCols.contains c)) = true →
        (lookupCol (S ++ [lv]) S.length p c).isSome = true := by
      intro lv hlv p c hcond
      have hlv_from := (List.mem_filter.mp hlv).1
      have hlv_filt := (List.mem_filter.mp hlv).2
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with (⟨⟨p', c'⟩, hmem, rfl, rfl⟩ | ⟨⟨p', it⟩, hmem, rfl, htbl⟩) | ⟨⟨p', sp⟩, hmem, rfl, hsp⟩
      · exact pp_filterNonNullCols_sound db S lv hlv_filt hmem
      · cases it with
        | table tname =>
          obtain ⟨_, r, hr, hget⟩ := hinner lv hlv_from p' (.table tname) hmem
          simp only [evalItem] at hr
          have hnnr := pp_isBaseTableNonNull_sound hv hnn hr htbl
          simp only [lookupCol, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, hget]
          exact hnnr
        | _ => simp at htbl
      · obtain ⟨sub, hsub_mem, rfl⟩ := hinnerProps_mem p' sp hmem
        obtain ⟨_, r, hr, hget⟩ := hinner lv hlv_from p' (.derived sub) hsub_mem
        simp only [evalItem, List.mem_map] at hr
        obtain ⟨outR, houtR, rfl⟩ := hr
        have hsnd := hderived_sound p' sub hsub_mem
        have hnnr := hsnd.2.1 c (List.contains_iff_mem.mp hsp) outR houtR
        simp only [lookupCol, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, hget]
        exact hnnr
    have hcol_const : ∀ lv ∈ kept, ∀ p c v,
        (match fConsts.find? (fun (p', c', _) => p' == p && c' == c) with
         | some (_, _, v') => some v'
         | none =>
           innerProps.findSome? fun (p', sp) =>
             if p' == p then (sp.constCols.find? (·.1 == c)).map Prod.snd else none) = some v →
        lookupCol (S ++ [lv]) S.length p c = Scalar.ofLit v := by
      intro lv hlv p c v hcond
      have hlv_from := (List.mem_filter.mp hlv).1
      have hlv_filt := (List.mem_filter.mp hlv).2
      cases hf : fConsts.find? (fun (p', c', _) => p' == p && c' == c) with
      | some triple =>
        rw [hf] at hcond
        cases hcond
        have hmem := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨rfl, rfl⟩ := hpred
        exact (pp_filterConstCols_sound db S lv hlv_filt hmem).1
      | none =>
        rw [hf] at hcond
        obtain ⟨⟨p', sp⟩, hmem, hfs⟩ := findSome?_some hcond
        dsimp only at hfs
        split at hfs
        · rename_i hp
          have hp' : p' = p := beq_iff_eq.mp hp
          subst hp'
          cases hcf : sp.constCols.find? (·.1 == c) with
          | none => simp [hcf] at hfs
          | some cl =>
            rw [hcf] at hfs; simp only [Option.map, Option.some.injEq] at hfs
            subst hfs
            have hcl_mem := List.mem_of_find?_eq_some hcf
            have hcl_eq : cl.1 = c := beq_iff_eq.mp (by simpa using List.find?_some hcf)
            obtain ⟨sub, hsub_mem, rfl⟩ := hinnerProps_mem p' sp hmem
            obtain ⟨_, r, hr, hget⟩ := hinner lv hlv_from p' (.derived sub) hsub_mem
            simp only [evalItem, List.mem_map] at hr
            obtain ⟨outR, houtR, rfl⟩ := hr
            have hsnd := hderived_sound p' sub hsub_mem
            have hcr := hsnd.2.2.1 cl hcl_mem outR houtR
            simp only [lookupCol, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, hget]
            rw [← hcl_eq]; exact hcr
        · cases hfs
    -- Helper: `srcMaxRows` bounds `kept.length`
    have hsrcMax : ∀ k, (if pp_filterUnsat filter then some 0
        else match froms with
          | [.item (.derived sub)] => (pp_deriveSelectProps m S.length sub).maxRows
          | _ => none) = some k → kept.length ≤ k := by
      intro k hk
      split at hk
      · rename_i hunsat
        cases hk
        have hnil : kept = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro lv _
          simp [pp_filterUnsat_sound db (S ++ [lv]) hunsat]
        simp [hnil]
      · cases hfroms : froms with
        | nil => simp [hfroms] at hk
        | cons f rest =>
          cases rest with
          | cons _ _ => simp [hfroms] at hk
          | nil =>
            cases f with
            | leftJoin _ _ => simp [hfroms] at hk
            | item it =>
              cases it with
              | derived sub =>
                simp only [hfroms] at hk
                have hmem : (0, Item.derived sub) ∈ pp_innerItems froms 0 := by
                  simp [hfroms, pp_innerItems]
                have hsnd := hderived_sound 0 sub hmem
                have hlen := hsnd.2.2.2 k hk
                have hke : kept.length ≤ (evalFroms db S froms [[]]).length :=
                  List.length_filter_le _ _
                have hev : (evalFroms db S froms [[]]).length = (evalSelect db S sub).length := by
                  simp [hfroms, evalFroms, evalItem]
                omega
              | _ => simp [hfroms] at hk
    -- Helper: every `p ∈ groups` has `p.1 ∈ kept` when `grp ≠ some []`
    have hgroups_mem_kept : grp ≠ some [] → ∀ p ∈ groups, p.1 ∈ kept := by
      intro hne p hp
      cases hgrp : grp with
      | none =>
        simp only [groups, hgrp, List.mem_map] at hp
        obtain ⟨lv, hlv, rfl⟩ := hp
        exact hlv
      | some ks =>
        cases ks with
        | nil => exact absurd hgrp hne
        | cons k krest =>
          simp only [groups, hgrp, List.mem_map] at hp
          obtain ⟨g, hg, rfl⟩ := hp
          have hgn := groupBy_nonempty _ kept g hg
          cases g with
          | nil => exact absurd rfl hgn
          | cons x xs =>
            exact groupBy_mem_subset _ kept (x :: xs) hg x List.mem_cons_self
    -- Helper: lift properties of `out0` through `DISTINCT`, `ORDER BY`, `window`
    -- First let's prove the 4 properties for `out0`, then lift to `res`!
    unfold pp_deriveSelectProps
    dsimp only
    -- Extract the 4 pre-properties
    let outNames := items.map Prod.snd
    let uniqueNames := pp_nodupStrings outNames
    -- Prove pre-stage soundness for `out0`
    have hnn_of_nonEmpty : grp ≠ some [] →
        ∀ c ∈ (if uniqueNames then
          items.filterMap fun (p : Expr × String) =>
            if pp_exprAlwaysNonNull p.1 then some p.2
            else match p.1 with
              | .col l pos colName => if l == S.length &&
                  (fNonNull.any (fun (p', c') => p' == pos && c' == colName) ||
                   innerIts.any (fun (p', it) => p' == pos && match it with
                     | .table tname => pp_isBaseTableNonNull m tname colName
                     | _ => false) ||
                   innerProps.any (fun (p', sp) => p' == pos && sp.nonNullCols.contains colName))
                then some p.2 else none
              | _ => none
        else [] : List String),
        ∀ r ∈ out0, (lookupCell r c).isSome = true := by
      intro hne c hc r hr
      by_cases hun : uniqueNames = true
      · simp only [hun, ↓reduceIte, List.mem_filterMap] at hc
        have hnd := pp_nodupStrings_sound hun
        obtain ⟨⟨e, n⟩, hmem, hfm⟩ := hc
        dsimp only at hfm
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        have hp1 := hgroups_mem_kept hne p hp
        have hnd' : ((evalItems db (S ++ [p.1]) p.2 items).map Prod.fst).Nodup := by
          rw [evalItems_map_fst]; exact hnd
        split at hfm
        · rename_i henn
          simp only [Option.some.injEq] at hfm
          subst c
          have hpair : (n, evalExpr db (S ++ [p.1]) p.2 e) ∈ evalItems db (S ++ [p.1]) p.2 items := by
            rw [evalItems_eq]; exact List.mem_map.mpr ⟨(e, n), hmem, rfl⟩
          rw [lookupCell_nodup_mem hnd' hpair]
          exact pp_exprAlwaysNonNull_sound db (S ++ [p.1]) p.2 henn
        · cases e with
          | col l pos colName =>
            by_cases hcond : (l == S.length &&
                (fNonNull.any (fun (p', c') => p' == pos && c' == colName) ||
                 innerIts.any (fun (p', it) => p' == pos && match it with
                   | .table tname => pp_isBaseTableNonNull m tname colName
                   | _ => false) ||
                 innerProps.any (fun (p', sp) => p' == pos && sp.nonNullCols.contains colName))) = true
            · simp only [hcond, ↓reduceIte, Option.some.injEq] at hfm
              subst c
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨rfl, hcn⟩ := hcond
              have hpair : (n, evalExpr db (S ++ [p.1]) p.2 (.col S.length pos colName)) ∈
                  evalItems db (S ++ [p.1]) p.2 items := by
                rw [evalItems_eq]; exact List.mem_map.mpr ⟨(.col S.length pos colName, n), hmem, rfl⟩
              rw [lookupCell_nodup_mem hnd' hpair]
              exact hcol_nonNull p.1 hp1 pos colName hcn
            · simp only [hcond, ↓reduceIte] at hfm; cases hfm
          | _ => cases hfm
      · simp only [hun, ↓reduceIte] at hc; cases hc
    have hcc_of_nonEmpty : grp ≠ some [] →
        ∀ cl ∈ (if uniqueNames then
          items.filterMap fun (p : Expr × String) =>
            match p.1 with
            | .lit v => some (p.2, v)
            | .col l pos colName =>
              if l == S.length then
                (match fConsts.find? (fun (t : Nat × String × Lit) => t.1 == pos && t.2.1 == colName) with
                 | some (_, _, v) => some v
                 | none =>
                   innerProps.findSome? fun (t : Nat × PlanProps) =>
                     if t.1 == pos then (t.2.constCols.find? (fun (cl : String × Lit) => cl.1 == colName)).map Prod.snd else none).map (p.2, ·)
              else none
            | _ => none
        else [] : List (String × Lit)),
        ∀ r ∈ out0, lookupCell r cl.1 = Scalar.ofLit cl.2 := by
      intro hne cl hcl r hr
      by_cases hun : uniqueNames = true
      · simp only [hun, ↓reduceIte, List.mem_filterMap] at hcl
        have hnd := pp_nodupStrings_sound hun
        obtain ⟨⟨e, n⟩, hmem, hfm⟩ := hcl
        dsimp only at hfm
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        have hp1 := hgroups_mem_kept hne p hp
        have hnd' : ((evalItems db (S ++ [p.1]) p.2 items).map Prod.fst).Nodup := by
          rw [evalItems_map_fst]; exact hnd
        cases e with
        | lit v =>
          simp only [Option.some.injEq] at hfm
          subst cl
          have hpair : (n, evalExpr db (S ++ [p.1]) p.2 (.lit v)) ∈ evalItems db (S ++ [p.1]) p.2 items := by
            rw [evalItems_eq]; exact List.mem_map.mpr ⟨(.lit v, n), hmem, rfl⟩
          rw [lookupCell_nodup_mem hnd' hpair]
          rfl
        | col l pos colName =>
          by_cases hl : (l == S.length) = true
          · simp only [hl, ↓reduceIte] at hfm
            have hl' : l = S.length := beq_iff_eq.mp hl
            subst hl'
            cases hfc : (match fConsts.find? (fun (t : Nat × String × Lit) => t.1 == pos && t.2.1 == colName) with
                | some (_, _, v) => some v
                | none => innerProps.findSome? fun (t : Nat × PlanProps) =>
                    if t.1 == pos then (t.2.constCols.find? (fun (cl : String × Lit) => cl.1 == colName)).map Prod.snd else none) with
            | none => rw [hfc] at hfm; simp only [Option.map] at hfm; cases hfm
            | some v =>
              rw [hfc] at hfm; simp only [Option.map, Option.some.injEq] at hfm
              subst cl
              have hpair : (n, evalExpr db (S ++ [p.1]) p.2 (.col S.length pos colName)) ∈
                  evalItems db (S ++ [p.1]) p.2 items := by
                rw [evalItems_eq]; exact List.mem_map.mpr ⟨(.col S.length pos colName, n), hmem, rfl⟩
              rw [lookupCell_nodup_mem hnd' hpair]
              exact hcol_const p.1 hp1 pos colName v hfc
          · simp only [hl, ↓reduceIte] at hfm; cases hfm
        | _ => cases hfm
      · simp only [hun, ↓reduceIte] at hcl; cases hcl
    have hpre :
        (∀ k ∈ (match grp with
          | some [] => if uniqueNames then [outNames] else []
          | _ => if !uniqueNames then [] else match grp with
            | none => match froms with
              | [.item (.table tname)] =>
                (pp_baseTableUniqueKeys m tname).filterMap (pp_projectKey S.length 0 items)
              | [.item (.derived sub)] =>
                (pp_deriveSelectProps m S.length sub).uniqueKeys.filterMap (pp_projectKey S.length 0 items)
              | _ => []
            | some ks => match pp_matchGroupKeys items ks with
              | some outKs => [outKs]
              | none => []),
          (out0.map fun r => k.map (lookupCell r)).Nodup) ∧
        (∀ c ∈ (match grp with
          | some [] => if uniqueNames then
              items.filterMap fun (p : Expr × String) => if pp_exprAlwaysNonNull p.1 then some p.2 else none
            else []
          | _ => if uniqueNames then
              items.filterMap fun (p : Expr × String) =>
                if pp_exprAlwaysNonNull p.1 then some p.2
                else match p.1 with
                  | .col l pos colName => if l == S.length &&
                      (fNonNull.any (fun (p', c') => p' == pos && c' == colName) ||
                       innerIts.any (fun (p', it) => p' == pos && match it with
                         | .table tname => pp_isBaseTableNonNull m tname colName
                         | _ => false) ||
                       innerProps.any (fun (p', sp) => p' == pos && sp.nonNullCols.contains colName))
                    then some p.2 else none
                  | _ => none
            else [] : List String),
          ∀ r ∈ out0, (lookupCell r c).isSome = true) ∧
        (∀ cl ∈ (match grp with
          | some [] => if uniqueNames then
              items.filterMap fun (p : Expr × String) => match p.1 with | .lit v => some (p.2, v) | _ => none
            else []
          | _ => if uniqueNames then
              items.filterMap fun (p : Expr × String) =>
                match p.1 with
                | .lit v => some (p.2, v)
                | .col l pos colName =>
                  if l == S.length then
                    (match fConsts.find? (fun (t : Nat × String × Lit) => t.1 == pos && t.2.1 == colName) with
                     | some (_, _, v) => some v
                     | none =>
                       innerProps.findSome? fun (t : Nat × PlanProps) =>
                         if t.1 == pos then (t.2.constCols.find? (fun (cl : String × Lit) => cl.1 == colName)).map Prod.snd else none).map (p.2, ·)
                  else none
                | _ => none
            else [] : List (String × Lit)),
          ∀ r ∈ out0, lookupCell r cl.1 = Scalar.ofLit cl.2) ∧
        (∀ n, (match grp with
          | some [] => some 1
          | _ => if pp_filterUnsat filter then some 0
            else match froms with
              | [.item (.derived sub)] => (pp_deriveSelectProps m S.length sub).maxRows
              | _ => none) = some n → out0.length ≤ n) := by
      have hgrp_cases : grp = none ∨ grp = some [] ∨ ∃ k0 krest, grp = some (k0 :: krest) := by
        cases grp with
        | none => exact Or.inl rfl
        | some ks =>
          cases ks with
          | nil => exact Or.inr (Or.inl rfl)
          | cons k0 krest => exact Or.inr (Or.inr ⟨k0, krest, rfl⟩)
      rcases hgrp_cases with hgrp | hgrp | ⟨k0, krest, hgrp⟩
      · have hne : grp ≠ some [] := by simp [hgrp]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro uk huk
          simp only [hgrp] at huk
          by_cases hun : uniqueNames = true
          · simp only [hun, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at huk
            have hnd := pp_nodupStrings_sound hun
            cases hfroms : froms with
            | nil => simp only [hfroms] at huk; cases huk
            | cons f rest =>
              cases rest with
              | cons _ _ => simp only [hfroms] at huk; cases huk
              | nil =>
                cases f with
                | leftJoin _ _ => simp only [hfroms] at huk; cases huk
                | item it =>
                  cases it with
                  | table tname =>
                    simp only [hfroms, List.mem_filterMap] at huk
                    obtain ⟨bk, hbk, hproj⟩ := huk
                    have hbk_nd := pp_baseTableUniqueKeys_sound hv hbk
                    simp only [out0, groups, hgrp, List.map_map, Function.comp_def]
                    have hmap_eq : (kept.map fun lv => uk.map (lookupCell (evalItems db (S ++ [lv]) [lv] items))) =
                        kept.map fun lv => bk.map (fun c => lookupCol (S ++ [lv]) S.length 0 c) := by
                      apply List.map_congr_left
                      intro lv _
                      exact pp_projectKey_eval db S lv [lv] hnd hproj
                    rw [hmap_eq]
                    have hev : evalFroms db S froms [[]] = (db tname).map (fun r => [r]) := by
                      simp [hfroms, evalFroms, evalItem]
                    have hkept_eq : kept = ((db tname).map (fun r => [r])).filter
                        (fun lv => holdsAll db (S ++ [lv]) filter) := by
                      simp only [kept, hev]
                    rw [hkept_eq]
                    apply pp_filter_nodup_map
                    rw [List.map_map]
                    have hsimp : ((db tname).map (fun r => bk.map (fun c => lookupCol (S ++ [[r]]) S.length 0 c))) =
                        (db tname).map (fun r => bk.map r) := by
                      apply List.map_congr_left
                      intro r _
                      apply List.map_congr_left
                      intro c _
                      simp [lookupCol]
                    exact hsimp ▸ hbk_nd
                  | derived sub =>
                    simp only [hfroms, List.mem_filterMap] at huk
                    obtain ⟨bk, hbk, hproj⟩ := huk
                    have hsub_mem : (0, Item.derived sub) ∈ pp_innerItems froms 0 := by
                      simp [hfroms, pp_innerItems]
                    have hsnd := hderived_sound 0 sub hsub_mem
                    have hbk_nd := hsnd.1 bk hbk
                    simp only [out0, groups, hgrp, List.map_map, Function.comp_def]
                    have hmap_eq : (kept.map fun lv => uk.map (lookupCell (evalItems db (S ++ [lv]) [lv] items))) =
                        kept.map fun lv => bk.map (fun c => lookupCol (S ++ [lv]) S.length 0 c) := by
                      apply List.map_congr_left
                      intro lv _
                      exact pp_projectKey_eval db S lv [lv] hnd hproj
                    rw [hmap_eq]
                    have hev : evalFroms db S froms [[]] =
                        (evalSelect db S sub).map (fun r => [lookupCell r]) := by
                      simp [hfroms, evalFroms, evalItem, List.map_map, Function.comp_def]
                    have hkept_eq : kept = ((evalSelect db S sub).map (fun r => [lookupCell r])).filter
                        (fun lv => holdsAll db (S ++ [lv]) filter) := by
                      simp only [kept, hev]
                    rw [hkept_eq]
                    apply pp_filter_nodup_map
                    rw [List.map_map]
                    have hsimp : ((evalSelect db S sub).map (fun r => bk.map (fun c => lookupCol (S ++ [[lookupCell r]]) S.length 0 c))) =
                        (evalSelect db S sub).map (fun r => bk.map (lookupCell r)) := by
                      apply List.map_congr_left
                      intro r _
                      apply List.map_congr_left
                      intro c _
                      simp [lookupCol]
                    exact hsimp ▸ hbk_nd
                  | _ => simp only [hfroms] at huk; cases huk
          · simp only [hun, Bool.not_false, ↓reduceIte] at huk; cases huk
        · intro c hc r hr
          simp only [hgrp] at hc
          exact hnn_of_nonEmpty hne c hc r hr
        · intro cl hcl r hr
          simp only [hgrp] at hcl
          exact hcc_of_nonEmpty hne cl hcl r hr
        · intro n hn
          simp only [hgrp] at hn
          have hkl := hsrcMax n hn
          simp only [out0, groups, hgrp, List.length_map]
          exact hkl
      · -- Global aggregate: `out0` has length 1!
        have hout0_len : out0.length = 1 := by simp [out0, groups, hgrp]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro k hk
          simp only [hgrp] at hk
          by_cases hun : uniqueNames = true
          · simp only [hun, ↓reduceIte, List.mem_singleton] at hk; subst hk
            simp [out0, groups, hgrp]
          · simp only [hun, ↓reduceIte] at hk; cases hk
        · intro c hc r hr
          simp only [hgrp] at hc
          by_cases hun : uniqueNames = true
          · simp only [hun, ↓reduceIte, List.mem_filterMap] at hc
            have hnd := pp_nodupStrings_sound hun
            obtain ⟨⟨e, n⟩, hmem, hfm⟩ := hc
            dsimp only at hfm
            split at hfm
            · rename_i henn
              simp only [Option.some.injEq] at hfm
              subst c
              obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
              have hnd' : ((evalItems db (S ++ [p.1]) p.2 items).map Prod.fst).Nodup := by
                rw [evalItems_map_fst]; exact hnd
              have hpair : (n, evalExpr db (S ++ [p.1]) p.2 e) ∈ evalItems db (S ++ [p.1]) p.2 items := by
                rw [evalItems_eq]; exact List.mem_map.mpr ⟨(e, n), hmem, rfl⟩
              rw [lookupCell_nodup_mem hnd' hpair]
              exact pp_exprAlwaysNonNull_sound db (S ++ [p.1]) p.2 henn
            · cases hfm
          · simp only [hun, ↓reduceIte] at hc; cases hc
        · intro cl hcl r hr
          simp only [hgrp] at hcl
          by_cases hun : uniqueNames = true
          · simp only [hun, ↓reduceIte, List.mem_filterMap] at hcl
            have hnd := pp_nodupStrings_sound hun
            obtain ⟨⟨e, n⟩, hmem, hfm⟩ := hcl
            dsimp only at hfm
            cases e with
            | lit v =>
              simp only [Option.some.injEq] at hfm
              subst cl
              obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
              have hnd' : ((evalItems db (S ++ [p.1]) p.2 items).map Prod.fst).Nodup := by
                rw [evalItems_map_fst]; exact hnd
              have hpair : (n, evalExpr db (S ++ [p.1]) p.2 (.lit v)) ∈ evalItems db (S ++ [p.1]) p.2 items := by
                rw [evalItems_eq]; exact List.mem_map.mpr ⟨(.lit v, n), hmem, rfl⟩
              rw [lookupCell_nodup_mem hnd' hpair]
              rfl
            | _ => cases hfm
          · simp only [hun, ↓reduceIte] at hcl; cases hcl
        · intro n hn; simp only [hgrp, Option.some.injEq] at hn; omega
      · -- Non-empty GROUP BY
        have hne : grp ≠ some [] := by simp [hgrp]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro uk huk
          simp only [hgrp] at huk
          by_cases hun : uniqueNames = true
          · simp only [hun, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at huk
            have hnd := pp_nodupStrings_sound hun
            cases hmg : pp_matchGroupKeys items (k0 :: krest) with
            | none => simp only [hmg] at huk; cases huk
            | some outKs =>
              rw [hmg] at huk
              simp only [List.mem_singleton] at huk
              subst uk
              simp only [out0, groups, hgrp, List.map_map, Function.comp_def]
              have hmap_eq : ((groupBy (fun lv => evalKeys db (S ++ [lv]) (k0 :: krest)) kept).map
                  fun g => outKs.map (lookupCell (evalItems db (S ++ [g.headD []]) g items))) =
                  (groupBy (fun lv => evalKeys db (S ++ [lv]) (k0 :: krest)) kept).map
                    fun g => evalKeys db (S ++ [g.headD []]) (k0 :: krest) := by
                apply List.map_congr_left
                intro g _
                exact pp_matchGroupKeys_eval db (S ++ [g.headD []]) g hnd hmg
              rw [hmap_eq]
              exact pp_groupBy_head_key_nodup (fun lv => evalKeys db (S ++ [lv]) (k0 :: krest)) [] kept
          · simp only [hun, Bool.not_false, ↓reduceIte] at huk; cases huk
        · intro c hc r hr
          simp only [hgrp] at hc
          exact hnn_of_nonEmpty hne c hc r hr
        · intro cl hcl r hr
          simp only [hgrp] at hcl
          exact hcc_of_nonEmpty hne cl hcl r hr
        · intro n hn
          simp only [hgrp] at hn
          have hkl := hsrcMax n hn
          have hgl := pp_groupBy_length_le (fun lv => evalKeys db (S ++ [lv]) (k0 :: krest)) kept
          simp only [out0, groups, hgrp, List.length_map]
          omega
    -- Now lift `hpre` through `DISTINCT`, `ORDER BY`, `OFFSET`/`LIMIT`!
    have hout1_sub : ∀ r ∈ out1, r ∈ out0 := by
      intro r hr
      cases d with
      | false => exact hr
      | true => exact mem_uniqueBy_id.mp hr
    have hout1_len : out1.length ≤ out0.length := by
      cases d with
      | false => exact Nat.le_refl _
      | true =>
        -- `uniqueBy id` never increases length
        have aux : ∀ l : List (OutRow α), (uniqueBy id l).length ≤ l.length := by
          intro l; induction l with
          | nil => simp [uniqueBy]
          | cons x xs ih =>
            simp only [uniqueBy, List.length_cons]
            split
            · omega
            · simp only [List.length_cons]; omega
        exact aux out0
    have hout2_perm : out2.Perm out1 := pp_orderRows_perm ord out1
    have hres_sub : ∀ r ∈ res, r ∈ out0 := fun r hr =>
      hout1_sub r (hout2_perm.mem_iff.mp (pp_mem_window hr))
    have hmax_res : ∀ n, pp_applyWindowMaxRows off lim (match grp with
        | some [] => some 1
        | _ => if pp_filterUnsat filter then some 0
          else match froms with
            | [.item (.derived sub)] => (pp_deriveSelectProps m S.length sub).maxRows
            | _ => none) = some n → res.length ≤ n := by
      apply pp_length_window_le off lim
      intro k hk
      have h0 := hpre.2.2.2 k hk
      have h2 : out2.length = out1.length := hout2_perm.length_eq
      omega
    refine ⟨?_, ?_, ?_, hmax_res⟩
    · intro k hk
      let preUks : List (List String) :=
        match grp with
        | some [] => if uniqueNames then [outNames] else []
        | _ => if !uniqueNames then [] else match grp with
          | none => match froms with
            | [.item (.table tname)] =>
              (pp_baseTableUniqueKeys m tname).filterMap (pp_projectKey S.length 0 items)
            | [.item (.derived sub)] =>
              (pp_deriveSelectProps m S.length sub).uniqueKeys.filterMap (pp_projectKey S.length 0 items)
            | _ => []
          | some ks => match pp_matchGroupKeys items ks with
            | some outKs => [outKs]
            | none => []
      let uksAfterD : List (List String) :=
        if d && uniqueNames then
          if preUks.contains outNames then preUks else outNames :: preUks
        else preUks
      let finalMax : Option Nat := pp_applyWindowMaxRows off lim (match grp with
        | some [] => some 1
        | _ => if pp_filterUnsat filter then some 0
          else match froms with
            | [.item (.derived sub)] => (pp_deriveSelectProps m S.length sub).maxRows
            | _ => none)
      change k ∈ (if finalMax == some 0 && uksAfterD.isEmpty then [outNames] else uksAfterD) at hk
      by_cases hzero : (finalMax == some 0 && uksAfterD.isEmpty) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hzero
        have hlen0 := hmax_res 0 hzero.1
        have hnil : res = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen0)
        simp [hnil]
      · simp only [hzero, ↓reduceIte] at hk
        have hnd1 : (out1.map fun r => k.map (lookupCell r)).Nodup := by
          have hlift0 : (out0.map fun r => k.map (lookupCell r)).Nodup →
              (out1.map fun r => k.map (lookupCell r)).Nodup := by
            intro hnd0
            cases d with
            | false => exact hnd0
            | true =>
              rw [show out1 = uniqueBy id out0 from rfl, pp_uniqueBy_id_of_nodup (pp_nodup_of_map _ hnd0)]
              exact hnd0
          by_cases hdun : (d && uniqueNames) = true
          · simp only [uksAfterD, hdun, ↓reduceIte] at hk
            simp only [Bool.and_eq_true] at hdun
            obtain ⟨hd, hun⟩ := hdun
            by_cases hcont : preUks.contains outNames = true
            · simp only [hcont, ↓reduceIte] at hk
              exact hlift0 (hpre.1 k hk)
            · simp only [hcont, ↓reduceIte] at hk
              rcases List.mem_cons.mp hk with heq | hk'
              · rw [heq]
                simp only [out1, hd, ↓reduceIte]
                have hnames0 : ∀ r ∈ out0, r.map Prod.fst = outNames := by
                  intro r hr
                  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
                  exact evalItems_map_fst db (S ++ [p.1]) p.2 items
                exact pp_nodup_uniqueBy_names (pp_nodupStrings_sound hun) hnames0
              · exact hlift0 (hpre.1 k hk')
          · simp only [uksAfterD, hdun, ↓reduceIte] at hk
            exact hlift0 (hpre.1 k hk)
        have hnd2 : (out2.map fun r => k.map (lookupCell r)).Nodup :=
          (hout2_perm.map _).nodup_iff.mpr hnd1
        exact pp_nodup_map_window _ off lim hnd2
    · intro c hc r hr
      exact hpre.2.1 c hc r (hres_sub r hr)
    · intro cl hcl r hr
      exact hpre.2.2.1 cl hcl r (hres_sub r hr)
  | .unionAll names a b =>
    have ha := pp_deriveSelectProps_sound hv hnn a S
    have hb := pp_deriveSelectProps_sound hv hnn b S
    unfold pp_deriveSelectProps
    dsimp only
    let pa := pp_deriveSelectProps m S.length a
    let pb := pp_deriveSelectProps m S.length b
    have hmax : ∀ n, pp_addMaxRows pa.maxRows pb.maxRows = some n →
        (evalSelect db S (.unionAll names a b)).length ≤ n := by
      intro n hn
      cases hma : pa.maxRows with
      | none => simp [pp_addMaxRows, hma] at hn
      | some ma =>
        cases hmb : pb.maxRows with
        | none => simp [pp_addMaxRows, hma, hmb] at hn
        | some mb =>
          simp only [pp_addMaxRows, hma, hmb, Option.some.injEq] at hn
          subst hn
          have hla := ha.2.2.2 ma hma
          have hlb := hb.2.2.2 mb hmb
          simp only [evalSelect, List.length_append, List.length_map]
          omega
    refine ⟨?_, ?_, ?_, hmax⟩
    · intro k hk
      by_cases hz : (pp_addMaxRows pa.maxRows pb.maxRows == some 0) = true
      · have hlen0 := hmax 0 (beq_iff_eq.mp hz)
        have hnil : evalSelect db S (.unionAll names a b) = [] :=
          List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen0)
        simp [hnil]
      · simp [pa, pb, hz] at hk
    · intro c hc r hr
      by_cases haligned : (names.length == a.outputNames.length && names.length == b.outputNames.length &&
          pp_nodupStrings names && pp_nodupStrings a.outputNames && pp_nodupStrings b.outputNames &&
          pp_rowNamesExact a && pp_rowNamesExact b) = true
      · simp only [haligned, ↓reduceIte, pp_unionNonNull, List.mem_filterMap] at hc
        simp only [Bool.and_eq_true, beq_iff_eq] at haligned
        obtain ⟨⟨⟨⟨⟨⟨hla, hlb⟩, hndN⟩, hndA⟩, hndB⟩, hexa⟩, hexb⟩ := haligned
        obtain ⟨⟨⟨nm, na⟩, nb⟩, hmem, hfm⟩ := hc
        split at hfm
        · rename_i hnnAB
          cases hfm
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hnnAB
          obtain ⟨i, hiN, hiA, hiB, rfl, rfl, rfl⟩ := pp_mem_zip3_index hmem
          simp only [evalSelect, List.mem_append, List.mem_map] at hr
          rcases hr with ⟨ra, hra, rfl⟩ | ⟨rb, hrb, rfl⟩
          · rw [pp_lookupCell_zip_snd (pp_nodupStrings_sound hndN) (pp_nodupStrings_sound hndA)
              hla (pp_evalSelect_row_names db S a hexa ra hra) hiN]
            exact ha.2.1 _ hnnAB.1 ra hra
          · rw [pp_lookupCell_zip_snd (pp_nodupStrings_sound hndN) (pp_nodupStrings_sound hndB)
              hlb (pp_evalSelect_row_names db S b hexb rb hrb) hiN]
            exact hb.2.1 _ hnnAB.2 rb hrb
        · cases hfm
      · simp [haligned] at hc
    · intro cl hcl r hr
      by_cases haligned : (names.length == a.outputNames.length && names.length == b.outputNames.length &&
          pp_nodupStrings names && pp_nodupStrings a.outputNames && pp_nodupStrings b.outputNames &&
          pp_rowNamesExact a && pp_rowNamesExact b) = true
      · simp only [haligned, ↓reduceIte, pp_unionConstCols, List.mem_filterMap] at hcl
        simp only [Bool.and_eq_true, beq_iff_eq] at haligned
        obtain ⟨⟨⟨⟨⟨⟨hla, hlb⟩, hndN⟩, hndA⟩, hndB⟩, hexa⟩, hexb⟩ := haligned
        obtain ⟨⟨⟨nm, na⟩, nb⟩, hmem, hfm⟩ := hcl
        cases hfa : pa.constCols.find? (·.1 == na) with
        | none => simp [pa, hfa] at hfm
        | some pa' =>
          cases hfb : pb.constCols.find? (·.1 == nb) with
          | none => simp [pa, pb, hfa, hfb] at hfm
          | some pb' =>
            simp only [pa, pb] at hfa hfb
            simp only [hfa, hfb] at hfm
            split at hfm
            · rename_i hveq
              cases hfm
              have hveq' : pa'.2 = pb'.2 := beq_iff_eq.mp hveq
              have hma := List.mem_of_find?_eq_some hfa
              have hmb := List.mem_of_find?_eq_some hfb
              have hna : pa'.1 = na := beq_iff_eq.mp (by simpa using List.find?_some hfa)
              have hnb : pb'.1 = nb := beq_iff_eq.mp (by simpa using List.find?_some hfb)
              obtain ⟨i, hiN, hiA, hiB, rfl, rfl, rfl⟩ := pp_mem_zip3_index hmem
              simp only [evalSelect, List.mem_append, List.mem_map] at hr
              rcases hr with ⟨ra, hra, rfl⟩ | ⟨rb, hrb, rfl⟩
              · rw [pp_lookupCell_zip_snd (pp_nodupStrings_sound hndN) (pp_nodupStrings_sound hndA)
                  hla (pp_evalSelect_row_names db S a hexa ra hra) hiN, ← hna]
                exact ha.2.2.1 pa' hma ra hra
              · rw [pp_lookupCell_zip_snd (pp_nodupStrings_sound hndN) (pp_nodupStrings_sound hndB)
                  hlb (pp_evalSelect_row_names db S b hexb rb hrb) hiN, ← hnb, hveq']
                exact hb.2.2.1 pb' hmb rb hrb
            · cases hfm
      · simp [haligned] at hcl
termination_by sizeOf q
decreasing_by
  · exact hsub_lt
  · simp_wf; omega
  · simp_wf; omega

/-- **`deriveSelectProps_sound`**: `deriveSelectProps` is semantically sound on top-level queries
under `ValidDb m db` and `NotNullDb m db`. -/
theorem deriveSelectProps_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (hnn : NotNullDb m db) (s : Select) :
    PropsSound m db (evalSelect db [] s) (deriveSelectProps m s) :=
  pp_deriveSelectProps_sound hv hnn s []

/-- **`deriveQueryProps_sound`**: `deriveQueryProps` is semantically sound on every database
satisfying `ValidDb m db` and `NotNullDb m db`. -/
theorem deriveQueryProps_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (hnn : NotNullDb m db) (q : Query) :
    PropsSound m db (evalQuery db q) (deriveQueryProps m q) :=
  deriveSelectProps_sound hv hnn q

end Soundness

/-! ## Consumer pass: `propsSimplify` -/

/-- Construct a canonical empty `Select` with output column names `names`. -/
private def pp_emptySelect (names : List String) : Select :=
  .mk false (names.map fun n => (.lit .null, n)) [] [.lit (.bool false)] none [] 0 (some 0)

/-- Apply property-driven simplifications to one `Select` at stack depth `lvl`:
1. Drop redundant `DISTINCT` when the pre-`DISTINCT` plan already has a derived unique key.
2. Fold provably empty (`maxRows = some 0`) queries to a canonical empty `Select`. -/
def propsSimplifySelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let d' :=
      if d then
        let preProps := pp_deriveSelectProps m lvl (.mk false items froms filter grp [] 0 none)
        if preProps.uniqueKeys.isEmpty then true else false
      else false
    let s' := Select.mk d' items froms filter grp ord off lim
    if (pp_deriveSelectProps m lvl s').maxRows == some 0 then
      pp_emptySelect (items.map Prod.snd)
    else s'
  | q@(.unionAll names _ _) =>
    if (pp_deriveSelectProps m lvl q).maxRows == some 0 then
      pp_emptySelect names
    else q

/-- **`propsSimplify`**: bottom-up property-driven simplification using `pp_deriveSelectProps`. -/
def propsSimplify (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (propsSimplifySelect m) 0

theorem propsSimplifySelect_outputNames (m : Mapping) (lvl : Nat) :
    ∀ q : Select, (propsSimplifySelect m lvl q).outputNames = q.outputNames
  | .mk d items froms filter grp ord off lim => by
    simp only [propsSimplifySelect]
    let d' := if d then
        let preProps := pp_deriveSelectProps m lvl (.mk false items froms filter grp [] 0 none)
        if preProps.uniqueKeys.isEmpty then true else false
      else false
    by_cases hz : ((pp_deriveSelectProps m lvl (.mk d' items froms filter grp ord off lim)).maxRows == some 0) = true
    · simp only [d', hz, ↓reduceIte, pp_emptySelect, Select.outputNames, List.map_map, Function.comp_def]
    · simp only [d', hz, ↓reduceIte, Bool.false_eq_true, Select.outputNames]
  | .unionAll names a b => by
    simp only [propsSimplifySelect]
    split
    · simp [pp_emptySelect, Select.outputNames, List.map_map, Function.comp_def]
    · rfl

theorem propsSimplify_outputNames (m : Mapping) (q : Query) :
    (propsSimplify m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (propsSimplifySelect_outputNames m) 0 q

section SimplifySoundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem pp_evalSelect_emptySelect (db : Tables α) (S : Stack α) (names : List String) :
    evalSelect db S (pp_emptySelect names) = [] := by
  simp [pp_emptySelect, evalSelect, evalFroms, holdsAll, evalExpr, Scalar.ofLit_bool,
    isTrue_ofBool, orderRows_nil, window]

theorem propsSimplifySelect_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (hnn : NotNullDb m db) (S : Stack α) (q : Select) :
    evalSelect db S (propsSimplifySelect m S.length q) = evalSelect db S q := by
  cases q with
  | unionAll names a b =>
    simp only [propsSimplifySelect]
    split
    · rename_i hz
      have hsnd := pp_deriveSelectProps_sound hv hnn (.unionAll names a b) S
      have hlen0 := hsnd.2.2.2 0 (beq_iff_eq.mp hz)
      rw [pp_evalSelect_emptySelect, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen0)]
    · rfl
  | mk d items froms filter grp ord off lim =>
    simp only [propsSimplifySelect]
    let d' := if d then
        let preProps := pp_deriveSelectProps m S.length (.mk false items froms filter grp [] 0 none)
        if preProps.uniqueKeys.isEmpty then true else false
      else false
    have hd_eq : evalSelect db S (.mk d' items froms filter grp ord off lim) =
        evalSelect db S (.mk d items froms filter grp ord off lim) := by
      cases d with
      | false => rfl
      | true =>
        simp only [d', ↓reduceIte]
        let preProps := pp_deriveSelectProps m S.length (.mk false items froms filter grp [] 0 none)
        cases hu : preProps.uniqueKeys with
        | nil => simp [hu]
        | cons k ks =>
          simp only [hu, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          have hpre := pp_deriveSelectProps_sound hv hnn (.mk false items froms filter grp [] 0 none) S
          have hk_nd := hpre.1 k (by rw [hu]; exact List.mem_cons_self)
          have hpre_eval : evalSelect db S (.mk false items froms filter grp [] 0 none) =
              (match grp with
                | none => ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map fun lv => (lv, [lv])
                | some [] => [(((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).headD [],
                    (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)]
                | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks)
                    ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)).map fun (g : List (Level α)) => (g.headD [], g)).map
                (fun (p : Level α × List (Level α)) => evalItems db (S ++ [p.1]) p.2 items) := by
            unfold evalSelect
            simp only [orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte]
            rfl
          rw [hpre_eval] at hk_nd
          have hnd_out : ((match grp with
                | none => ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map fun lv => (lv, [lv])
                | some [] => [(((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).headD [],
                    (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)]
                | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks)
                    ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)).map fun (g : List (Level α)) => (g.headD [], g)).map
                (fun (p : Level α × List (Level α)) => evalItems db (S ++ [p.1]) p.2 items)).Nodup :=
            pp_nodup_of_map _ hk_nd
          unfold evalSelect
          simp only [↓reduceIte, Bool.false_eq_true]
          exact congrArg (fun out => window off lim (orderRows ord out)) (pp_uniqueBy_id_of_nodup hnd_out).symm
    by_cases hz : ((pp_deriveSelectProps m S.length (.mk d' items froms filter grp ord off lim)).maxRows == some 0) = true
    · simp only [d', hz, ↓reduceIte]
      have hsnd := pp_deriveSelectProps_sound hv hnn (.mk d' items froms filter grp ord off lim) S
      have hlen0 := hsnd.2.2.2 0 (beq_iff_eq.mp hz)
      rw [pp_evalSelect_emptySelect, ← hd_eq, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen0)]
    · simp only [d', hz, ↓reduceIte]
      exact hd_eq

/-- **`propsSimplify_sound`**: `propsSimplify` preserves `evalQuery db` (exact rows,
multiplicities, and order) on every database satisfying `ValidDb m db` and `NotNullDb m db`. -/
theorem propsSimplify_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (hnn : NotNullDb m db) (q : Query) :
    evalQuery db (propsSimplify m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (propsSimplifySelect_sound hv hnn) [] q

end SimplifySoundness

end CypherLean.Sql
