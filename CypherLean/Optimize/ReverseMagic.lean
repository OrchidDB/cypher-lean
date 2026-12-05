import CypherLean.Optimize.MagicSets
import CypherLean.Optimize.JoinOrder
import CypherLean.Optimize.OrderContract
import CypherLean.Optimize.JoinElim
import CypherLean.Optimize.ReachDistinct

/-!
# Target-Seeded (Reverse) Magic Recursion for Unbounded Trails

When an unbounded recursive query has a selective filter on the target node `b`
and no filter on the source node `a`:
```cypher
MATCH (a:Person)-[:FOLLOWS*1..]->(b:Person)
WHERE b.name = 'Bob'
RETURN a.name AS a, b.name AS b
```
forward `magicSets` seeds the `WITH RECURSIVE` CTE with every row of `a` and
traverses the whole graph before filtering `b.name = 'Bob'` outside the CTE.

`reverseMagicTop` flips the traversal to seed from the filtered target `b` and
walk backward (`far -> near`) using `Item.magicRecTrail`, then joins back to
`a` and `b` on primary keys. Because reversing an edge-distinct simple trail is
a bijection on simple trails of every length `k ≥ 1`, every `(a, b)` pair has
the exact same trail multiplicity in both directions, so `preRows` is preserved
up to `List.Perm` (`reverseMagicTop_preRows`, hence `Observes` in `chooseTopPlan`).
-/

namespace CypherLean.Sql

open CypherLean Optimize

set_option linter.unusedSectionVars false

/-! ## Definitions -/

/-- Check that `et` is a declared self-loop edge table on node table `tt` (with PK `tk`),
matching `(near, far)` in either direction, with edge id `eid`, and unique node labels. -/
def selfLoopEdgeDeclared (m : Mapping) (et : String) (near far eid : List String)
    (tt : String) (tk : List String) : Bool :=
  decide (m.nodes.map (·.label)).Nodup &&
  m.edges.any fun em =>
    em.table == et && em.id == eid && em.sourceLabel == em.targetLabel &&
    ((em.sourceKey == near && em.targetKey == far) || (em.sourceKey == far && em.targetKey == near)) &&
    m.nodes.any fun nm => nm.label == em.sourceLabel && nm.table == tt && nm.key == tk

/-- Check whether `e` is a magic key join equality `col 0 0 tk[i] = col 0 1 ("__mk" ++ i)`
(in either orientation). -/
def isMagicJoinEqAt (tk : List String) (i : Nat) (e : Expr) : Bool :=
  match tk[i]? with
  | none => false
  | some k =>
    let mk := "__mk" ++ toString i
    match e with
    | .cmp .eq (.col 0 0 c1) (.col 0 1 c2) => c1 == k && c2 == mk
    | .cmp .eq (.col 0 1 c2) (.col 0 0 c1) => c1 == k && c2 == mk
    | _ => false

/-- Check that `filter` contains the magic join equality for every `i < tk.length`. -/
def hasAllMagicJoinEqs (tk : List String) (filter : List Expr) : Bool :=
  (List.range tk.length).all fun i => filter.any (isMagicJoinEqAt tk i)

/-- Structural equality check for a single seed item `(Expr.col 0 0 k, "__mk" ++ i)`. -/
def isSeedItemList : List (Expr × String) → List (Expr × String) → Bool
  | [], [] => true
  | (.col 0 0 k1, n1) :: xs, (.col 0 0 k2, n2) :: ys =>
    k1 == k2 && n1 == n2 && isSeedItemList xs ys
  | _, _ => false

private theorem isSeedItemList_eq : ∀ {xs ys : List (Expr × String)},
    isSeedItemList xs ys = true → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons _ _ => cases h
  | cons p xs ih =>
    intro ys h
    cases ys with
    | nil =>
      rcases p with ⟨e1, n1⟩
      cases e1 <;> simp [isSeedItemList] at h
    | cons q ys =>
      rcases p with ⟨e1, n1⟩
      rcases q with ⟨e2, n2⟩
      cases e1 <;> cases e2 <;> try (simp only [isSeedItemList] at h; cases h)
      rename_i l1 p1 c1 l2 p2 c2
      cases l1 <;> cases p1 <;> cases l2 <;> cases p2 <;> try (simp only [isSeedItemList] at h; cases h)
      simp only [isSeedItemList, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hrest⟩ := h
      rw [ih hrest]

/-- Check whether `e` is `Expr.isNotNull (.col 0 0 k)` for some `k ∈ tk`. -/
def isKeyIsNotNull (tk : List String) : Expr → Bool
  | .isNotNull (.col 0 0 k) => tk.any (· == k)
  | _ => false

/-- Check that `seed` is a standard `SELECT DISTINCT` over `tt` whose items are
`mkSeedItems (tk.map (.col 0 0))` and whose filter contains only `tk` `IS NOT NULL`
checks (i.e. unselective full-table seed). -/
def isUnfilteredNodeSeed (tt : String) (tk : List String) (seed : Select) : Bool :=
  match seed with
  | .mk _ sitems [.item (.table st)] sfilt none [] 0 none =>
    st == tt &&
    isSeedItemList sitems (mkSeedItems (tk.map (Expr.col 0 0))) &&
    sfilt.all (isKeyIsNotNull tk)
  | _ => false

/-- Check whether `c` is a target column `"t." ++ rest` or `"__mk" ++ i` for `i < n`. -/
private def isMagicOrTargetCol (n : Nat) (c : String) : Bool :=
  isMagicKeyCol n c || isTargetCol c

/-- Remap `(0, 1, "t." ++ rest)` → `(0, 0, rest)` for building target seed filters. -/
def remapTargetToSeed : Nat → Nat → String → Expr :=
  fun l p c =>
    if l == 0 && p == 1 then
      match stripTargetPrefix c with
      | some rest => .col 0 0 rest
      | none => .col l p c
    else .col l p c

/-- Extract safe filters from `filter` that depend ONLY on `(0, 1, "t." ++ rest)`
and remap them to `(0, 0, rest)` for the target magic seed. -/
def extractTargetSeedFilters (filter : List Expr) : List Expr :=
  filter.filterMap fun e =>
    if seedFilterSafe e &&
        Expr.allCols none (fun l p c => l == 0 && p == 1 && isTargetCol c) 1 e then
      some (Expr.mapCols none remapTargetToSeed 1 e)
    else none

/-- Lookup the `tk[i]` corresponding to `"__mk" ++ i` (if `c` is `"__mk" ++ i` for `i < tk.length`). -/
def lookupMagicKeyCol (tk : List String) (c : String) : Option String :=
  ((List.range tk.length).find? fun i => c == "__mk" ++ toString i).bind fun i => tk[i]?

/-- Remap outer query references when replacing `[table tt, magicRecTrail]` with
`[table tt, revMagicRecTrail, table tt]`:
- `(0, 0, c)` stays `(0, 0, c)` (source `a`)
- `(0, 1, "__mk" ++ i)` → `(0, 0, tk[i])` (equated to `a.tk[i]` in original!)
- `(0, 1, "t." ++ rest)` → `(0, 2, rest)` (target `b` at position 2!) -/
def remapForwardToReverse (tk : List String) : Nat → Nat → String → Expr :=
  fun l p c =>
    if l == 0 && p == 1 then
      match lookupMagicKeyCol tk c with
      | some k => .col 0 0 k
      | none =>
        match stripTargetPrefix c with
        | some rest => .col 0 2 rest
        | none => .col l p c
    else .col l p c

/-- Reverse magic join predicates:
- `a.tk[i] = rev."t." ++ tk[i]` (position 0 joined to position 1 target key)
- `b.tk[i] = rev.__mk_i` (position 2 joined to position 1 magic seed key) -/
def revMagicJoinConds (tk : List String) : List Expr :=
  (tk.map fun k => Expr.cmp .eq (.col 0 0 k) (.col 0 1 ("t." ++ k))) ++
  ((List.range tk.length).filterMap fun i =>
    match tk[i]? with
    | some k => some (Expr.cmp .eq (.col 0 2 k) (.col 0 1 ("__mk" ++ toString i)))
    | none => none)

/-- Check that level-0 references stay within positions `0..1`, and at position 1
only read `"__mk" ++ i` or `"t." ++ rest`. -/
def rmColPred (n : Nat) : Nat → Nat → String → Bool :=
  fun l p c => if l == 0 then p < 2 && (if p == 1 then isMagicOrTargetCol n c else true) else true

/-- Try to flip a forward `magicRecTrail` into a target-seeded reverse `magicRecTrail`
on a top-level ungrouped `SELECT`. -/
def reverseMagicSelect (m : Mapping) : Select → Select
  | q@(.mk d items [.item (.table st), .item (.magicRecTrail seed et near far eid tt tk _ 1 [])]
      filter none ord off lim) =>
    let tgtFilters := extractTargetSeedFilters filter
    if st == tt && !tk.isEmpty && !tgtFilters.isEmpty &&
        selfLoopEdgeDeclared m et near far eid tt tk &&
        isUnfilteredNodeSeed tt tk seed &&
        hasAllMagicJoinEqs tk filter &&
        decide (((List.range tk.length).map fun i => "__mk" ++ toString i).Nodup) &&
        itemsAllCols none (rmColPred tk.length) 1 items &&
        exprsAllCols none (rmColPred tk.length) 1 filter then
      let revSeed : Select :=
        .mk true (mkSeedItems (tk.map (Expr.col 0 0))) [.item (.table tt)]
          (tgtFilters ++ tk.map fun k => .isNotNull (.col 0 0 k)) none [] 0 none
      let revTrail : Item := .magicRecTrail revSeed et far near eid tt tk tk 1 []
      let f := remapForwardToReverse tk
      let items' := itemsMapCols none f 1 items
      let filter' := revMagicJoinConds tk ++ exprsMapCols none f 1 filter
      .mk d items' [.item (.table tt), .item revTrail, .item (.table tt)] filter' none ord off lim
    else q
  | q => q

/-- **`reverseMagicTop`**: flip an unselective forward `magicRecTrail` to a
target-seeded reverse `magicRecTrail` when the target has a filter in `WHERE`. -/
def reverseMagicTop (m : Mapping) : Query → Query
  | q@(.mk d items [.item (.derived inner)] filter none ord off lim) =>
    match inner with
    | .mk _ _ _ _ none [] 0 none =>
      .mk d items [.item (.derived (reverseMagicSelect m inner))] filter none ord off lim
    | _ => q
  | q => reverseMagicSelect m q

theorem reverseMagicSelect_outputNames (m : Mapping) (q : Select) :
    (reverseMagicSelect m q).outputNames = q.outputNames := by
  unfold reverseMagicSelect
  split
  · dsimp only
    split
    · simp [Select.outputNames, itemsMapCols_names]
    · rfl
  · rfl

theorem reverseMagicTop_outputNames (m : Mapping) (q : Query) :
    (reverseMagicTop m q).outputNames = q.outputNames := by
  unfold reverseMagicTop
  split
  · split <;> rfl
  · exact reverseMagicSelect_outputNames m q

/-! ## Soundness: Edge-distinct trail reversal bijection -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

private def rmTagTarget (tr : Row α) : Row α :=
  fun c => match c.data with | 't' :: '.' :: rest => tr ⟨rest⟩ | _ => none

private theorem rmTagTarget_prefix (tr : Row α) (c : String) :
    rmTagTarget tr ("t." ++ c) = tr c := by
  simp [rmTagTarget, String.data_append]

private theorem rmTagTarget_strip {tr : Row α} {c rest : String} (h : stripTargetPrefix c = some rest) :
    rmTagTarget tr c = tr rest := by
  unfold stripTargetPrefix at h
  unfold rmTagTarget
  cases hc : c.data with
  | nil => rw [hc] at h; simp at h
  | cons a l1 =>
    rw [hc] at h
    cases l1 with
    | nil => simp at h
    | cons b l2 =>
      by_cases ha : a = 't'
      · subst ha
        by_cases hb : b = '.'
        · subst hb; simp at h; subst h; rfl
        · split at h
          · rename_i r heq; cases heq; exact absurd rfl hb
          · simp at h
      · split at h
        · rename_i r heq; cases heq; exact absurd rfl ha
        · simp at h

/-- Explicit edge-distinct trails of exact length `k` starting from `cur`. -/
def edgeTrails (edges : List (Row α)) (near far eid : List String) :
    Nat → List (Option α) → List (List (Option α)) → List (List (Row α))
  | 0, _, _ => []
  | 1, cur, used =>
    edges.flatMap fun er =>
      if keyEq cur (near.map er) && !used.contains (eid.map er) then [[er]] else []
  | k + 2, cur, used =>
    edges.flatMap fun er =>
      if keyEq cur (near.map er) && !used.contains (eid.map er) then
        (edgeTrails edges near far eid (k + 1) (far.map er) (used ++ [eid.map er])).map (er :: ·)
      else []

/-- Whether a non-empty list of edges is a valid edge-distinct trail from `src` to `dst`
of length `k` using `edges` along `near → far`. -/
def isTrail (edges : List (Row α)) (near far eid : List String)
    (src dst : List (Option α)) : List (Row α) → Prop
  | [] => False
  | [er] => er ∈ edges ∧ keyEq src (near.map er) = true ∧ keyEq (far.map er) dst = true
  | er :: er2 :: rest =>
    er ∈ edges ∧ keyEq src (near.map er) = true ∧
    eid.map er ∉ ((er2 :: rest).map (eid.map)) ∧
    isTrail edges near far eid (far.map er) dst (er2 :: rest)

/-- Predicate characterizing `path ∈ edgeTrails edges near far eid k cur used` ending at `dst`. -/
private theorem mem_edgeTrails_iff (edges : List (Row α)) (near far eid : List String) :
    ∀ (k : Nat) (cur : List (Option α)) (used : List (List (Option α))) (path : List (Row α)),
      path ∈ edgeTrails edges near far eid k cur used ↔
        path.length = k ∧ k ≥ 1 ∧
        (∀ er ∈ path, er ∈ edges) ∧
        (path.map (eid.map)).Nodup ∧
        (∀ er ∈ path, eid.map er ∉ used) ∧
        (∃ hne : path ≠ [],
          keyEq cur (near.map (path.head hne)) = true ∧
          ∀ i (hi : i + 1 < path.length),
            keyEq (far.map path[i]) (near.map path[i + 1]) = true)
  | 0, _, _, path => by
    simp [edgeTrails]
  | 1, cur, used, path => by
    simp only [edgeTrails, List.mem_flatMap]
    constructor
    · rintro ⟨er, her, hmem⟩
      split at hmem
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at hcond
        simp only [List.mem_singleton] at hmem
        subst hmem
        refine ⟨rfl, Nat.le_refl 1, by simp [her], by simp, by simp [hcond.2],
          ⟨List.cons_ne_nil _ _, hcond.1, fun i hi => by simp at hi⟩⟩
      · cases hmem
    · rintro ⟨hlen, _, hmemE, _, hnotu, ⟨hne, hhead, _⟩⟩
      cases path with
      | nil => exact absurd rfl hne
      | cons er rest =>
        cases rest with
        | cons _ _ => simp at hlen
        | nil =>
          refine ⟨er, hmemE er List.mem_cons_self, ?_⟩
          have hnu : (!used.contains (eid.map er)) = true := by
            cases hc : used.contains (eid.map er) with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp hc) (hnotu er List.mem_cons_self)
          have hhd : keyEq cur (near.map er) = true := hhead
          simp only [hhd, hnu, Bool.and_self, ↓reduceIte, List.mem_singleton]
  | k + 2, cur, used, path => by
    simp only [edgeTrails, List.mem_flatMap]
    constructor
    · rintro ⟨er, her, hmem⟩
      split at hmem
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at hcond
        simp only [List.mem_map] at hmem
        obtain ⟨tl, htl, rfl⟩ := hmem
        have ih := (mem_edgeTrails_iff edges near far eid (k + 1) (far.map er) (used ++ [eid.map er]) tl).mp htl
        obtain ⟨htlen, _, htE, htnd, htnu, ⟨htne, hthead, htchain⟩⟩ := ih
        refine ⟨by simp [htlen], by omega, ?_, ?_, ?_, ⟨List.cons_ne_nil _ _, hcond.1, ?_⟩⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact her
          · exact htE x hxt
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, htnd⟩
          intro hmem_eid
          obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem_eid
          have := htnu x hx
          simp [hxe] at this
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact hcond.2
          · have := htnu x hxt
            exact fun hu => this (List.mem_append_left _ hu)
        · intro i hi
          cases i with
          | zero =>
            cases tl with
            | nil => exact absurd rfl htne
            | cons er2 _ => exact hthead
          | succ i' =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
            exact htchain i' hi
      · cases hmem
    · rintro ⟨hlen, _, hmemE, hnd, hnotu, ⟨hne, hhead, hchain⟩⟩
      cases path with
      | nil => exact absurd rfl hne
      | cons er tl =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have htne : tl ≠ [] := by intro h; subst h; simp at hlen
        refine ⟨er, hmemE er List.mem_cons_self, ?_⟩
        have hnu : (!used.contains (eid.map er)) = true := by
          cases hc : used.contains (eid.map er) with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc) (hnotu er List.mem_cons_self)
        have hhd : keyEq cur (near.map er) = true := hhead
        rw [if_pos (by simp only [hhd, hnu, Bool.and_self])]
        refine List.mem_map.mpr ⟨tl, ?_, rfl⟩
        rw [mem_edgeTrails_iff]
        rw [List.map_cons, List.nodup_cons] at hnd
        refine ⟨hlen, by omega,
          fun x hx => hmemE x (List.mem_cons_of_mem er hx),
          hnd.2,
          fun x hx => ?_,
          ⟨htne, ?_, fun i hi => hchain (i + 1) (by simp; omega)⟩⟩
        · intro hu
          rcases List.mem_append.mp hu with hu1 | hu2
          · exact hnotu x (List.mem_cons_of_mem er hx) hu1
          · simp only [List.mem_singleton] at hu2
            exact hnd.1 (List.mem_map.mpr ⟨x, hx, hu2⟩)
        · cases tl with
          | nil => exact absurd rfl htne
          | cons er2 _ => exact hchain 0 (by simp)

/-- `edgeTrails` has no duplicate trails whenever `edges` itself is `Nodup`. -/
private theorem edgeTrails_nodup (edges : List (Row α)) (near far eid : List String)
    (hnd : edges.Nodup) :
    ∀ (k : Nat) (cur : List (Option α)) (used : List (List (Option α))),
      (edgeTrails edges near far eid k cur used).Nodup
  | 0, _, _ => List.nodup_nil
  | 1, cur, used => by
    simp only [edgeTrails]
    induction edges with
    | nil => exact List.nodup_nil
    | cons er ers ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons]
      split
      · simp only [List.singleton_append, List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hm
        simp only [List.mem_flatMap] at hm
        obtain ⟨er', her', h'⟩ := hm
        split at h'
        · simp only [List.mem_singleton, List.cons.injEq] at h'
          exact hnd.1 (h'.1 ▸ her')
        · cases h'
      · simp only [List.nil_append]
        exact ih hnd.2
  | k + 2, cur, used => by
    simp only [edgeTrails]
    have hsub : ∀ er, (edgeTrails edges near far eid (k + 1) (far.map er) (used ++ [eid.map er])).Nodup :=
      fun er => edgeTrails_nodup edges near far eid hnd (k + 1) _ _
    suffices ∀ es : List (Row α), es.Nodup →
        (es.flatMap fun er =>
          if keyEq cur (near.map er) && !used.contains (eid.map er) then
            (edgeTrails edges near far eid (k + 1) (far.map er) (used ++ [eid.map er])).map (er :: ·)
          else []).Nodup from this edges hnd
    intro es hes
    induction es with
    | nil => exact List.nodup_nil
    | cons er ers ih =>
      rw [List.nodup_cons] at hes
      simp only [List.flatMap_cons]
      split
      · have hnodup_app : ∀ {γ : Type} {a b : List γ}, a.Nodup → b.Nodup →
            (∀ x ∈ a, x ∉ b) → (a ++ b).Nodup := by
          intro γ a b ha hb hdisj
          induction a with
          | nil => exact hb
          | cons x xs iha =>
            rw [List.nodup_cons] at ha
            rw [List.cons_append, List.nodup_cons]
            refine ⟨fun hm => ?_, iha ha.2 fun y hy => hdisj y (List.mem_cons_of_mem x hy)⟩
            rcases List.mem_append.mp hm with h1 | h2
            · exact ha.1 h1
            · exact hdisj x List.mem_cons_self h2
        have hcons_nd : ((edgeTrails edges near far eid (k + 1) (far.map er) (used ++ [eid.map er])).map (er :: ·)).Nodup :=
          List.Pairwise.map (er :: ·) (fun _ _ hne heq => hne (List.cons.inj heq).2) (hsub er)
        apply hnodup_app hcons_nd (ih hes.2)
        intro p hp1 hp2
        obtain ⟨tl, _, rfl⟩ := List.mem_map.mp hp1
        simp only [List.mem_flatMap] at hp2
        obtain ⟨er', her', h'⟩ := hp2
        split at h'
        · obtain ⟨tl', _, hcons⟩ := List.mem_map.mp h'
          have : er' = er := (List.cons.inj hcons).1
          exact hes.1 (this ▸ her')
        · cases h'
      · simp only [List.nil_append]
        exact ih hes.2

/-- Helper: `count` of `flatMap` is the sum of `count`s. -/
private theorem count_flatMap {β γ : Type} [BEq γ] (xs : List β) (f : β → List γ) (y : γ) :
    (xs.flatMap f).count y = (xs.map fun x => (f x).count y).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.count_append, ih]

/-- Helper: `sum` of `map` with `0` everywhere except one unique element `x₀ ∈ xs` (when `xs.Nodup`). -/
private theorem sum_map_ite_unique {β : Type} (xs : List β) (hnd : xs.Nodup)
    (P : β → Prop) [DecidablePred P] (val : β → Nat)
    (x₀ : β) (hx₀ : x₀ ∈ xs) (hP : ∀ x ∈ xs, P x ↔ x = x₀) :
    (xs.map fun x => if P x then val x else 0).sum = val x₀ := by
  induction xs with
  | nil => cases hx₀
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx₀ with hrx | hmem
    · subst hrx
      have hzero : (xs.map fun y => if P y then val y else 0).sum = 0 := by
        have haux : ∀ l : List Nat, (∀ z ∈ l, z = 0) → l.sum = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a as iha => simp [hl a List.mem_cons_self, iha (fun b hb => hl b (List.mem_cons_of_mem a hb))]
        apply haux
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        have hne : y ≠ x₀ := fun h => hnd.1 (h ▸ hy)
        have hnp : ¬P y := fun hp => hne ((hP y (List.mem_cons_of_mem x₀ hy)).mp hp)
        simp [hnp]
      rw [if_pos ((hP x₀ List.mem_cons_self).mpr rfl), hzero, Nat.add_zero]
    · have hne : x ≠ x₀ := fun h => hnd.1 (h ▸ hmem)
      have hnp : ¬P x := fun hp => hne ((hP x List.mem_cons_self).mp hp)
      rw [if_neg hnp, Nat.zero_add]
      exact ih hnd.2 hmem (fun y hy => hP y (List.mem_cons_of_mem x hy))

/-- Helper: `sum` of `map` of a sum of two functions. -/
private theorem sum_map_add {β : Type} (xs : List β) (f g : β → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

/-- Helper: `sum` of `map` of `0` is `0`. -/
private theorem sum_map_zero {β : Type} (xs : List β) :
    (xs.map fun _ => (0 : Nat)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [ih]

/-- Helper: swap order of two nested `sum`s over `xs` and `ys`. -/
private theorem sum_map_comm {β γ : Type} (xs : List β) (ys : List γ) (f : β → γ → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp [sum_map_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_map_add]

/-- When `targets` has unique PK `tk` and every `er ∈ edges` has a unique target `tr ∈ targets`
matching `far.map er`, the count of any output `y` produced by `f` on `recTrailStep` equals
the sum over `tr ∈ targets` of the number of `edgeTrails` ending at `tr` (when `f (rmTagTarget tr) = y`). -/
private theorem count_map_recTrailStep {β : Type} [BEq β] [LawfulBEq β] [DecidableEq β]
    (edges targets : List (Row α)) (near far eid tk : List String)
    (hTgtNd : targets.Nodup)
    (hUniqTgt : ∀ er ∈ edges, ∃ tr ∈ targets,
      targets.filter (fun t => keyEq (far.map er) (tk.map t)) = [tr])
    (f : Row α → β) (y : β) :
    ∀ (k : Nat) (cur : List (Option α)) (used : List (List (Option α))),
      ((recTrailStep edges targets near far eid tk k cur used).map f).count y =
        (targets.map fun tr =>
          if f (rmTagTarget tr) = y then
            ((edgeTrails edges near far eid k cur used).filter fun path =>
              match path.getLast? with
              | some er => keyEq (far.map er) (tk.map tr)
              | none => false).length
          else 0).sum
  | 0, _, _ => by simp [recTrailStep, edgeTrails, sum_map_zero]
  | 1, cur, used => by
    simp only [recTrailStep, edgeTrails, List.map_flatMap]
    rw [count_flatMap]
    have hstep : ∀ er ∈ edges,
        ((if keyEq cur (near.map er) && !used.contains (eid.map er) then
            (targets.filter fun tr => keyEq (far.map er) (tk.map tr)).map rmTagTarget
          else []).map f).count y =
        (targets.map fun tr =>
          if f (rmTagTarget tr) = y then
            ((if keyEq cur (near.map er) && !used.contains (eid.map er) then [[er]] else []).filter fun path =>
              match path.getLast? with
              | some e => keyEq (far.map e) (tk.map tr)
              | none => false).length
          else 0).sum := by
      intro er her
      split
      · obtain ⟨tr₀, htr₀, hfilt⟩ := hUniqTgt er her
        rw [hfilt]
        simp only [List.map_singleton, List.count_singleton]
        have hP : ∀ tr ∈ targets, keyEq (far.map er) (tk.map tr) = true ↔ tr = tr₀ := by
          intro tr htr
          constructor
          · intro hkeq
            have : tr ∈ targets.filter (fun t => keyEq (far.map er) (tk.map t)) :=
              List.mem_filter.mpr ⟨htr, hkeq⟩
            rw [hfilt, List.mem_singleton] at this
            exact this
          · rintro rfl
            have : tr ∈ targets.filter (fun t => keyEq (far.map er) (tk.map t)) := by
              rw [hfilt]; exact List.mem_cons_self
            exact (List.mem_filter.mp this).2
        have hmap_eq : (targets.map fun tr =>
            if f (rmTagTarget tr) = y then
              (([[er]] : List (List (Row α))).filter fun path =>
                match path.getLast? with
                | some e => keyEq (far.map e) (tk.map tr)
                | none => false).length
            else 0) =
            targets.map fun tr =>
              if keyEq (far.map er) (tk.map tr) = true then
                (if f (rmTagTarget tr) = y then 1 else 0)
              else 0 := by
          apply List.map_congr_left; intro tr _
          simp only [List.filter_cons, List.filter_nil, List.getLast?_singleton]
          by_cases h1 : f (rmTagTarget tr) = y <;> cases h2 : keyEq (far.map er) (tk.map tr) <;> simp [h1, h2]
        rw [hmap_eq, sum_map_ite_unique targets hTgtNd _ _ tr₀ htr₀ hP]
        by_cases hfy : f (rmTagTarget tr₀) = y
        · simp [hfy]
        · simp [hfy, show (y == f (rmTagTarget tr₀)) = false by simp [Ne.symm hfy]]
      · simp [sum_map_zero]
    have hgoal_eq : (edges.map fun er =>
        ((if keyEq cur (near.map er) && !used.contains (eid.map er) then
            (targets.filter fun tr => keyEq (far.map er) (tk.map tr)).map rmTagTarget
          else []).map f).count y) =
        edges.map fun er =>
          (targets.map fun tr =>
            if f (rmTagTarget tr) = y then
              ((if keyEq cur (near.map er) && !used.contains (eid.map er) then [[er]] else []).filter fun path =>
                match path.getLast? with
                | some e => keyEq (far.map e) (tk.map tr)
                | none => false).length
            else 0).sum :=
      List.map_congr_left hstep
    change (edges.map fun er =>
      ((if keyEq cur (near.map er) && !used.contains (eid.map er) then
          (targets.filter fun tr => keyEq (far.map er) (tk.map tr)).map rmTagTarget
        else []).map f).count y).sum = _
    rw [hgoal_eq, sum_map_comm]
    congr 1; apply List.map_congr_left; intro tr _
    by_cases hfy : f (rmTagTarget tr) = y
    · simp only [hfy, ↓reduceIte]
      have hlen_fm : ∀ (es : List (Row α)) (g : Row α → List (List (Row α))) (P : List (Row α) → Bool),
          ((es.flatMap g).filter P).length = (es.map fun e => ((g e).filter P).length).sum := by
        intro es g P
        induction es with
        | nil => rfl
        | cons e es ih => simp [List.flatMap_cons, List.filter_append, ih]
      exact (hlen_fm edges _ _).symm
    · simp [hfy, sum_map_zero]
  | k + 2, cur, used => by
    simp only [recTrailStep, edgeTrails, List.map_flatMap]
    rw [count_flatMap]
    have hstep : ∀ er ∈ edges,
        ((if keyEq cur (near.map er) && !used.contains (eid.map er) then
            (targets.filter fun tr => keyEq (far.map er) (tk.map tr)).flatMap fun tr =>
              recTrailStep edges targets near far eid tk (k + 1) (tk.map tr) (used ++ [eid.map er])
          else []).map f).count y =
        (targets.map fun tr =>
          if f (rmTagTarget tr) = y then
            ((if keyEq cur (near.map er) && !used.contains (eid.map er) then
                (edgeTrails edges near far eid (k + 1) (far.map er) (used ++ [eid.map er])).map (er :: ·)
              else []).filter fun path =>
              match path.getLast? with
              | some e => keyEq (far.map e) (tk.map tr)
              | none => false).length
          else 0).sum := by
      intro er her
      split
      · obtain ⟨tr₀, htr₀, hfilt⟩ := hUniqTgt er her
        rw [hfilt]
        simp only [List.flatMap_singleton]
        have hkeq₀ : keyEq (far.map er) (tk.map tr₀) = true := by
          have : tr₀ ∈ targets.filter (fun t => keyEq (far.map er) (tk.map t)) := by
            rw [hfilt]; exact List.mem_cons_self
          exact (List.mem_filter.mp this).2
        have heq_key : tk.map tr₀ = far.map er := ((keyEq_eq_iff (far.map er) (tk.map tr₀)).mp hkeq₀).1.symm
        rw [heq_key, count_map_recTrailStep edges targets near far eid tk hTgtNd hUniqTgt f y (k + 1)]
        congr 1; apply List.map_congr_left; intro tr _
        by_cases hfy : f (rmTagTarget tr) = y
        · simp only [hfy, ↓reduceIte]
          have hne_all : ∀ p ∈ edgeTrails edges near far eid (k + 1) (far.map er) (used ++ [eid.map er]),
              p ≠ [] := by
            intro p hp
            exact ((mem_edgeTrails_iff edges near far eid (k + 1) _ _ p).mp hp).2.2.2.2.2.1
          have hflt_map : ∀ (ps : List (List (Row α))), (∀ p ∈ ps, p ≠ []) →
              ((ps.map (er :: ·)).filter fun path =>
                match path.getLast? with | some e => keyEq (far.map e) (tk.map tr) | none => false).length =
              (ps.filter fun path =>
                match path.getLast? with | some e => keyEq (far.map e) (tk.map tr) | none => false).length := by
            intro ps hps
            induction ps with
            | nil => rfl
            | cons p rest ih =>
              have hpne : p ≠ [] := hps p List.mem_cons_self
              have hgl : (er :: p).getLast? = p.getLast? := by
                cases p with
                | nil => exact absurd rfl hpne
                | cons _ _ => simp [List.getLast?_cons_cons]
              simp only [List.map_cons, List.filter_cons, hgl]
              cases (match p.getLast? with | some e => keyEq (far.map e) (tk.map tr) | none => false) with
              | true => simp [ih (fun q hq => hps q (List.mem_cons_of_mem p hq))]
              | false => exact ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
          exact (hflt_map _ hne_all).symm
        · simp [hfy]
      · simp [sum_map_zero]
    have hcongr : (edges.map fun er =>
        ((if keyEq cur (near.map er) && !used.contains (eid.map er) then
            (targets.filter fun tr => keyEq (far.map er) (tk.map tr)).flatMap fun tr =>
              recTrailStep edges targets near far eid tk (k + 1) (tk.map tr) (used ++ [eid.map er])
          else []).map f).count y) =
        edges.map fun er =>
          (targets.map fun tr =>
            if f (rmTagTarget tr) = y then
              ((if keyEq cur (near.map er) && !used.contains (eid.map er) then
                  (edgeTrails edges near far eid (k + 1) (far.map er) (used ++ [eid.map er])).map (er :: ·)
                else []).filter fun path =>
                match path.getLast? with
                | some e => keyEq (far.map e) (tk.map tr)
                | none => false).length
            else 0).sum :=
      List.map_congr_left hstep
    rw [hcongr, sum_map_comm]
    congr 1; apply List.map_congr_left; intro tr _
    by_cases hfy : f (rmTagTarget tr) = y
    · simp only [hfy, ↓reduceIte]
      have hlen_fm : ∀ (es : List (Row α)) (g : Row α → List (List (Row α))) (P : List (Row α) → Bool),
          ((es.flatMap g).filter P).length = (es.map fun e => ((g e).filter P).length).sum := by
        intro es g P
        induction es with
        | nil => rfl
        | cons e es ih => simp [List.flatMap_cons, List.filter_append, ih]
      exact (hlen_fm edges _ _).symm
    · simp [hfy, sum_map_zero]

/-- If `a` is `Nodup` and every element of `a` is in `b`, then `a.length ≤ b.length`
(needs no `DecidableEq`, using `List.append_of_mem`). -/
private theorem nodup_length_le_of_subset {γ : Type} :
    ∀ {a b : List γ}, a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, b, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem (hsub x List.mem_cons_self)
    have hsub' : ∀ y ∈ xs, y ∈ l1 ++ l2 := by
      intro y hy
      have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
      have hmem := hsub y (List.mem_cons_of_mem x hy)
      simp only [List.mem_append, List.mem_cons] at hmem ⊢
      rcases hmem with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd rfl hne
      · exact Or.inr h2
    have ih := nodup_length_le_of_subset hnd.2 hsub'
    simp only [List.length_append, List.length_cons] at ih ⊢
    omega

/-- Two `Nodup` lists with a bijection via `List.reverse` have equal length. -/
private theorem length_eq_of_reverse_bij {β : Type} (l₁ l₂ : List (List β))
    (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (h12 : ∀ p ∈ l₁, p.reverse ∈ l₂) (h21 : ∀ p ∈ l₂, p.reverse ∈ l₁) :
    l₁.length = l₂.length := by
  have hmap_nd : (l₁.map List.reverse).Nodup :=
    List.Pairwise.map List.reverse (fun a b hne heq => hne (by have := congrArg List.reverse heq; simpa using this)) h1
  have hle1 : (l₁.map List.reverse).length ≤ l₂.length :=
    nodup_length_le_of_subset hmap_nd fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact h12 p hp
  have hle2 : l₂.length ≤ (l₁.map List.reverse).length :=
    nodup_length_le_of_subset h2 fun q hq =>
      List.mem_map.mpr ⟨q.reverse, h21 q hq, List.reverse_reverse q⟩
  simp only [List.length_map] at hle1 hle2
  omega

/-- **Trail reversal bijection**: the number of edge-distinct trails of length `k` from
`a_key` to `b_key` along `near → far` equals the number of edge-distinct trails of length `k`
from `b_key` to `a_key` along `far → near`. -/
theorem edgeTrails_reverse_length (edges : List (Row α)) (near far eid : List String)
    (hnd : edges.Nodup) (k : Nat) (a_key b_key : List (Option α)) :
    ((edgeTrails edges near far eid k a_key []).filter fun path =>
      match path.getLast? with | some er => keyEq (far.map er) b_key | none => false).length =
    ((edgeTrails edges far near eid k b_key []).filter fun path =>
      match path.getLast? with | some er => keyEq (near.map er) a_key | none => false).length := by
  have hbij : ∀ (n f : List String) (s t : List (Option α)) (p : List (Row α)),
      p ∈ (edgeTrails edges n f eid k s []).filter (fun path =>
        match path.getLast? with | some er => keyEq (f.map er) t | none => false) →
      p.reverse ∈ (edgeTrails edges f n eid k t []).filter (fun path =>
        match path.getLast? with | some er => keyEq (n.map er) s | none => false) := by
    intro n f s t p hp
    simp only [List.mem_filter] at hp
    obtain ⟨hpE, hpLast⟩ := hp
    rw [mem_edgeTrails_iff] at hpE
    obtain ⟨hlen, hk1, hmemE, hndE, _, ⟨hne, hhead, hchain⟩⟩ := hpE
    have hrev_ne : p.reverse ≠ [] := by intro h; exact hne (List.reverse_eq_nil_iff.mp h)
    have hgetLast_some : ∀ (l : List (Row α)) (hl : l ≠ []), l.getLast? = some (l.getLast hl) := by
      intro l hl
      induction l with
      | nil => exact absurd rfl hl
      | cons a as ih =>
        cases as with
        | nil => rfl
        | cons b bs =>
          simp only [List.getLast?_cons_cons, List.getLast]
          exact ih (List.cons_ne_nil _ _)
    have hlast_eq : p.getLast? = some (p.getLast hne) := hgetLast_some p hne
    rw [hlast_eq] at hpLast
    simp only [List.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [mem_edgeTrails_iff]
      refine ⟨by simp [hlen], hk1, fun er her => hmemE er (List.mem_reverse.mp her),
        ?_, fun _ _ => by simp, ⟨hrev_ne, ?_, ?_⟩⟩
      · rw [List.map_reverse]
        have hnd_rev : ∀ {γ : Type} {l : List γ}, l.Nodup → l.reverse.Nodup := by
          intro γ l hl
          induction l with
          | nil => exact List.nodup_nil
          | cons a as ih =>
            rw [List.nodup_cons] at hl
            rw [List.reverse_cons]
            have happ : ∀ (xs : List γ), xs.Nodup → a ∉ xs → (xs ++ [a]).Nodup := by
              intro xs hxs ha
              induction xs with
              | nil => exact List.pairwise_singleton _ a
              | cons y ys ihy =>
                rw [List.nodup_cons] at hxs
                rw [List.cons_append, List.nodup_cons]
                refine ⟨fun hm => ?_, ihy hxs.2 fun h => ha (List.mem_cons_of_mem y h)⟩
                rcases List.mem_append.mp hm with h1 | h2
                · exact hxs.1 h1
                · simp only [List.mem_singleton] at h2
                  exact ha (h2 ▸ List.mem_cons_self)
            exact happ as.reverse (ih hl.2) (fun h => hl.1 (List.mem_reverse.mp h))
        exact hnd_rev hndE
      · rw [List.head_reverse hrev_ne, keyEq_comm]
        exact hpLast
      · intro i hi
        simp only [List.length_reverse] at hi
        rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)]
        have hj : p.length - 1 - (i + 1) + 1 < p.length := by omega
        have heq_idx : p.length - 1 - (i + 1) + 1 = p.length - 1 - i := by omega
        have hc := hchain (p.length - 1 - (i + 1)) hj
        have hget_eq : p[p.length - 1 - (i + 1) + 1]'hj = p[p.length - 1 - i]'(by omega) := by
          congr 1
        rw [hget_eq] at hc
        rw [keyEq_comm]
        exact hc
    · have hgl_app : ∀ (xs : List (Row α)) (a : Row α) (hne' : xs ++ [a] ≠ []),
          (xs ++ [a]).getLast hne' = a := by
        intro xs a
        induction xs with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hne'
          cases xs with
          | nil => rfl
          | cons y ys => exact ih (by simp)
      have hgl_rev : p.reverse.getLast hrev_ne = p.head hne := by
        cases p with
        | nil => exact absurd rfl hne
        | cons a as =>
          simp only [List.reverse_cons, List.head_cons]
          exact hgl_app as.reverse a _
      rw [hgetLast_some p.reverse hrev_ne, hgl_rev]
      dsimp only
      rw [keyEq_comm]
      exact hhead
  exact length_eq_of_reverse_bij _ _
    ((edgeTrails_nodup edges near far eid hnd k a_key []).filter _)
    ((edgeTrails_nodup edges far near eid hnd k b_key []).filter _)
    (hbij near far a_key b_key)
    (hbij far near b_key a_key)

/-- Total number of edge-distinct trails of length `1..edges.length` from `a_key` to `b_key`. -/
private def totalTrailCount (edges : List (Row α)) (near far eid : List String)
    (a_key b_key : List (Option α)) : Nat :=
  ((List.range' 1 edges.length).map fun k =>
    ((edgeTrails edges near far eid k a_key []).filter fun path =>
      match path.getLast? with | some er => keyEq (far.map er) b_key | none => false).length).sum

private theorem totalTrailCount_reverse (edges : List (Row α)) (near far eid : List String)
    (hnd : edges.Nodup) (a_key b_key : List (Option α)) :
    totalTrailCount edges far near eid b_key a_key =
      totalTrailCount edges near far eid a_key b_key := by
  unfold totalTrailCount
  congr 1; apply List.map_congr_left; intro k _
  exact (edgeTrails_reverse_length edges near far eid hnd k a_key b_key).symm

/-- Exact count of mapped outputs from `evalRecTrail ... 1`. -/
private theorem count_map_evalRecTrail {β : Type} [BEq β] [LawfulBEq β] [DecidableEq β]
    (edges targets : List (Row α)) (near far eid tk : List String)
    (hTgtNd : targets.Nodup)
    (hUniqTgt : ∀ er ∈ edges, ∃ tr ∈ targets,
      targets.filter (fun t => keyEq (far.map er) (tk.map t)) = [tr])
    (src : List (Option α)) (hsrc : (!(src.any Option.isNone || src.isEmpty)) = true)
    (f : Row α → β) (y : β) :
    ((evalRecTrail edges targets near far eid tk 1 src [] []).map f).count y =
      (targets.map fun tr =>
        if f (rmTagTarget tr) = y then totalTrailCount edges near far eid src (tk.map tr) else 0).sum := by
  unfold evalRecTrail
  have hsf : (src.any Option.isNone || src.isEmpty) = false := by
    cases hb : (src.any Option.isNone || src.isEmpty) with | true => simp [hb] at hsrc | false => rfl
  rw [if_neg (by simp [hsf]), show edges.length + 1 - 1 = edges.length by omega]
  simp only [List.map_flatMap]
  rw [count_flatMap]
  have hcongr : ((List.range' 1 edges.length).map fun k =>
      ((match k with
        | 0 => [lookupCell []]
        | k' + 1 => recTrailStep edges targets near far eid tk (k' + 1) src []).map f).count y) =
      (List.range' 1 edges.length).map fun k =>
        (targets.map fun tr =>
          if f (rmTagTarget tr) = y then
            ((edgeTrails edges near far eid k src []).filter fun path =>
              match path.getLast? with | some er => keyEq (far.map er) (tk.map tr) | none => false).length
          else 0).sum := by
    apply List.map_congr_left; intro k hk
    simp only [List.mem_range'_1] at hk
    cases k with
    | zero => omega
    | succ k' => exact count_map_recTrailStep edges targets near far eid tk hTgtNd hUniqTgt f y (k' + 1) src []
  have hmap_match : ((List.range' 1 edges.length).map fun k =>
      (List.map f (match k with
        | 0 => [lookupCell []]
        | k' + 1 => recTrailStep edges targets near far eid tk (k' + 1) src [])).count y) =
      (List.range' 1 edges.length).map fun k =>
        (targets.map fun tr =>
          if f (rmTagTarget tr) = y then
            ((edgeTrails edges near far eid k src []).filter fun path =>
              match path.getLast? with | some er => keyEq (far.map er) (tk.map tr) | none => false).length
          else 0).sum := hcongr
  change ((List.range' 1 edges.length).map fun k =>
      (List.map f (match k with
        | 0 => [lookupCell []]
        | k' + 1 => recTrailStep edges targets near far eid tk (k' + 1) src [])).count y).sum = _
  rw [hmap_match, sum_map_comm]
  congr 1; apply List.map_congr_left; intro tr _
  by_cases hfy : f (rmTagTarget tr) = y
  · simp only [hfy, ↓reduceIte]; rfl
  · simp [hfy, sum_map_zero]

/-- On `ValidDb` + `RefIntegrity`, a declared self-loop edge table gives unique
non-null endpoints in BOTH directions and `Nodup` on both tables. -/
private theorem selfLoopEdge_props {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db)
    {et : String} {near far eid : List String} {tt : String} {tk : List String}
    (h : selfLoopEdgeDeclared m et near far eid tt tk = true) :
    (db tt).Nodup ∧ (db et).Nodup ∧
    (∀ r ∈ db tt, ∀ k ∈ tk, (r k).isSome) ∧
    (∀ r₁ ∈ db tt, ∀ r₂ ∈ db tt, tk.map r₁ = tk.map r₂ → r₁ = r₂) ∧
    (∀ er ∈ db et, ∃ tr ∈ db tt, (db tt).filter (fun t => keyEq (far.map er) (tk.map t)) = [tr]) ∧
    (∀ er ∈ db et, ∃ sr ∈ db tt, (db tt).filter (fun s => keyEq (near.map er) (tk.map s)) = [sr]) := by
  simp only [selfLoopEdgeDeclared, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hndLbl, hem⟩ := h
  obtain ⟨em, hem_mem, hcond⟩ := List.any_eq_true.mp hem
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
  obtain ⟨⟨⟨⟨rfl, rfl⟩, hsameLbl⟩, hdir⟩, hnm⟩ := hcond
  obtain ⟨nm, hnm_mem, hnm_cond⟩ := List.any_eq_true.mp hnm
  simp only [Bool.and_eq_true, beq_iff_eq] at hnm_cond
  obtain ⟨⟨hlbl, rfl⟩, rfl⟩ := hnm_cond
  have hvn := hv.1 nm hnm_mem
  have hve := hv.2 em hem_mem
  have hnodup_tt : (db nm.table).Nodup :=
    hvn.2.imp fun hne heq => hne (by subst heq; rfl)
  have hnodup_et : (db em.table).Nodup :=
    hve.2.1.imp fun hne heq => hne (by subst heq; rfl)
  have huniq_tt : ∀ r₁ ∈ db nm.table, ∀ r₂ ∈ db nm.table, nm.key.map r₁ = nm.key.map r₂ → r₁ = r₂ :=
    fun r₁ h₁ r₂ h₂ heq => pairwise_unique hvn.2 h₁ h₂ (fun h' => h' heq) (fun h' => h' heq.symm)
  have hfilter_eq : ∀ (key : List (Option α)) (r₀ : Row α),
      r₀ ∈ db nm.table → keyEq key (nm.key.map r₀) = true →
      (db nm.table).filter (fun t => keyEq key (nm.key.map t)) = [r₀] := by
    intro key r₀ hr₀ hkeq
    have hkey : key = nm.key.map r₀ := ((keyEq_eq_iff key (nm.key.map r₀)).mp hkeq).1
    have hall : ∀ t ∈ (db nm.table).filter (fun t => keyEq key (nm.key.map t)), t = r₀ := by
      intro t ht
      simp only [List.mem_filter] at ht
      have htkey := ((keyEq_eq_iff key (nm.key.map t)).mp ht.2).1
      exact huniq_tt t ht.1 r₀ hr₀ (htkey.symm.trans hkey)
    have hmem : r₀ ∈ (db nm.table).filter (fun t => keyEq key (nm.key.map t)) :=
      List.mem_filter.mpr ⟨hr₀, hkeq⟩
    have hndf : ((db nm.table).filter (fun t => keyEq key (nm.key.map t))).Nodup := hnodup_tt.filter _
    cases hf : (db nm.table).filter (fun t => keyEq key (nm.key.map t)) with
    | nil => rw [hf] at hmem; cases hmem
    | cons x xs =>
      rw [hf] at hndf hall
      have hx : x = r₀ := hall x List.mem_cons_self
      subst hx
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy : y = x := hall y (List.mem_cons_of_mem x List.mem_cons_self)
        subst hy
        rw [List.nodup_cons] at hndf
        exact absurd List.mem_cons_self hndf.1
  have hfrom : ∀ er ∈ db em.table, ∃ sr ∈ db nm.table,
      (db nm.table).filter (fun s => keyEq (em.sourceKey.map er) (nm.key.map s)) = [sr] := by
    intro er her
    obtain ⟨⟨ns, hns, hns_lbl, sr, hsr, hkeq⟩, _⟩ := href em hem_mem er her
    have heq : ns = nm := unique_node_by_label hndLbl hns hnm_mem (by rw [hns_lbl, hlbl])
    subst heq
    exact ⟨sr, hsr, hfilter_eq _ sr hsr (by rw [keyEq_comm]; exact hkeq)⟩
  have hto : ∀ er ∈ db em.table, ∃ tr ∈ db nm.table,
      (db nm.table).filter (fun t => keyEq (em.targetKey.map er) (nm.key.map t)) = [tr] := by
    intro er her
    obtain ⟨_, ⟨nt, hnt, hnt_lbl, tr, htr, hkeq⟩⟩ := href em hem_mem er her
    have heq : nt = nm := unique_node_by_label hndLbl hnt hnm_mem (by rw [hnt_lbl, ← hsameLbl, hlbl])
    subst heq
    exact ⟨tr, htr, hfilter_eq _ tr htr (by rw [keyEq_comm]; exact hkeq)⟩
  refine ⟨hnodup_tt, hnodup_et, hvn.1, huniq_tt, ?_, ?_⟩
  · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hto
    · exact hfrom
  · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hfrom
    · exact hto

/-! ## `MapColsSpec` for `remapTargetToSeed` and `remapForwardToReverse` -/

private def TargetToSeedRel (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧ 0 < S₁.length ∧
  (∀ l, l ≠ 0 → S₁[l]? = S₂[l]?) ∧
  ∀ lv₁ lv₂, S₁[0]? = some lv₁ → S₂[0]? = some lv₂ →
    ∃ sr fwdMrow tr,
      lv₁ = [sr, fwdMrow] ∧ lv₂ = [tr] ∧
      (∀ c rest, stripTargetPrefix c = some rest → fwdMrow c = tr rest)

private theorem targetToSeed_spec (db : Tables α) :
    MapColsSpec db none (fun l p c => l == 0 && p == 1 && isTargetCol c)
      remapTargetToSeed TargetToSeedRel where
  push _ S₁ S₂ lv h _ := by
    obtain ⟨hlen, hlt, hoth, hlv⟩ := h
    refine ⟨by simp [hlen], by simp, fun l hl => ?_, fun lv₁ lv₂ h1 h2 => ?_⟩
    · by_cases hlt1 : l < S₁.length
      · rw [List.getElem?_append_left hlt1, List.getElem?_append_left (by omega)]
        exact hoth l hl
      · by_cases hlt2 : l < S₁.length + 1
        · have heq : l = S₁.length := by omega
          subst heq; simp [hlen]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rw [List.getElem?_append_left hlt] at h1
      rw [List.getElem?_append_left (by omega)] at h2
      exact hlv lv₁ lv₂ h1 h2
  onStop _ _ _ _ h := by cases h
  onCol _ S₁ S₂ _ _ l p c h _ hpred := by
    obtain ⟨hlen, hlt, _, hlv⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    obtain ⟨⟨rfl, rfl⟩, htc⟩ := hpred
    obtain ⟨rest, hstrip⟩ := Option.isSome_iff_exists.mp htc
    simp only [remapTargetToSeed, beq_self_eq_true, Bool.and_self, ↓reduceIte, hstrip,
      evalExpr, lookupCol]
    cases h1 : S₁[0]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr hlt)
    | some lv₁ =>
      cases h2 : S₂[0]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
      | some lv₂ =>
        obtain ⟨sr, fwdMrow, tr, rfl, rfl, htgt⟩ := hlv lv₁ lv₂ h1 h2
        exact (htgt c rest hstrip).symm

private def FwdToRevRel (tk : List String) (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧ 0 < S₁.length ∧
  (∀ l, l ≠ 0 → S₁[l]? = S₂[l]?) ∧
  ∀ lv₁ lv₂, S₁[0]? = some lv₁ → S₂[0]? = some lv₂ →
    ∃ sr fwdMrow revMrow tr,
      lv₁ = [sr, fwdMrow] ∧ lv₂ = [sr, revMrow, tr] ∧
      (∀ i < tk.length, fwdMrow ("__mk" ++ toString i) = sr (tk[i]?.getD "")) ∧
      (∀ c rest, stripTargetPrefix c = some rest → fwdMrow c = tr rest)

private theorem fwdToRev_spec (db : Tables α) (tk : List String) :
    MapColsSpec db none (rmColPred tk.length)
      (remapForwardToReverse tk) (FwdToRevRel tk) where
  push _ S₁ S₂ lv h _ := by
    obtain ⟨hlen, hlt, hoth, hlv⟩ := h
    refine ⟨by simp [hlen], by simp, fun l hl => ?_, fun lv₁ lv₂ h1 h2 => ?_⟩
    · by_cases hlt1 : l < S₁.length
      · rw [List.getElem?_append_left hlt1, List.getElem?_append_left (by omega)]
        exact hoth l hl
      · by_cases hlt2 : l < S₁.length + 1
        · have heq : l = S₁.length := by omega
          subst heq; simp [hlen]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rw [List.getElem?_append_left hlt] at h1
      rw [List.getElem?_append_left (by omega)] at h2
      exact hlv lv₁ lv₂ h1 h2
  onStop _ _ _ _ h := by cases h
  onCol _ S₁ S₂ _ _ l p c h _ hpred := by
    obtain ⟨hlen, hlt, hoth, hlv⟩ := h
    simp only [remapForwardToReverse]
    by_cases hl : l = 0
    · subst hl
      cases h1 : S₁[0]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr hlt)
      | some lv₁ =>
        cases h2 : S₂[0]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
        | some lv₂ =>
          obtain ⟨sr, fwdMrow, revMrow, tr, rfl, rfl, hmk, htgt⟩ := hlv lv₁ lv₂ h1 h2
          simp only [rmColPred, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpred
          obtain ⟨hp2, hpred1⟩ := hpred
          by_cases hp : p = 1
          · subst hp
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
            simp only [beq_self_eq_true, ↓reduceIte, isMagicOrTargetCol, Bool.or_eq_true] at hpred1
            cases hfind : (List.range tk.length).find? (fun i => c == "__mk" ++ toString i) with
            | some i =>
              have hi_mem := List.mem_of_find?_eq_some hfind
              have hi_lt : i < tk.length := List.mem_range.mp hi_mem
              have hci : c = "__mk" ++ toString i := by
                have := List.find?_some hfind; simpa using this
              subst hci
              have hget : ∃ k, tk[i]? = some k := ⟨tk[i], List.getElem?_eq_getElem hi_lt⟩
              obtain ⟨k, hk⟩ := hget
              simp only [lookupMagicKeyCol, hfind, Option.bind, hk, evalExpr, lookupCol, h1, h2,
                List.getElem?_cons_zero, List.getElem?_cons_succ]
              have := hmk i hi_lt
              rw [hk] at this
              simp only [Option.getD_some] at this
              exact this.symm
            | none =>
              have hnotmk : isMagicKeyCol tk.length c = false := by
                unfold isMagicKeyCol
                apply Bool.eq_false_iff.mpr
                intro hany
                obtain ⟨i, hi, hci⟩ := List.any_eq_true.mp hany
                have := (List.find?_eq_none.mp hfind) i hi
                exact this hci
              have htc : isTargetCol c = true := by
                rcases hpred1 with hm | ht
                · rw [hnotmk] at hm; cases hm
                · exact ht
              obtain ⟨rest, hstrip⟩ := Option.isSome_iff_exists.mp htc
              simp only [lookupMagicKeyCol, hfind, Option.bind, hstrip, evalExpr, lookupCol, h1, h2,
                List.getElem?_cons_zero, List.getElem?_cons_succ]
              exact (htgt c rest hstrip).symm
          · simp only [beq_self_eq_true, beq_iff_eq, hp, Bool.true_and, ↓reduceIte,
              evalExpr, lookupCol, h1, h2]
            have hp0 : p = 0 := by omega
            subst hp0; rfl
    · have hlf : (l == 0) = false := beq_eq_false_iff_ne.mpr hl
      simp only [hlf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol]
      rw [hoth l hl]

/-! ## Seed key extraction, magic row helpers, and `reverseMagicTop_preRows` -/

private def mkMagicRow (n : Nat) (sk : List (Option α)) (row : Row α) : Row α :=
  fun c =>
    match (List.range n).find? (fun i => c == "__mk" ++ toString i) with
    | some i => sk[i]?.join
    | none => row c

private theorem mkMagicRow_mk (n : Nat) (sk : List (Option α)) (row : Row α)
    (hnd : ((List.range n).map fun i => "__mk" ++ toString i).Nodup)
    (i : Nat) (hi : i < n) :
    mkMagicRow n sk row ("__mk" ++ toString i) = sk[i]?.join := by
  unfold mkMagicRow
  have hmem : i ∈ List.range n := List.mem_range.mpr hi
  have haux : ∀ (l : List Nat),
      (l.map fun j => "__mk" ++ toString j).Nodup → i ∈ l →
      l.find? (fun j => ("__mk" ++ toString i) == "__mk" ++ toString j) = some i := by
    intro l
    induction l with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      intro hnd' hm
      rw [List.map_cons, List.nodup_cons] at hnd'
      simp only [List.find?_cons]
      cases hx : (("__mk" ++ toString i) == "__mk" ++ toString x) with
      | true =>
        have heq : "__mk" ++ toString i = "__mk" ++ toString x := by simpa using hx
        rcases List.mem_cons.mp hm with rfl | hxs
        · rfl
        · exact absurd (List.mem_map.mpr ⟨i, hxs, heq⟩) hnd'.1
      | false =>
        rcases List.mem_cons.mp hm with rfl | hxs
        · simp at hx
        · exact ih hnd'.2 hxs
  simp [haux (List.range n) hnd hmem]

private theorem mkMagicRow_target (n : Nat) (sk : List (Option α)) (row : Row α)
    (c : String) (hstrip : (stripTargetPrefix c).isSome = true) :
    mkMagicRow n sk row c = row c := by
  unfold mkMagicRow
  have hnone : (List.range n).find? (fun j => c == "__mk" ++ toString j) = none := by
    apply List.find?_eq_none.mpr
    intro j _ hbeq
    simp only [beq_iff_eq] at hbeq
    subst hbeq
    simp [stripTargetPrefix, String.data_append] at hstrip
  simp [hnone]

private theorem evalSeedRow_keys (db : Tables α) (tk : List String)
    (hnd : ((List.range tk.length).map fun i => "__mk" ++ toString i).Nodup)
    (r : Row α) :
    (List.range tk.length).map (fun i =>
      lookupCell (evalItems db [[r]] [[r]] (mkSeedItems (tk.map (Expr.col 0 0)))) ("__mk" ++ toString i)) =
    tk.map r := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < tk.length := by simpa using hi2
    have hmk : ∀ (l : List Nat),
        (l.map fun j => "__mk" ++ toString j).Nodup → i ∈ l →
        (∀ j ∈ l, j < tk.length) →
        lookupCell (evalItems db [[r]] [[r]]
          (l.filterMap fun j => match (tk.map (Expr.col 0 0))[j]? with
            | some e => some (e, "__mk" ++ toString j) | none => none))
          ("__mk" ++ toString i) = r tk[i] := by
      intro l
      induction l with
      | nil => intro _ hm _; cases hm
      | cons x xs ih =>
        intro hnd' hm hlt
        rw [List.map_cons, List.nodup_cons] at hnd'
        have hxlt : x < tk.length := hlt x List.mem_cons_self
        have hget : (tk.map (Expr.col 0 0))[x]? = some (Expr.col 0 0 tk[x]) := by
          simp [List.getElem?_eq_getElem hxlt]
        simp only [List.filterMap_cons, hget, evalItems, lookupCell, List.find?_cons]
        cases hxeq : ("__mk" ++ toString x == "__mk" ++ toString i) with
        | true =>
          have heq : "__mk" ++ toString x = "__mk" ++ toString i := by simpa using hxeq
          rcases List.mem_cons.mp hm with rfl | hxs
          · simp [evalExpr, lookupCol]
          · exact absurd (List.mem_map.mpr ⟨i, hxs, heq.symm⟩) hnd'.1
        | false =>
          rcases List.mem_cons.mp hm with rfl | hxs
          · simp at hxeq
          · exact ih hnd'.2 hxs (fun j hj => hlt j (List.mem_cons_of_mem x hj))
    simpa [mkSeedItems] using hmk (List.range tk.length) hnd (List.mem_range.mpr hi)
      (fun j hj => List.mem_range.mp hj)

private theorem nodup_map_of_inj_on {β γ : Type} {f : β → γ} :
    ∀ {xs : List β}, xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj_on hnd.2
      (fun a ha b hb h => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) h)⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    have := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hfy
    exact hnd.1 (this ▸ hy)

/-- Evaluating a `SELECT DISTINCT (mkSeedItems tk) FROM tt WHERE cond` produces
`((db tt).filter cond).map (tk.map)` without duplicates. -/
private theorem seedKeys_eq_map (db : Tables α) (sd : Bool) (tt : String) (tk : List String)
    (cond : List Expr)
    (hUniq : ∀ r₁ ∈ db tt, ∀ r₂ ∈ db tt, tk.map r₁ = tk.map r₂ → r₁ = r₂)
    (hTgtNd : (db tt).Nodup)
    (hnd : ((List.range tk.length).map fun i => "__mk" ++ toString i).Nodup) :
    let seed : Select := .mk sd (mkSeedItems (tk.map (Expr.col 0 0))) [.item (.table tt)] cond none [] 0 none
    (evalSelect db [] seed).map (fun row =>
      (List.range tk.length).map fun i => lookupCell row ("__mk" ++ toString i)) =
    ((db tt).filter fun r => holdsAll db [[r]] cond).map (tk.map) := by
  intro seed
  have h1 : evalSelect db [] seed =
      (if sd then uniqueBy id else id) (((db tt).filter fun r => holdsAll db [[r]] cond).map fun r =>
        evalItems db [[r]] [[r]] (mkSeedItems (tk.map (Expr.col 0 0)))) := by
    cases sd <;> simp [seed, evalSelect, evalFroms, evalItem, orderRows_nil, window, List.map_map,
      List.filter_map, Function.comp_def]
  have hnodup_out : (((db tt).filter fun r => holdsAll db [[r]] cond).map fun r =>
      evalItems db [[r]] [[r]] (mkSeedItems (tk.map (Expr.col 0 0)))).Nodup := by
    apply nodup_map_of_inj_on (hTgtNd.filter _)
    intro r₁ h₁ r₂ h₂ heq
    have hk : tk.map r₁ = tk.map r₂ := by
      rw [← evalSeedRow_keys db tk hnd r₁, ← evalSeedRow_keys db tk hnd r₂, heq]
    exact hUniq r₁ (List.mem_filter.mp h₁).1 r₂ (List.mem_filter.mp h₂).1 hk
  have huniq_id : ∀ {γ : Type} [DecidableEq γ] (l : List γ), l.Nodup → uniqueBy id l = l := by
    intro γ _ l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      simp only [uniqueBy, id_eq, List.any_eq_true, beq_iff_eq]
      rw [if_neg (by intro ⟨y, hy, hxy⟩; have : y = x := of_decide_eq_true hxy; subst this; exact hl.1 hy), ih hl.2]
  have hdrop : (if sd then uniqueBy id else id) (((db tt).filter fun r => holdsAll db [[r]] cond).map fun r =>
      evalItems db [[r]] [[r]] (mkSeedItems (tk.map (Expr.col 0 0)))) =
      ((db tt).filter fun r => holdsAll db [[r]] cond).map fun r =>
        evalItems db [[r]] [[r]] (mkSeedItems (tk.map (Expr.col 0 0))) := by
    cases sd
    · rfl
    · exact huniq_id _ hnodup_out
  rw [h1, hdrop, List.map_map]
  apply List.map_congr_left
  intro r _
  exact evalSeedRow_keys db tk hnd r

/-- On `holdsAll db [[sr, fwdMrow]] filter = true`, `hasAllMagicJoinEqs tk filter = true`
forces `sk = tk.map sr`. -/
private theorem hasAllMagicJoinEqs_implies_eq (db : Tables α) (tk : List String)
    (hnd : ((List.range tk.length).map fun i => "__mk" ++ toString i).Nodup)
    (sr : Row α) (sk : List (Option α)) (hskLen : sk.length = tk.length)
    (r : Row α) (filter : List Expr)
    (heqs : hasAllMagicJoinEqs tk filter = true)
    (hhold : holdsAll db [[sr, mkMagicRow tk.length sk r]] filter = true) :
    sk = tk.map sr := by
  apply List.ext_getElem
  · simp [hskLen]
  · intro i hi1 hi2
    have hi : i < tk.length := by omega
    have hall := List.all_eq_true.mp heqs i (List.mem_range.mpr hi)
    obtain ⟨e, he_mem, he_eq⟩ := List.any_eq_true.mp hall
    have he_hold : isTrue (evalExpr db [[sr, mkMagicRow tk.length sk r]] [] e) = true := by
      have haux : ∀ fs, holdsAll db [[sr, mkMagicRow tk.length sk r]] fs = true →
          ∀ f ∈ fs, isTrue (evalExpr db [[sr, mkMagicRow tk.length sk r]] [] f) = true := by
        intro fs hf f hfm
        induction fs with
        | nil => cases hfm
        | cons x xs ih =>
          simp only [holdsAll, Bool.and_eq_true] at hf
          rcases List.mem_cons.mp hfm with rfl | hxs
          · exact hf.1
          · exact ih hf.2 hxs
      exact haux filter hhold e he_mem
    unfold isMagicJoinEqAt at he_eq
    have hget : tk[i]? = some tk[i] := List.getElem?_eq_getElem hi
    rw [hget] at he_eq
    dsimp only at he_eq
    have hmk : mkMagicRow tk.length sk r ("__mk" ++ toString i) = sk[i] := by
      rw [mkMagicRow_mk tk.length sk r hnd i hi, List.getElem?_eq_getElem hi1]; rfl
    cases e with
    | cmp op e1 e2 =>
      cases op <;> try (simp at he_eq)
      cases e1 <;> cases e2 <;> try (simp at he_eq)
      rename_i l1 p1 c1 l2 p2 c2
      cases l1 <;> cases l2 <;> try (simp at he_eq)
      cases p1 with
      | zero =>
        cases p2 with
        | zero => simp at he_eq
        | succ p2' =>
          cases p2' with
          | zero =>
            simp only [Bool.and_eq_true, beq_iff_eq] at he_eq
            obtain ⟨rfl, rfl⟩ := he_eq
            simp only [evalExpr, lookupCol, List.getElem?_cons_zero, List.getElem?_cons_succ, hmk] at he_hold
            obtain ⟨x, hx1, hx2⟩ := (isTrue_cmpCell_eq_iff (sr tk[i]) sk[i]).mp he_hold
            simp only [List.getElem_map, hx1, hx2]
          | succ _ => simp at he_eq
      | succ p1' =>
        cases p1' with
        | zero =>
          cases p2 with
          | zero =>
            simp only [Bool.and_eq_true, beq_iff_eq] at he_eq
            obtain ⟨rfl, rfl⟩ := he_eq
            simp only [evalExpr, lookupCol, List.getElem?_cons_zero, List.getElem?_cons_succ, hmk] at he_hold
            obtain ⟨x, hx1, hx2⟩ := (isTrue_cmpCell_eq_iff sk[i] (sr tk[i])).mp he_hold
            simp only [List.getElem_map, hx1, hx2]
          | succ _ => simp at he_eq
        | succ _ => simp at he_eq
    | _ => simp at he_eq

/-- `holdsAll` of `revMagicJoinConds tk` on `[sr, mkMagicRow tk.length b_key (rmTagTarget a_row), tr]`
holds iff `keyEq (tk.map sr) (tk.map a_row) = true ∧ keyEq (tk.map tr) b_key = true`. -/
private theorem holdsAll_revMagicJoinConds (db : Tables α) (tk : List String)
    (hnd : ((List.range tk.length).map fun i => "__mk" ++ toString i).Nodup)
    (sr tr a_row : Row α) (b_key : List (Option α)) (hbLen : b_key.length = tk.length) :
    holdsAll db [[sr, mkMagicRow tk.length b_key (rmTagTarget a_row), tr]] (revMagicJoinConds tk) =
      (keyEq (tk.map sr) (tk.map a_row) && keyEq (tk.map tr) b_key) := by
  unfold revMagicJoinConds
  rw [holdsAll_append]
  congr 1
  · have haux1 : ∀ ks : List String,
        holdsAll db [[sr, mkMagicRow tk.length b_key (rmTagTarget a_row), tr]]
          (ks.map fun k => Expr.cmp .eq (.col 0 0 k) (.col 0 1 ("t." ++ k))) =
        keyEq (ks.map sr) (ks.map a_row) := by
      intro ks
      induction ks with
      | nil => rfl
      | cons k ks ih =>
        simp only [List.map_cons, holdsAll, evalExpr, lookupCol, List.getElem?_cons_zero,
          List.getElem?_cons_succ, ih]
        rw [mkMagicRow_target _ _ _ ("t." ++ k) (by simp [stripTargetPrefix, String.data_append]),
          rmTagTarget_prefix]
        have hkc : keyEq (sr k :: ks.map sr) (a_row k :: ks.map a_row) =
            ((match (sr k, a_row k) with | (some a, some b) => decide (a = b) | _ => false) &&
             keyEq (ks.map sr) (ks.map a_row)) := by
          cases sr k <;> cases a_row k <;> simp [keyEq]
        rw [hkc]; congr 1
        apply Bool.eq_iff_iff.mpr
        rw [isTrue_cmpCell_eq_iff]
        cases sr k with
        | none => cases a_row k <;> simp
        | some a =>
          cases a_row k with
          | none => simp
          | some b =>
            simp only [Option.some.injEq, decide_eq_true_eq]
            exact ⟨fun ⟨x, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨b, h, rfl⟩⟩
    exact haux1 tk
  · have haux : ∀ (l : List Nat), (∀ i ∈ l, i < tk.length) →
        holdsAll db [[sr, mkMagicRow tk.length b_key (rmTagTarget a_row), tr]]
          (l.filterMap fun i => match tk[i]? with
            | some k => some (Expr.cmp .eq (.col 0 2 k) (.col 0 1 ("__mk" ++ toString i)))
            | none => none) =
        l.all fun i => match (tk[i]?.bind (fun k => tr k), b_key[i]?.join) with
          | (some a, some b) => decide (a = b) | _ => false := by
      intro l hl
      induction l with
      | nil => rfl
      | cons i is ih =>
        have hi : i < tk.length := hl i List.mem_cons_self
        have hget : tk[i]? = some tk[i] := List.getElem?_eq_getElem hi
        simp only [List.filterMap_cons, hget, holdsAll, List.all_cons, evalExpr, lookupCol,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some_bind,
          mkMagicRow_mk tk.length b_key (rmTagTarget a_row) hnd i hi,
          ih (fun j hj => hl j (List.mem_cons_of_mem i hj))]
        congr 1
        apply Bool.eq_iff_iff.mpr
        rw [isTrue_cmpCell_eq_iff]
        cases tr tk[i] with
        | none => cases b_key[i]?.join <;> simp
        | some a =>
          cases b_key[i]?.join with
          | none => simp
          | some b =>
            simp only [Option.some.injEq, decide_eq_true_eq]
            exact ⟨fun ⟨x, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨b, h, rfl⟩⟩
    rw [haux (List.range tk.length) (fun i hi => List.mem_range.mp hi)]
    have hkeq_range : keyEq (tk.map tr) b_key =
        (List.range tk.length).all fun i =>
          match (tk[i]?.bind (fun k => tr k), b_key[i]?.join) with
          | (some a, some b) => decide (a = b) | _ => false := by
      simp only [keyEq, List.length_map, hbLen, beq_self_eq_true, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor
      · intro hall i hi
        have hilt : i < tk.length := List.mem_range.mp hi
        have hmem : (tr tk[i], b_key[i]) ∈ (tk.map tr).zip b_key := by
          have hltz : i < ((tk.map tr).zip b_key).length := by simp [hbLen, hilt]
          have hgetz : ((tk.map tr).zip b_key)[i]'hltz = (tr tk[i], b_key[i]) := by
            simp [List.getElem_zip]
          rw [← hgetz]
          exact List.getElem_mem hltz
        have := hall _ hmem
        simpa [List.getElem?_eq_getElem hilt, List.getElem?_eq_getElem (by omega : i < b_key.length)] using this
      · intro hall p hp
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hp
        have hilt : i < tk.length := by simp [hbLen] at hi; exact hi
        have hp_eq : p = (tr tk[i], b_key[i]) := by
          rw [← heq]; simp [List.getElem_zip]
        subst hp_eq
        have := hall i (List.mem_range.mpr hilt)
        simpa [List.getElem?_eq_getElem hilt, List.getElem?_eq_getElem (by omega : i < b_key.length)] using this
    exact hkeq_range.symm

/-- If `holdsAll db [[sr, fwdMrow]] filter = true`, then `holdsAll db [[tr]] (extractTargetSeedFilters filter) = true`. -/
private theorem holdsAll_extractTargetSeedFilters (db : Tables α)
    (sr fwdMrow tr : Row α)
    (htgt : ∀ c rest, stripTargetPrefix c = some rest → fwdMrow c = tr rest) :
    ∀ filter : List Expr,
      holdsAll db [[sr, fwdMrow]] filter = true →
      holdsAll db [[tr]] (extractTargetSeedFilters filter) = true
  | [], _ => rfl
  | e :: es, hf => by
    simp only [holdsAll, Bool.and_eq_true] at hf
    change holdsAll db [[tr]] (List.filterMap (fun e =>
      if seedFilterSafe e && Expr.allCols none (fun l p c => l == 0 && p == 1 && isTargetCol c) 1 e then
        some (Expr.mapCols none remapTargetToSeed 1 e)
      else none) (e :: es)) = true
    rw [List.filterMap_cons]
    by_cases hcond : (seedFilterSafe e && Expr.allCols none (fun l p c => l == 0 && p == 1 && isTargetCol c) 1 e) = true
    · rw [if_pos hcond]
      simp only [Bool.and_eq_true] at hcond
      have hrel : TargetToSeedRel 1 [[sr, fwdMrow]] [[tr]] :=
        ⟨rfl, Nat.zero_lt_one, fun l hl => by
          cases l with | zero => exact absurd rfl hl | succ _ => rfl,
         fun lv₁ lv₂ h1 h2 => by
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; subst h2; exact ⟨sr, fwdMrow, tr, rfl, rfl, htgt⟩⟩
      have hev := evalExpr_mapCols (targetToSeed_spec db) hrel .nil e hcond.2
      simp only [holdsAll, Bool.and_eq_true]
      exact ⟨by rw [hev]; exact hf.1,
        by simpa [extractTargetSeedFilters] using holdsAll_extractTargetSeedFilters db sr fwdMrow tr htgt es hf.2⟩
    · rw [if_neg hcond]
      simpa [extractTargetSeedFilters] using holdsAll_extractTargetSeedFilters db sr fwdMrow tr htgt es hf.2

set_option maxHeartbeats 600000 in
/-- **`reverseMagicSelect_preRows`**: flipping an unselective forward `magicRecTrail`
into a target-seeded reverse `magicRecTrail` preserves `preRows` up to `List.Perm`
and leaves `finishRows` unchanged on every `ValidDb m db` + `RefIntegrity m db`. -/
theorem reverseMagicSelect_preRows {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) (q : Select) :
    (preRows db [] (reverseMagicSelect m q)).Perm (preRows db [] q) ∧
      ∀ rows : List (OutRow α), finishRows (reverseMagicSelect m q) rows = finishRows q rows := by
  unfold reverseMagicSelect
  split
  · rename_i d items st seed et near far eid tt tk tc filter ord off lim
    dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hst_eq, htkNe⟩, _⟩, hSelfLoop⟩, hSeedUnfilt⟩, hJoinEqs⟩, hndMk⟩, hItems⟩, hFilter⟩ := hcond
      subst st
      refine ⟨?_, fun _ => rfl⟩
      obtain ⟨hTgtNd, hEdgeNd, hNonNull, hUniq, hUniqFar, hUniqNear⟩ := selfLoopEdge_props hv href hSelfLoop
      -- Extract `seed` structure from `isUnfilteredNodeSeed`
      unfold isUnfilteredNodeSeed at hSeedUnfilt
      cases hseed_eq : seed with
      | unionAll _ _ _ => rw [hseed_eq] at hSeedUnfilt; cases hSeedUnfilt
      | mk sd sitems sfroms sfilt sgrp sord soff slim =>
        rw [hseed_eq] at hSeedUnfilt
        cases sfroms with
        | nil => cases hSeedUnfilt
        | cons sf1 srest =>
          cases srest with
          | cons _ _ => simp at hSeedUnfilt
          | nil =>
            cases sf1 with
            | leftJoin _ _ => cases hSeedUnfilt
            | item sit =>
              cases sit with
              | table st' =>
                cases sgrp with
                | some _ => cases hSeedUnfilt
                | none =>
                  cases sord with
                  | cons _ _ => cases hSeedUnfilt
                  | nil =>
                    cases soff with
                    | succ _ => cases hSeedUnfilt
                    | zero =>
                      cases slim with
                      | some _ => cases hSeedUnfilt
                      | none =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hSeedUnfilt
                        obtain ⟨⟨hst'_eq, hsitems⟩, hsfilt⟩ := hSeedUnfilt
                        subst st'
                        have hsitems_eq : sitems = mkSeedItems (tk.map (Expr.col 0 0)) :=
                          isSeedItemList_eq hsitems
                        subst hsitems_eq
                        -- Every `r ∈ db tt` satisfies `sfilt` (all `IS NOT NULL` on PKs)
                        have hsfilt_ok : ∀ r ∈ db tt, holdsAll db [[r]] sfilt = true := by
                          intro r hr
                          have haux : ∀ fs, fs.all (isKeyIsNotNull tk) = true →
                              holdsAll db [[r]] fs = true := by
                            intro fs hfs
                            induction fs with
                            | nil => rfl
                            | cons f rest ih =>
                              simp only [List.all_cons, Bool.and_eq_true] at hfs
                              have hf1 := hfs.1
                              cases f with
                              | isNotNull e =>
                                cases e with
                                | col l p k =>
                                  cases l <;> cases p <;> try cases hf1
                                  obtain ⟨k', hk', hkeq⟩ := List.any_eq_true.mp hf1
                                  simp only [beq_iff_eq] at hkeq; subst hkeq
                                  simp only [holdsAll, evalExpr, lookupCol, List.getElem?_cons_zero,
                                    isTrue, truthOf, Option.some_bind, Scalar.truth_ofBool,
                                    hNonNull r hr k' hk', beq_self_eq_true, Bool.true_and]
                                  exact ih hfs.2
                                | _ => cases hf1
                              | _ => cases hf1
                          exact haux sfilt hsfilt
                        -- Non-null & non-empty key check for any `r ∈ db tt`
                        have hkey_ok : ∀ r ∈ db tt, (!((tk.map r).any Option.isNone || (tk.map r).isEmpty)) = true := by
                          intro r hr
                          have hne : (tk.map r).isEmpty = false := by
                            cases htk : tk with
                            | nil => simp [htk] at htkNe
                            | cons _ _ => rfl
                          have hnn : (tk.map r).any Option.isNone = false := by
                            apply Bool.eq_false_iff.mpr; intro hany
                            obtain ⟨v, hv_mem, hv_none⟩ := List.any_eq_true.mp hany
                            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv_mem
                            have := hNonNull r hr k hk
                            cases hrk : r k with
                            | none => rw [hrk] at this; simp at this
                            | some _ => rw [hrk] at hv_none; simp at hv_none
                          simp only [hne, hnn, Bool.or_self, Bool.not_false]
                        -- Key equality of `db tt` rows
                        have hkeyEq_iff_eq : ∀ r₁ ∈ db tt, ∀ r₂ ∈ db tt,
                            keyEq (tk.map r₁) (tk.map r₂) = true ↔ r₁ = r₂ := by
                          intro r₁ h₁ r₂ h₂
                          rw [keyEq_eq_iff]
                          constructor
                          · intro ⟨heq, _⟩; exact hUniq r₁ h₁ r₂ h₂ heq
                          · rintro rfl
                            refine ⟨rfl, fun v hv_mem => ?_⟩
                            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv_mem
                            exact hNonNull r₁ h₁ k hk
                        -- Forward & reverse seed key lists
                        have hfwd_seed : (evalSelect db [] (.mk sd (mkSeedItems (tk.map (Expr.col 0 0)))
                            [.item (.table tt)] sfilt none [] 0 none)).map (fun row =>
                              (List.range tk.length).map fun i => lookupCell row ("__mk" ++ toString i)) =
                            (db tt).map (tk.map) := by
                          rw [seedKeys_eq_map db sd tt tk sfilt hUniq hTgtNd hndMk]
                          rw [List.filter_eq_self.mpr hsfilt_ok]
                        let tgtFilters := extractTargetSeedFilters filter
                        let revCond := tgtFilters ++ tk.map fun k => Expr.isNotNull (.col 0 0 k)
                        have hrev_seed : (evalSelect db [] (.mk true (mkSeedItems (tk.map (Expr.col 0 0)))
                            [.item (.table tt)] revCond none [] 0 none)).map (fun row =>
                              (List.range tk.length).map fun i => lookupCell row ("__mk" ++ toString i)) =
                            ((db tt).filter fun r => holdsAll db [[r]] tgtFilters).map (tk.map) := by
                          rw [seedKeys_eq_map db true tt tk revCond hUniq hTgtNd hndMk]
                          congr 1; apply List.filter_congr; intro r hr
                          simp only [revCond, holdsAll_append]
                          have hnn : holdsAll db [[r]] (tk.map fun k => Expr.isNotNull (.col 0 0 k)) = true := by
                            have haux : ∀ ks : List String, (∀ k ∈ ks, (r k).isSome) →
                                holdsAll db [[r]] (ks.map fun k => Expr.isNotNull (.col 0 0 k)) = true := by
                              intro ks hks
                              induction ks with
                              | nil => rfl
                              | cons k ks ih =>
                                simp only [List.map_cons, holdsAll, evalExpr, lookupCol,
                                  List.getElem?_cons_zero, isTrue_ofBool,
                                  hks k List.mem_cons_self, Bool.true_and]
                                exact ih (fun k' hk' => hks k' (List.mem_cons_of_mem k hk'))
                            exact haux tk (hNonNull r hr)
                          simp [hnn]
                        -- Prove `out_rev.Perm out_fwd` by `List.perm_iff_count`!
                        let f := remapForwardToReverse tk
                        let items' := itemsMapCols none f 1 items
                        let filter' := revMagicJoinConds tk ++ exprsMapCols none f 1 filter
                        let revSeed : Select := .mk true (mkSeedItems (tk.map (Expr.col 0 0)))
                          [.item (.table tt)] revCond none [] 0 none
                        let revTrail : Item := .magicRecTrail revSeed et far near eid tt tk tk 1 []
                        let fwdTrail : Item := .magicRecTrail
                          (.mk sd (mkSeedItems (tk.map (Expr.col 0 0))) [.item (.table tt)] sfilt none [] 0 none)
                          et near far eid tt tk tc 1 []
                        let out₁ := ((evalFroms db [] [.item (.table tt), .item fwdTrail] [[]]).filter
                          fun lv => holdsAll db [lv] filter).map fun lv => evalItems db [lv] [lv] items
                        let out₂ := ((evalFroms db [] [.item (.table tt), .item revTrail, .item (.table tt)] [[]]).filter
                          fun lv => holdsAll db [lv] filter').map fun lv => evalItems db [lv] [lv] items'
                        have hperm_out : out₂.Perm out₁ := by
                          rw [List.perm_iff_count]
                          intro out
                          -- Express both counts as `Option (OutRow α)` count of `some out` over `evalFroms`
                          have hcount_filt : ∀ (lvs : List (Level α)) (flt : List Expr) (its : List (Expr × String)),
                              ((lvs.filter fun lv => holdsAll db [lv] flt).map fun lv => evalItems db [lv] [lv] its).count out =
                              (lvs.map fun lv => if holdsAll db [lv] flt then some (evalItems db [lv] [lv] its) else none).count (some out) := by
                            intro lvs flt its
                            induction lvs with
                            | nil => rfl
                            | cons lv rest ih =>
                              simp only [List.filter_cons, List.map_cons]
                              cases holdsAll db [lv] flt
                              · simp [ih]
                              · simp only [↓reduceIte, List.map_cons, List.count_cons, beq_iff_eq, Option.some.injEq, ih]
                          -- Canonical canonical-row predicate & output for `(sr, tr)`
                          let canRow (sr tr : Row α) : Row α := mkMagicRow tk.length (tk.map sr) (rmTagTarget tr)
                          let cell (sr tr : Row α) : Option (OutRow α) :=
                            if holdsAll db [[sr, canRow sr tr]] filter then
                              some (evalItems db [[sr, canRow sr tr]] [[sr, canRow sr tr]] items)
                            else none
                          -- Agreement of `FwdToRevRel` on `[sr, canRow sr tr]` vs `[sr, revMrow, tr]`
                          have hrel_sr_tr : ∀ (sr tr : Row α) (revMrow : Row α),
                              FwdToRevRel tk 1 [[sr, canRow sr tr]] [[sr, revMrow, tr]] := by
                            intro sr tr revMrow
                            refine ⟨rfl, Nat.zero_lt_one, fun l hl => by
                              cases l with | zero => exact absurd rfl hl | succ _ => rfl,
                             fun lv₁ lv₂ h1 h2 => by
                              simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
                              subst h1; subst h2
                              refine ⟨sr, canRow sr tr, revMrow, tr, rfl, rfl, fun i hi => ?_, fun c rest hstrip => ?_⟩
                              · simp only [canRow]
                                rw [mkMagicRow_mk tk.length (tk.map sr) (rmTagTarget tr) hndMk i hi,
                                  List.getElem?_map, List.getElem?_eq_getElem hi]
                                rfl
                              · simp only [canRow]
                                rw [mkMagicRow_target tk.length (tk.map sr) (rmTagTarget tr) c (by simp [hstrip])]
                                exact rmTagTarget_strip hstrip⟩
                          -- Compute `out₁.count out`
                          have hout1 : out₁.count out =
                              ((db tt).map fun sr =>
                                ((db tt).map fun tr =>
                                  if cell sr tr = some out then totalTrailCount (db et) near far eid (tk.map sr) (tk.map tr) else 0).sum).sum := by
                            dsimp only [out₁, fwdTrail]
                            rw [hcount_filt]
                            simp only [evalFroms, evalItem, evalKeyFilters, evalRecTrailKeyFiltered,
                              List.isEmpty_nil, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
                              List.append_nil, List.nil_append, List.map_flatMap, List.map_map,
                              List.flatMap_map, List.flatMap_assoc]
                            rw [count_flatMap]
                            congr 1; apply List.map_congr_left; intro sr hsr
                            have hfm_seed : ∀ (g : List (Option α) → List (Option (OutRow α))),
                                (evalSelect db [] (.mk sd (mkSeedItems (tk.map (Expr.col 0 0)))
                                  [.item (.table tt)] sfilt none [] 0 none)).flatMap
                                  (fun row => g ((List.range tk.length).map fun i => lookupCell row ("__mk" ++ toString i))) =
                                (db tt).flatMap fun sr' => g (tk.map sr') := by
                              intro g
                              rw [← List.flatMap_map, hfwd_seed, List.flatMap_map]
                            change List.count (some out) ((evalSelect db [] (.mk sd (mkSeedItems (tk.map (Expr.col 0 0)))
                              [.item (.table tt)] sfilt none [] 0 none)).flatMap fun row =>
                              let sk := (List.range tk.length).map fun i => lookupCell row ("__mk" ++ toString i)
                              (evalRecTrail (db et) (db tt) near far eid tk 1 sk [] []).map fun r =>
                                let mrow := mkMagicRow tk.length sk r
                                if holdsAll db [[sr, mrow]] filter then
                                  some (evalItems db [[sr, mrow]] [[sr, mrow]] items)
                                else none) = _
                            rw [hfm_seed (fun sk =>
                              (evalRecTrail (db et) (db tt) near far eid tk 1 sk [] []).map fun r =>
                                let mrow := mkMagicRow tk.length sk r
                                if holdsAll db [[sr, mrow]] filter then
                                  some (evalItems db [[sr, mrow]] [[sr, mrow]] items)
                                else none)]
                            rw [count_flatMap]
                            -- Sum over `sr' ∈ db tt` collapses to `sr' = sr` via `hasAllMagicJoinEqs_implies_eq`!
                            have hinner : ∀ sr' ∈ db tt,
                                ((evalRecTrail (db et) (db tt) near far eid tk 1 (tk.map sr') [] []).map fun r =>
                                  let mrow := mkMagicRow tk.length (tk.map sr') r
                                  if holdsAll db [[sr, mrow]] filter then
                                    some (evalItems db [[sr, mrow]] [[sr, mrow]] items)
                                  else none).count (some out) =
                                if keyEq (tk.map sr') (tk.map sr) = true then
                                  ((db tt).map fun tr =>
                                    if cell sr tr = some out then totalTrailCount (db et) near far eid (tk.map sr) (tk.map tr) else 0).sum
                                else 0 := by
                              intro sr' hsr'
                              by_cases heq : sr' = sr
                              · subst heq
                                rw [if_pos ((hkeyEq_iff_eq sr' hsr' sr' hsr').mpr rfl)]
                                exact count_map_evalRecTrail (db et) (db tt) near far eid tk hTgtNd hUniqFar
                                  (tk.map sr') (hkey_ok sr' hsr') _ (some out)
                              · rw [if_neg (fun hk => heq ((hkeyEq_iff_eq sr' hsr' sr hsr).mp hk))]
                                rw [List.count_eq_zero]
                                intro hmem
                                obtain ⟨r, _, hval⟩ := List.mem_map.mp hmem
                                dsimp only at hval
                                split at hval
                                · rename_i hhold
                                  have hsk := hasAllMagicJoinEqs_implies_eq db tk hndMk sr (tk.map sr')
                                    (by simp) r filter hJoinEqs hhold
                                  exact heq (hUniq sr' hsr' sr hsr hsk)
                                · cases hval
                            have hcongr := List.map_congr_left hinner
                            rw [hcongr]
                            exact sum_map_ite_unique (db tt) hTgtNd (fun x => keyEq (tk.map x) (tk.map sr) = true) _ sr hsr
                              (fun x hx => hkeyEq_iff_eq x hx sr hsr)
                          -- Compute `out₂.count out`
                          have hout2 : out₂.count out =
                              ((db tt).map fun sr =>
                                ((db tt).map fun tr =>
                                  if cell sr tr = some out then totalTrailCount (db et) far near eid (tk.map tr) (tk.map sr) else 0).sum).sum := by
                            dsimp only [out₂, revTrail, revSeed]
                            rw [hcount_filt]
                            simp only [evalFroms, evalItem, evalKeyFilters, evalRecTrailKeyFiltered,
                              List.isEmpty_nil, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
                              List.append_nil, List.nil_append, List.map_flatMap, List.map_map,
                              List.flatMap_map, List.flatMap_assoc]
                            rw [count_flatMap]
                            congr 1; apply List.map_congr_left; intro sr hsr
                            have hfm_seed : ∀ (g : List (Option α) → List (Option (OutRow α))),
                                (evalSelect db [] (.mk true (mkSeedItems (tk.map (Expr.col 0 0)))
                                  [.item (.table tt)] revCond none [] 0 none)).flatMap
                                  (fun row => g ((List.range tk.length).map fun i => lookupCell row ("__mk" ++ toString i))) =
                                ((db tt).filter fun r => holdsAll db [[r]] tgtFilters).flatMap fun tr' => g (tk.map tr') := by
                              intro g
                              rw [← List.flatMap_map, hrev_seed, List.flatMap_map]
                            change List.count (some out) ((evalSelect db [] (.mk true (mkSeedItems (tk.map (Expr.col 0 0)))
                              [.item (.table tt)] revCond none [] 0 none)).flatMap fun row =>
                              let sk := (List.range tk.length).map fun i => lookupCell row ("__mk" ++ toString i)
                              (evalRecTrail (db et) (db tt) far near eid tk 1 sk [] []).flatMap fun a_row =>
                                (db tt).map fun tr =>
                                  let revMrow := mkMagicRow tk.length sk a_row
                                  if holdsAll db [[sr, revMrow, tr]] filter' then
                                    some (evalItems db [[sr, revMrow, tr]] [[sr, revMrow, tr]] items')
                                  else none) = _
                            rw [hfm_seed (fun sk =>
                              (evalRecTrail (db et) (db tt) far near eid tk 1 sk [] []).flatMap fun a_row =>
                                (db tt).map fun tr =>
                                  let revMrow := mkMagicRow tk.length sk a_row
                                  if holdsAll db [[sr, revMrow, tr]] filter' then
                                    some (evalItems db [[sr, revMrow, tr]] [[sr, revMrow, tr]] items')
                                  else none)]
                            rw [count_flatMap]
                            -- For each `tr' ∈ (db tt).filter tgtFilters`:
                            have hmid : ∀ tr' ∈ (db tt).filter (fun r => holdsAll db [[r]] tgtFilters),
                                ((evalRecTrail (db et) (db tt) far near eid tk 1 (tk.map tr') [] []).flatMap fun a_row =>
                                  (db tt).map fun tr =>
                                    let revMrow := mkMagicRow tk.length (tk.map tr') a_row
                                    if holdsAll db [[sr, revMrow, tr]] filter' then
                                      some (evalItems db [[sr, revMrow, tr]] [[sr, revMrow, tr]] items')
                                    else none).count (some out) =
                                if cell sr tr' = some out then
                                  totalTrailCount (db et) far near eid (tk.map tr') (tk.map sr)
                                else 0 := by
                              intro tr' htr'_f
                              have htr' : tr' ∈ db tt := (List.mem_filter.mp htr'_f).1
                              rw [count_flatMap]
                              -- For each `a_row` (which will be `rmTagTarget a` inside `count_map_evalRecTrail`),
                              -- inner sum over `tr ∈ db tt` collapses to `tr = tr'` and `a = sr`!
                              have hmap_eq : ∀ (rows : List (Row α)) (a_row : Row α),
                                  (rows.map fun tr =>
                                    let revMrow := mkMagicRow tk.length (tk.map tr') a_row
                                    if holdsAll db [[sr, revMrow, tr]] filter' then
                                      some (evalItems db [[sr, revMrow, tr]] [[sr, revMrow, tr]] items')
                                    else none).count (some out) =
                                  ((rows.map fun tr =>
                                    if (let revMrow := mkMagicRow tk.length (tk.map tr') a_row
                                        holdsAll db [[sr, revMrow, tr]] filter' &&
                                        decide (evalItems db [[sr, revMrow, tr]] [[sr, revMrow, tr]] items' = out))
                                    then 1 else 0).sum) := by
                                intro rows a_row
                                induction rows with
                                | nil => rfl
                                | cons tr rest ih =>
                                  simp only [List.map_cons, List.count_cons, List.sum_cons, ih]
                                  by_cases hh : holdsAll db [[sr, mkMagicRow tk.length (tk.map tr') a_row, tr]] filter' = true <;>
                                    by_cases he : evalItems db [[sr, mkMagicRow tk.length (tk.map tr') a_row, tr]]
                                      [[sr, mkMagicRow tk.length (tk.map tr') a_row, tr]] items' = out <;>
                                    simp [hh, he, Nat.add_comm]
                              -- Even cleaner: pull `count_map_evalRecTrail` over a `Nat`? Or use `Bool`!
                              -- For fixed `sr, tr'`, `a_row = rmTagTarget a` matches `sr` iff `a = sr`!
                              have hstep_tr :
                                  ((evalRecTrail (db et) (db tt) far near eid tk 1 (tk.map tr') [] []).map fun a_row =>
                                    ((db tt).map fun tr =>
                                      let revMrow := mkMagicRow tk.length (tk.map tr') a_row
                                      if holdsAll db [[sr, revMrow, tr]] filter' then
                                        some (evalItems db [[sr, revMrow, tr]] [[sr, revMrow, tr]] items')
                                      else none).count (some out)).sum =
                                  ((evalRecTrail (db et) (db tt) far near eid tk 1 (tk.map tr') [] []).map fun a_row =>
                                    if (let revMrow := mkMagicRow tk.length (tk.map tr') a_row
                                        holdsAll db [[sr, revMrow, tr']] filter' &&
                                        decide (evalItems db [[sr, revMrow, tr']] [[sr, revMrow, tr']] items' = out))
                                    then (some out) else none).count (some out) := by
                                -- First show for every `a_row` in `evalRecTrail`, `tr ≠ tr'` contributes 0!
                                have htr_collapse : ∀ a_row ∈ evalRecTrail (db et) (db tt) far near eid tk 1 (tk.map tr') [] [],
                                    ((db tt).map fun tr =>
                                      let revMrow := mkMagicRow tk.length (tk.map tr') a_row
                                      if holdsAll db [[sr, revMrow, tr]] filter' then
                                        some (evalItems db [[sr, revMrow, tr]] [[sr, revMrow, tr]] items')
                                      else none).count (some out) =
                                    if (let revMrow := mkMagicRow tk.length (tk.map tr') a_row
                                        holdsAll db [[sr, revMrow, tr']] filter' &&
                                        decide (evalItems db [[sr, revMrow, tr']] [[sr, revMrow, tr']] items' = out))
                                    then 1 else 0 := by
                                  intro a_row ha_mem
                                  -- `a_row = rmTagTarget a` for some `a ∈ db tt`
                                  have ha_tag : ∃ a ∈ db tt, a_row = rmTagTarget a := by
                                    unfold evalRecTrail at ha_mem
                                    split at ha_mem
                                    · cases ha_mem
                                    · simp only [List.mem_flatMap, List.mem_range'_1] at ha_mem
                                      obtain ⟨k, hk, hrk⟩ := ha_mem
                                      cases k with
                                      | zero => omega
                                      | succ k' =>
                                        have hrec : ∀ (n : Nat) (cur : List (Option α)) (u : List (List (Option α))) (r : Row α),
                                            r ∈ recTrailStep (db et) (db tt) far near eid tk n cur u →
                                            ∃ a ∈ db tt, r = rmTagTarget a := by
                                          intro n; induction n with
                                          | zero => intro _ _ _ h; cases h
                                          | succ n' ihn =>
                                            cases n' with
                                            | zero =>
                                              intro cur u r hr
                                              simp only [recTrailStep, List.mem_flatMap] at hr
                                              obtain ⟨er, _, hr⟩ := hr
                                              split at hr
                                              · simp only [List.mem_map, List.mem_filter] at hr
                                                obtain ⟨a, ⟨ha, _⟩, rfl⟩ := hr; exact ⟨a, ha, rfl⟩
                                              · cases hr
                                            | succ n'' =>
                                              intro cur u r hr
                                              simp only [recTrailStep, List.mem_flatMap] at hr
                                              obtain ⟨er, _, hr⟩ := hr
                                              split at hr
                                              · simp only [List.mem_flatMap, List.mem_filter] at hr
                                                obtain ⟨a, _, hr'⟩ := hr; exact ihn _ _ r hr'
                                              · cases hr
                                        exact hrec (k' + 1) _ _ a_row hrk
                                  obtain ⟨a, ha, rfl⟩ := ha_tag
                                  rw [hmap_eq (db tt)]
                                  have htr_only : ∀ tr ∈ db tt,
                                      (if (let revMrow := mkMagicRow tk.length (tk.map tr') (rmTagTarget a)
                                           holdsAll db [[sr, revMrow, tr]] filter' &&
                                           decide (evalItems db [[sr, revMrow, tr]] [[sr, revMrow, tr]] items' = out))
                                       then 1 else 0) =
                                      if keyEq (tk.map tr) (tk.map tr') = true then
                                        (if (let revMrow := mkMagicRow tk.length (tk.map tr') (rmTagTarget a)
                                             holdsAll db [[sr, revMrow, tr]] filter' &&
                                             decide (evalItems db [[sr, revMrow, tr]] [[sr, revMrow, tr]] items' = out))
                                         then 1 else 0)
                                      else 0 := by
                                    intro tr htr
                                    by_cases hteq : tr = tr'
                                    · subst hteq
                                      rw [if_pos ((hkeyEq_iff_eq tr htr tr htr).mpr rfl)]
                                    · rw [if_neg (fun hk => hteq ((hkeyEq_iff_eq tr htr tr' htr').mp hk))]
                                      have hf' : holdsAll db [[sr, mkMagicRow tk.length (tk.map tr') (rmTagTarget a), tr]] filter' = false := by
                                        simp only [filter', holdsAll_append,
                                          holdsAll_revMagicJoinConds db tk hndMk sr tr a (tk.map tr') (by simp)]
                                        have hne : keyEq (tk.map tr) (tk.map tr') = false := by
                                          apply Bool.eq_false_iff.mpr; intro hkeq
                                          exact hteq ((hkeyEq_iff_eq tr htr tr' htr').mp hkeq)
                                        simp [hne]
                                      simp [hf']
                                  rw [List.map_congr_left htr_only]
                                  exact sum_map_ite_unique (db tt) hTgtNd (fun x => keyEq (tk.map x) (tk.map tr') = true) _ tr' htr'
                                    (fun x hx => hkeyEq_iff_eq x hx tr' htr')
                                rw [List.map_congr_left htr_collapse]
                                clear htr_collapse hmap_eq
                                generalize evalRecTrail (db et) (db tt) far near eid tk 1 (tk.map tr') [] [] = rows
                                induction rows with
                                | nil => rfl
                                | cons r rs ih =>
                                  simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
                                  cases (holdsAll db [[sr, mkMagicRow tk.length (tk.map tr') r, tr']] filter' &&
                                      decide (evalItems db [[sr, mkMagicRow tk.length (tk.map tr') r, tr']]
                                        [[sr, mkMagicRow tk.length (tk.map tr') r, tr']] items' = out)) <;>
                                    simp [Nat.add_comm]
                              rw [hstep_tr]
                              rw [count_map_evalRecTrail (db et) (db tt) far near eid tk hTgtNd hUniqNear
                                (tk.map tr') (hkey_ok tr' htr') _ (some out)]
                              -- Sum over `a ∈ db tt` collapses to `a = sr`!
                              have ha_only : ∀ a ∈ db tt,
                                  (if (if (let revMrow := mkMagicRow tk.length (tk.map tr') (rmTagTarget a)
                                           holdsAll db [[sr, revMrow, tr']] filter' &&
                                           decide (evalItems db [[sr, revMrow, tr']] [[sr, revMrow, tr']] items' = out))
                                       then some out else none) = some out
                                   then totalTrailCount (db et) far near eid (tk.map tr') (tk.map a) else 0) =
                                  if keyEq (tk.map a) (tk.map sr) = true then
                                    (if cell sr tr' = some out then totalTrailCount (db et) far near eid (tk.map tr') (tk.map sr) else 0)
                                  else 0 := by
                                intro a ha
                                let revMrow := mkMagicRow tk.length (tk.map tr') (rmTagTarget a)
                                have hflt_eq : holdsAll db [[sr, revMrow, tr']] (exprsMapCols none f 1 filter) =
                                    holdsAll db [[sr, canRow sr tr']] filter := by
                                  rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
                                  rw [evalValues_mapCols (fwdToRev_spec db tk) (hrel_sr_tr sr tr' revMrow) .nil filter hFilter]
                                have hits_eq : evalItems db [[sr, revMrow, tr']] [[sr, revMrow, tr']] items' =
                                    evalItems db [[sr, canRow sr tr']] [[sr, canRow sr tr']] items :=
                                  evalItems_mapCols (fwdToRev_spec db tk) (hrel_sr_tr sr tr' revMrow)
                                    (Forall2.cons (hrel_sr_tr sr tr' revMrow) .nil) items hItems
                                have hjoin : holdsAll db [[sr, revMrow, tr']] (revMagicJoinConds tk) =
                                    keyEq (tk.map sr) (tk.map a) := by
                                  rw [holdsAll_revMagicJoinConds db tk hndMk sr tr' a (tk.map tr') (by simp),
                                    (hkeyEq_iff_eq tr' htr' tr' htr').mpr rfl, Bool.and_true]
                                dsimp only [revMrow] at hflt_eq hits_eq hjoin
                                by_cases haeq : a = sr
                                · subst haeq
                                  rw [if_pos ((hkeyEq_iff_eq a ha a ha).mpr rfl)]
                                  have hkeq_self : keyEq (tk.map a) (tk.map a) = true := (hkeyEq_iff_eq a ha a ha).mpr rfl
                                  simp only [filter', holdsAll_append, hjoin, hkeq_self, Bool.true_and,
                                    hflt_eq, hits_eq, cell]
                                  by_cases hh : holdsAll db [[a, canRow a tr']] filter = true <;>
                                    by_cases ho : evalItems db [[a, canRow a tr']] [[a, canRow a tr']] items = out <;>
                                    simp [hh, ho]
                                · rw [if_neg (fun hk => haeq ((hkeyEq_iff_eq a ha sr hsr).mp hk))]
                                  have hkeq_f : keyEq (tk.map sr) (tk.map a) = false := by
                                    apply Bool.eq_false_iff.mpr; intro hkeq
                                    exact haeq ((hkeyEq_iff_eq sr hsr a ha).mp hkeq).symm
                                  simp [filter', holdsAll_append, hjoin, hkeq_f]
                              rw [List.map_congr_left ha_only]
                              exact sum_map_ite_unique (db tt) hTgtNd (fun x => keyEq (tk.map x) (tk.map sr) = true) _ sr hsr
                                (fun x hx => hkeyEq_iff_eq x hx sr hsr)
                            rw [List.map_congr_left hmid]
                            -- Extend sum from `(db tt).filter tgtFilters` to all `db tt`!
                            -- Because whenever `cell sr tr = some out`, `holdsAll db [[sr, canRow sr tr]] filter = true`,
                            -- which implies `holdsAll db [[tr]] tgtFilters = true`!
                            have hextend : ∀ (xs : List (Row α)) (P : Row α → Bool) (g : Row α → Nat),
                                (∀ x ∈ xs, g x ≠ 0 → P x = true) →
                                ((xs.filter P).map g).sum = (xs.map g).sum := by
                              intro xs P g hg
                              induction xs with
                              | nil => rfl
                              | cons x xs ih =>
                                simp only [List.filter_cons, List.map_cons, List.sum_cons]
                                cases hpx : P x with
                                | true =>
                                  simp only [↓reduceIte, List.map_cons, List.sum_cons,
                                    ih (fun y hy => hg y (List.mem_cons_of_mem x hy))]
                                | false =>
                                  simp only [Bool.false_eq_true, ↓reduceIte]
                                  have hgx : g x = 0 := by
                                    cases h : g x with
                                    | zero => rfl
                                    | succ _ =>
                                      have := hg x List.mem_cons_self (by omega)
                                      rw [hpx] at this; cases this
                                  rw [hgx, Nat.zero_add, ih (fun y hy => hg y (List.mem_cons_of_mem x hy))]
                            exact hextend (db tt) (fun r => holdsAll db [[r]] tgtFilters) _ fun tr _ hnz => by
                              have hc : cell sr tr = some out := by
                                cases h : decide (cell sr tr = some out) with
                                | true => exact of_decide_eq_true h
                                | false =>
                                  have hne : cell sr tr ≠ some out := of_decide_eq_false h
                                  simp [hne] at hnz
                              have hhold : holdsAll db [[sr, canRow sr tr]] filter = true := by
                                simp only [cell] at hc
                                cases hh : holdsAll db [[sr, canRow sr tr]] filter with
                                | true => rfl
                                | false => rw [hh] at hc; simp at hc
                              exact holdsAll_extractTargetSeedFilters db sr (canRow sr tr) tr
                                (fun c rest hstrip => by
                                  simp only [canRow]
                                  rw [mkMagicRow_target tk.length (tk.map sr) (rmTagTarget tr) c (by simp [hstrip])]
                                  exact rmTagTarget_strip hstrip)
                                filter hhold
                          -- Combine `hout1`, `hout2`, and `totalTrailCount_reverse`!
                          have hbeq_eq : ∀ (xs : List (OutRow α)),
                              @List.count (OutRow α) instBEqOfDecidableEq out xs =
                              @List.count (OutRow α) List.instBEq out xs := by
                            intro xs
                            induction xs with
                            | nil => rfl
                            | cons x xs ih =>
                              simp only [List.count_cons, ih]
                              congr 1
                              by_cases h : x = out
                              · subst h; simp
                              · simp [h, beq_eq_false_iff_ne.mpr h]
                          rw [hbeq_eq out₂, hbeq_eq out₁]
                          refine hout2.trans (Eq.trans ?_ hout1.symm)
                          congr 1; apply List.map_congr_left; intro sr _
                          congr 1; apply List.map_congr_left; intro tr _
                          rw [totalTrailCount_reverse (db et) near far eid hEdgeNd (tk.map sr) (tk.map tr)]
                        -- Finish `preRows` (handles both `d = false` and `d = true`)
                        simp only [preRows, List.nil_append]
                        have h1 : (List.map (fun p => evalItems db [p.1] p.2 items')
                            (List.map (fun lv => (lv, [lv]))
                              (List.filter (fun lv => holdsAll db [lv] filter')
                                (evalFroms db [] [.item (.table tt), .item revTrail, .item (.table tt)] [[]])))) = out₂ := by
                          simp [out₂, List.map_map, Function.comp_def]
                        have h2 : (List.map (fun p => evalItems db [p.1] p.2 items)
                            (List.map (fun lv => (lv, [lv]))
                              (List.filter (fun lv => holdsAll db [lv] filter)
                                (evalFroms db [] [.item (.table tt), .item fwdTrail] [[]])))) = out₁ := by
                          simp [out₁, List.map_map, Function.comp_def]
                        rw [h1, h2]
                        cases d
                        · exact hperm_out
                        · exact uniqueBy_id_perm hperm_out
              | derived _ | lateral _ | unnest _ | recTrail _ _ _ _ _ _ _ _ _ _ _ _
              | magicRecTrail _ _ _ _ _ _ _ _ _ _ | reach _ _ _ _ _ _ => cases hSeedUnfilt
    · exact ⟨.refl _, fun _ => rfl⟩
  · exact ⟨.refl _, fun _ => rfl⟩

private theorem preRows_derived_perm_rm (db : Tables α)
    (d : Bool) (items : List (Expr × String)) (filter : List Expr)
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    {inner₁ inner₂ : Select}
    (hp : (evalSelect db [] inner₁).Perm (evalSelect db [] inner₂)) :
    (preRows db [] (.mk d items [.item (.derived inner₁)] filter none ord off lim)).Perm
      (preRows db [] (.mk d items [.item (.derived inner₂)] filter none ord off lim)) := by
  simp only [preRows, evalFroms, evalItem, List.flatMap_singleton, List.nil_append, List.map_map]
  have hf : ((evalSelect db [] inner₁).map fun r => [lookupCell r]).Perm
      ((evalSelect db [] inner₂).map fun r => [lookupCell r]) := hp.map _
  have hkept := hf.filter (fun lv => holdsAll db [lv] filter)
  have hout := hkept.map (fun lv => evalItems db [lv] [lv] items)
  cases d
  · exact hout
  · exact uniqueBy_id_perm hout

/-- **`reverseMagicTop_preRows`**: flipping an unselective forward `magicRecTrail`
to a target-seeded reverse `magicRecTrail` at the top level (or inside a derived wrapper)
preserves `preRows` up to `List.Perm` and leaves `finishRows` unchanged. -/
theorem reverseMagicTop_preRows {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) (q : Query) :
    (preRows db [] (reverseMagicTop m q)).Perm (preRows db [] q) ∧
      ∀ rows : List (OutRow α), finishRows (reverseMagicTop m q) rows = finishRows q rows := by
  unfold reverseMagicTop
  split
  · rename_i d items inner filter ord off lim
    split
    · rename_i id iitems ifroms ifilter _
      let inner0 : Select := .mk id iitems ifroms ifilter none [] 0 none
      let inner1 : Select := reverseMagicSelect m inner0
      obtain ⟨hpi, hfi⟩ := reverseMagicSelect_preRows hv href inner0
      have hinner : (evalSelect db [] inner1).Perm (evalSelect db [] inner0) := by
        rw [← finishRows_preRows db [] inner1, ← finishRows_preRows db [] inner0, hfi]
        simp only [inner0, finishRows, window, List.drop_zero, orderRows_nil]
        exact hpi
      exact ⟨preRows_derived_perm_rm db d items filter ord off lim hinner, fun _ => rfl⟩
    · exact ⟨.refl _, fun _ => rfl⟩
  · exact reverseMagicSelect_preRows hv href q

end Soundness

end CypherLean.Sql
