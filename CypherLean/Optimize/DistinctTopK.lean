import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Proof.WellFormed
import CypherLean.Optimize.OrderContract

/-!
# Verified Redundant `DISTINCT` Elimination & `UNION ALL` Top-K Pushdown

Two verified passes:

1. **`distinctElim`**: Drops redundant `DISTINCT` (`d = true → false`) on a `SELECT`
   whenever the output rows are already guaranteed duplicate-free (`out.Nodup`):
   - global aggregation (`GROUP BY ()`), which always produces a single row;
   - `GROUP BY ks` when every grouping key is a column reference projected directly
     in the `SELECT` list;
   - a single node-table scan (`froms = [.item (.table nm.table)]`) when `ValidDb`
     guarantees unique primary keys and every column of `nm.key` is projected directly.
   Preserves `evalQuery db` row-for-row (`distinctElim_sound`).

2. **`unionTopK`**: Pushes `ORDER BY ... LIMIT (offset + limit)` into every unwindowed
   branch of a `UNION ALL` derived table beneath an outer `SELECT ... ORDER BY ... LIMIT k`
   (without `DISTINCT`, `WHERE`, or `GROUP BY`), whenever the outer `ORDER BY` keys map
   directly to output columns of the `UNION ALL`.
   Preserves `finishRows` up to a permutation of pre-rows (`unionTopK_answers`) and
   preserves `Observes` (`unionTopK_observes`) under `Scalar.OrderLaws`.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Part 1: Redundant `DISTINCT` elimination -/

/-- Whether `items` contains a direct projection of column `(lvl, pos, col)`. -/
def itemsProjectCol (lvl pos : Nat) (col : String) (items : List (Expr × String)) : Bool :=
  items.any fun (e, _) =>
    match e with
    | .col l p c => l == lvl && p == pos && c == col
    | _ => false

/-- Check whether `e` is a direct column reference `.col l p c` that is projected in `items`. -/
def keyProjectedIn (items : List (Expr × String)) : Expr → Bool
  | .col l p c => itemsProjectCol l p c items
  | _ => false

/-- Whether `Select.mk true items froms filter grp ...` is guaranteed to produce unique rows
on any valid database for `m`. -/
def isDistinctRedundant (m : Mapping) (lvl : Nat) (items : List (Expr × String))
    (froms : List From) (grp : Option (List Expr)) : Bool :=
  match grp with
  | some [] => true
  | some ks => ks.all (keyProjectedIn items)
  | none =>
    match froms with
    | [.item (.table tbl)] =>
      m.nodes.any fun nm =>
        nm.table == tbl && !nm.key.isEmpty &&
        nm.key.all fun k => itemsProjectCol lvl 0 k items
    | _ => false

/-- Drop redundant `DISTINCT` on a single `Select`. -/
def distinctElimSelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk true items froms filter grp ord off lim =>
    if isDistinctRedundant m lvl items froms grp then
      .mk false items froms filter grp ord off lim
    else
      .mk true items froms filter grp ord off lim
  | q => q

/-- Bottom-up redundant `DISTINCT` elimination across a full SQL query. -/
def distinctElim (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (distinctElimSelect m) 0

theorem distinctElimSelect_outputNames (m : Mapping) (lvl : Nat) :
    ∀ q : Select, (distinctElimSelect m lvl q).outputNames = q.outputNames
  | .mk true items froms filter grp ord off lim => by
    simp only [distinctElimSelect]
    split <;> rfl
  | .mk false .. => rfl
  | .unionAll .. => rfl

theorem distinctElim_outputNames (m : Mapping) (q : Query) :
    (distinctElim m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (distinctElimSelect_outputNames m) 0 q

section DistinctSoundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem uniqueBy_id_of_nodup {β : Type} [DecidableEq β] :
    ∀ {l : List β}, l.Nodup → uniqueBy id l = l
  | [], _ => rfl
  | x :: xs, hnd => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    simp only [uniqueBy]
    have hnot : (xs.any fun y => decide (y = x)) = false := by
      cases h : xs.any fun y => decide (y = x) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp h
        simp only [decide_eq_true_eq] at heq
        subst heq
        exact hx hy
    simp only [id, hnot, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (x :: ·) (uniqueBy_id_of_nodup hxs)

private theorem evalItems_col_mem {db : Tables α} {S : Stack α} {g : List (Level α)}
    {l p : Nat} {c : String} {items : List (Expr × String)}
    (hproj : itemsProjectCol l p c items = true) :
    ∃ idx, idx < items.length ∧
      (evalItems db S g items)[idx]?.map Prod.snd = some (lookupCol S l p c) := by
  induction items with
  | nil => simp [itemsProjectCol] at hproj
  | cons hd rest ih =>
    simp only [itemsProjectCol, List.any_cons, Bool.or_eq_true] at hproj
    rcases hproj with hhd | hrest
    · cases he : hd.1 with
      | col l' p' c' =>
        simp only [he, Bool.and_eq_true, beq_iff_eq] at hhd
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hhd
        refine ⟨0, by simp, ?_⟩
        simp [evalItems, he, evalExpr]
      | _ => simp [he] at hhd
    · obtain ⟨idx, hlt, hget⟩ := ih hrest
      exact ⟨idx + 1, by simp; omega, by simpa [evalItems] using hget⟩

private theorem evalItems_eq_implies_lookupCol {db : Tables α} {S1 S2 : Stack α}
    {g1 g2 : List (Level α)} {l p : Nat} {c : String} {items : List (Expr × String)}
    (hproj : itemsProjectCol l p c items = true)
    (heq : evalItems db S1 g1 items = evalItems db S2 g2 items) :
    lookupCol S1 l p c = lookupCol S2 l p c := by
  -- Use `itemsProjectCol` to find the exact index `idx` where `(l, p, c)` is projected!
  induction items with
  | nil => simp [itemsProjectCol] at hproj
  | cons hd rest ih =>
    simp only [evalItems, List.cons.injEq, Prod.mk.injEq] at heq
    simp only [itemsProjectCol, List.any_cons, Bool.or_eq_true] at hproj
    rcases hproj with hhd | hrest
    · cases h1 : hd.1 with
      | col l' p' c' =>
        simp only [h1, Bool.and_eq_true, beq_iff_eq] at hhd
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hhd
        simpa [h1, evalExpr] using heq.1.2
      | _ => simp [h1] at hhd
    · exact ih hrest heq.2

private theorem evalItems_eq_implies_evalKeys {db : Tables α} {S1 S2 : Stack α}
    {g1 g2 : List (Level α)} {items : List (Expr × String)} :
    ∀ {ks : List Expr}, ks.all (keyProjectedIn items) = true →
      evalItems db S1 g1 items = evalItems db S2 g2 items →
      evalKeys db S1 ks = evalKeys db S2 ks
  | [], _, _ => rfl
  | k :: rest, hall, heq => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hrest := evalItems_eq_implies_evalKeys hall.2 heq
    cases k with
    | col l p c =>
      simp only [evalKeys, evalExpr, List.cons.injEq]
      exact ⟨evalItems_eq_implies_lookupCol hall.1 heq, hrest⟩
    | _ => simp [keyProjectedIn] at hall

private theorem groupBy_nonempty {β γ : Type} [DecidableEq β] (key : γ → β) :
    ∀ (xs : List γ) (g : List γ), g ∈ groupBy key xs → g ≠ [] := by
  suffices ∀ (n : Nat) (xs : List γ), xs.length ≤ n → ∀ g ∈ groupBy key xs, g ≠ [] by
    intro xs; exact this xs.length xs (Nat.le_refl _)
  intro n; induction n with
  | zero => intro xs hlen g hg; cases xs with | nil => simp [groupBy] at hg | cons _ _ => simp at hlen
  | succ n ih =>
    intro xs hlen g hg
    cases xs with
    | nil => simp [groupBy] at hg
    | cons x rest =>
      simp only [groupBy, List.mem_cons] at hg
      rcases hg with rfl | hrest
      · simp
      · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega)) g hrest

private theorem groupBy_mem_sub {β γ : Type} [DecidableEq β] (key : γ → β) :
    ∀ (n : Nat) (xs : List γ), xs.length ≤ n →
      ∀ (g : List γ), g ∈ groupBy key xs → ∀ z ∈ g, z ∈ xs
  | _, [], _, _, h, _, _ => by simp [groupBy] at h
  | 0, _ :: _, hlen, _, _, _, _ => by simp at hlen
  | n + 1, x :: xs, hlen, g, hg, z, hz => by
    simp only [groupBy, List.mem_cons] at hg
    rcases hg with rfl | hg'
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_filter.mp hz').1
    · have hlt : (xs.filter fun y => !decide (key y = key x)).length ≤ n :=
        Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega)
      have hmem := groupBy_mem_sub key n _ hlt g hg' z hz
      exact List.mem_cons_of_mem _ (List.mem_filter.mp hmem).1

private theorem groupBy_pairwise_ne {β γ : Type} [DecidableEq β] (key : γ → β) :
    ∀ (xs : List γ),
      (groupBy key xs).Pairwise fun g₁ g₂ =>
        ∀ a ∈ g₁, ∀ b ∈ g₂, key a ≠ key b := by
  suffices ∀ (n : Nat) (xs : List γ), xs.length ≤ n →
      (groupBy key xs).Pairwise fun g₁ g₂ => ∀ a ∈ g₁, ∀ b ∈ g₂, key a ≠ key b by
    intro xs; exact this xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hlen
    cases xs with
    | nil => simp [groupBy]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro xs hlen
    cases xs with
    | nil => simp [groupBy]
    | cons x rest =>
      simp only [groupBy, List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro g₂ hg₂ a ha b hb
        have hka : key a = key x := by
          rcases List.mem_cons.mp ha with rfl | ha'
          · rfl
          · exact of_decide_eq_true (List.mem_filter.mp ha').2
        have hb_mem : b ∈ rest.filter (fun y => !decide (key y = key x)) :=
          groupBy_mem_sub key _ _ (Nat.le_refl _) g₂ hg₂ b hb
        have hkb : key b ≠ key x := by
          have := (List.mem_filter.mp hb_mem).2
          simpa using this
        rw [hka]; exact hkb.symm
      · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega))

private theorem nodup_map_of_pairwise {β γ : Type} {f : β → γ} {R : β → β → Prop} {l : List β}
    (hpw : l.Pairwise R) (hinj : ∀ a b, R a b → f a ≠ f b) : (l.map f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hpw.2⟩
    intro hmem
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
    exact hinj x y (hpw.1 y hy) heq.symm

theorem distinctElimSelect_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) (q : Select) :
    evalSelect db S (distinctElimSelect m S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases d with
    | false => rfl
    | true =>
      simp only [distinctElimSelect]
      split
      · rename_i hred
        cases grp with
        | some ks =>
          cases ks with
          | nil =>
            unfold evalSelect
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [uniqueBy_id_of_nodup (by simp)]
          | cons k rest =>
            unfold evalSelect
            simp only [Bool.false_eq_true, ↓reduceIte]
            apply congrArg (fun x => window off lim (orderRows ord x))
            symm
            apply uniqueBy_id_of_nodup
            simp only [isDistinctRedundant] at hred
            rw [List.map_map]
            have hpw := groupBy_pairwise_ne (fun lv => evalKeys db (S ++ [lv]) (k :: rest))
              ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)
            have hne := groupBy_nonempty (fun lv => evalKeys db (S ++ [lv]) (k :: rest))
              ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)
            have hpw2 : (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: rest))
                ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)).Pairwise
                fun g₁ g₂ => evalKeys db (S ++ [g₁.headD []]) (k :: rest) ≠ evalKeys db (S ++ [g₂.headD []]) (k :: rest) := by
              have haux : ∀ {ls : List (List (Level α))},
                  (∀ g ∈ ls, g ≠ []) →
                  (ls.Pairwise fun g₁ g₂ => ∀ a ∈ g₁, ∀ b ∈ g₂,
                    evalKeys db (S ++ [a]) (k :: rest) ≠ evalKeys db (S ++ [b]) (k :: rest)) →
                  ls.Pairwise fun g₁ g₂ =>
                    evalKeys db (S ++ [g₁.headD []]) (k :: rest) ≠ evalKeys db (S ++ [g₂.headD []]) (k :: rest) := by
                intro ls hne' hp'
                induction ls with
                | nil => exact .nil
                | cons g gs ih =>
                  rw [List.pairwise_cons] at hp' ⊢
                  refine ⟨?_, ih (fun x hx => hne' x (List.mem_cons_of_mem _ hx)) hp'.2⟩
                  intro g₂ hg₂
                  have hg1_ne := hne' g (List.mem_cons_self ..)
                  have hg2_ne := hne' g₂ (List.mem_cons_of_mem _ hg₂)
                  cases g with
                  | nil => exact absurd rfl hg1_ne
                  | cons a _ =>
                    cases g₂ with
                    | nil => exact absurd rfl hg2_ne
                    | cons b _ =>
                      simp only [List.headD_cons]
                      exact hp'.1 (b :: _) hg₂ a (List.mem_cons_self ..) b (List.mem_cons_self ..)
              exact haux hne hpw
            exact nodup_map_of_pairwise hpw2 fun g₁ g₂ hneq heq =>
              hneq (evalItems_eq_implies_evalKeys hred heq)
        | none =>
          unfold evalSelect
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply congrArg (fun x => window off lim (orderRows ord x))
          symm
          apply uniqueBy_id_of_nodup
          simp only [isDistinctRedundant] at hred
          cases froms with
          | nil => simp at hred
          | cons f rest =>
            cases rest with
            | cons _ _ => simp at hred
            | nil =>
              cases f with
              | leftJoin _ _ => simp at hred
              | item it =>
                cases it with
                | table tbl =>
                  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
                    Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at hred
                  obtain ⟨nm, hnm, ⟨rfl, _⟩, hproj⟩ := hred
                  simp only [evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil,
                    List.append_nil, List.nil_append, List.map_map]
                  have hpw_db : (db nm.table).Pairwise fun r₁ r₂ => nm.key.map r₁ ≠ nm.key.map r₂ :=
                    (hv.1 nm hnm).2
                  have hpw_lv : ((db nm.table).map fun r => [r]).Pairwise
                      fun lv₁ lv₂ => ∀ r₁ r₂, lv₁ = [r₁] → lv₂ = [r₂] → nm.key.map r₁ ≠ nm.key.map r₂ := by
                    rw [List.pairwise_map]
                    exact hpw_db.imp fun h _ _ h1 h2 => by cases h1; cases h2; exact h
                  have hpw_kept := hpw_lv.filter (fun lv => holdsAll db (S ++ [lv]) filter)
                  have hpw_kept' : (((db nm.table).map fun r => [r]).filter fun lv => holdsAll db (S ++ [lv]) filter).Pairwise
                      fun lv₁ lv₂ =>
                        evalItems db (S ++ [lv₁]) [lv₁] items ≠ evalItems db (S ++ [lv₂]) [lv₂] items := by
                    -- Every element of `kept` is a singleton `[r]`
                    have hsing : ∀ lv ∈ ((db nm.table).map fun r => [r]).filter (fun lv => holdsAll db (S ++ [lv]) filter),
                        ∃ r, lv = [r] := by
                      intro lv hlv
                      obtain ⟨r, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hlv).1
                      exact ⟨r, rfl⟩
                    have haux : ∀ {ls : List (Level α)},
                        (∀ lv ∈ ls, ∃ r, lv = [r]) →
                        (ls.Pairwise fun lv₁ lv₂ => ∀ r₁ r₂, lv₁ = [r₁] → lv₂ = [r₂] → nm.key.map r₁ ≠ nm.key.map r₂) →
                        ls.Pairwise fun lv₁ lv₂ =>
                          evalItems db (S ++ [lv₁]) [lv₁] items ≠ evalItems db (S ++ [lv₂]) [lv₂] items := by
                      intro ls hs hp
                      induction ls with
                      | nil => exact .nil
                      | cons lv1 rest ih =>
                        rw [List.pairwise_cons] at hp ⊢
                        refine ⟨?_, ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) hp.2⟩
                        intro lv2 hlv2 heq
                        obtain ⟨r1, rfl⟩ := hs lv1 (List.mem_cons_self ..)
                        obtain ⟨r2, rfl⟩ := hs lv2 (List.mem_cons_of_mem _ hlv2)
                        apply hp.1 [r2] hlv2 r1 r2 rfl rfl
                        apply List.map_congr_left
                        intro c hc
                        have hcol := evalItems_eq_implies_lookupCol (hproj c hc) heq
                        have hgetS : ∀ r : Row α, lookupCol (S ++ [[r]]) S.length 0 c = r c := by
                          intro r; simp [lookupCol]
                        simpa [hgetS] using hcol
                    exact haux hsing hpw_kept
                  exact nodup_map_of_pairwise hpw_kept' fun _ _ h => h
                | _ => simp at hred
      · rfl

/-- **`distinctElim_sound`**: dropping redundant `DISTINCT` preserves `evalQuery db`
row-for-row on every valid database. -/
theorem distinctElim_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db) (q : Query) :
    evalQuery db (distinctElim m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => distinctElimSelect_sound hv S q) [] q

end DistinctSoundness

/-! ## Part 2: Top-K pushdown into `UNION ALL` -/

/-- Find the ordinal index of `name` in `names`. -/
def findNameIdx (names : List String) (name : String) : Option Nat :=
  names.findIdx? (· == name)

/-- Map an outer `ORDER BY` key `(idx, dir, nulls)` through `items` (which read from `(0, 0)`)
into a branch ordinal in `names`. -/
def mapOrderKeyToUnion (items : List (Expr × String)) (names : List String)
    (k : Nat × SortDir × NullsOrder) : Option (Nat × SortDir × NullsOrder) :=
  match items[k.1]? with
  | some (.col 0 0 colName, _) =>
    (findNameIdx names colName).map fun j => (j, k.2.1, k.2.2)
  | _ => none

/-- Map an entire `ORDER BY` clause into branch ordinals of `UNION ALL`. -/
def mapOrderToUnion (items : List (Expr × String)) (names : List String) :
    List (Nat × SortDir × NullsOrder) → Option (List (Nat × SortDir × NullsOrder))
  | [] => some []
  | k :: rest => do
    let k' ← mapOrderKeyToUnion items names k
    let rest' ← mapOrderToUnion items names rest
    pure (k' :: rest')

/-- Push `ORDER BY branchOrd LIMIT topN` into every unwindowed leaf `SELECT` of a `UNION ALL`
tree whose output width matches `arity`. -/
def pushTopKUnion (arity : Nat) (branchOrd : List (Nat × SortDir × NullsOrder)) (topN : Nat) :
    Select → Select
  | .unionAll names a b =>
    if names.length == arity then
      .unionAll names (pushTopKUnion arity branchOrd topN a) (pushTopKUnion arity branchOrd topN b)
    else
      .unionAll names a b
  | .mk d items froms filter grp [] 0 none =>
    if items.length == arity then
      .mk d items froms filter grp branchOrd 0 (some topN)
    else
      .mk d items froms filter grp [] 0 none
  | q => q

/-- Top-level Top-K pushdown into a `UNION ALL` derived table. -/
def unionTopK : Query → Query
  | q@(.mk false items [.item (.derived u@(.unionAll names _ _))] [] none ord@(_ :: _) off (some k)) =>
    if names.Nodup then
      match mapOrderToUnion items names ord with
      | some branchOrd =>
        .mk false items [.item (.derived (pushTopKUnion names.length branchOrd (off + k) u))]
          [] none ord off (some k)
      | none => q
    else q
  | q => q

theorem pushTopKUnion_outputNames (arity : Nat) (branchOrd : List (Nat × SortDir × NullsOrder))
    (topN : Nat) : ∀ q : Select, (pushTopKUnion arity branchOrd topN q).outputNames = q.outputNames
  | .unionAll .. => by simp only [pushTopKUnion]; split <;> rfl
  | .mk _ _ _ _ _ [] 0 none => by simp only [pushTopKUnion]; split <;> rfl
  | .mk _ _ _ _ _ (_ :: _) _ _ => rfl
  | .mk _ _ _ _ _ [] (_ + 1) _ => rfl
  | .mk _ _ _ _ _ [] 0 (some _) => rfl

theorem unionTopK_outputNames (q : Query) : (unionTopK q).outputNames = q.outputNames := by
  unfold unionTopK
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

section TopKSoundness
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Inserting `x` into a list `l` whose first `n` elements are all `≤ x` leaves `l.take n`
unchanged. -/
private theorem take_insertBy_of_ge {γ : Type} {cmp : γ → γ → Ordering}
    (h : TotalPreorder cmp) {x : γ} :
    ∀ {n : Nat} {l : List γ}, n ≤ l.length → (∀ y ∈ l.take n, cmp x y ≠ .lt) →
      (insertBy (fun a b => cmp a b == .lt) x l).take n = l.take n
  | 0, _, _, _ => rfl
  | _ + 1, [], hle, _ => by simp at hle
  | n + 1, y :: ys, hle, hall => by
    have hxy : cmp x y ≠ .lt := hall y (by simp)
    simp only [insertBy, beq_iff_eq, hxy, ↓reduceIte, List.take_succ_cons]
    congr 1
    exact take_insertBy_of_ge h (by simp at hle; omega) (fun z hz => hall z (by simp [hz]))

/-- Clean multiplicity-based lemma: if `acc` is sorted and has at least `n` elements `y` with
`cmp x y ≠ .lt`, then every element in `acc.take n` satisfies `cmp x z ≠ .lt`. -/
private theorem take_all_le_of_countP {γ : Type} {cmp : γ → γ → Ordering}
    (h : TotalPreorder cmp) {x : γ} :
    ∀ {n : Nat} {acc : List γ}, SortedBy cmp acc →
      n ≤ acc.countP (fun y => decide (cmp x y ≠ .lt)) →
      ∀ z ∈ acc.take n, cmp x z ≠ .lt
  | 0, _, _, _, _, hz => by simp at hz
  | _ + 1, [], _, hcnt, _, hz => by simp at hz
  | n + 1, a :: rest, hsort, hcnt, z, hz => by
    simp only [SortedBy, List.pairwise_cons] at hsort
    have hxa : cmp x a ≠ .lt := by
      intro hlt
      -- If `cmp x a = .lt`, then for every `b ∈ rest`, `cmp b a ≠ .lt`, so `cmp x b = .lt`!
      have hnone : (a :: rest).countP (fun y => decide (cmp x y ≠ .lt)) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy
        simp only [decide_eq_true_eq, Classical.not_not]
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hlt
        · have hba : cmp y a ≠ .lt := hsort.1 y hy'
          have hab : cmp a y ≠ .gt := by
            intro hgt; exact hba ((h.gt_iff_lt a y).mp hgt)
          exact h.lt_of_lt_of_le hlt hab
      omega
    simp only [List.take_succ_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact hxa
    · simp only [List.countP_cons, decide_eq_true hxa, ↓reduceIte] at hcnt
      exact take_all_le_of_countP h hsort.2 (by omega) z hz'

private theorem countP_insertBy_ge {γ : Type} (lt : γ → γ → Bool) (p : γ → Bool) (x : γ) (l : List γ) :
    l.countP p ≤ (insertBy lt x l).countP p := by
  have hp := perm_insertBy lt x l
  rw [hp.countP_eq p, List.countP_cons]
  split <;> omega

private theorem foldl_insertBy_take_eq {γ : Type} {cmp : γ → γ → Ordering}
    (h : TotalPreorder cmp) {n : Nat} :
    ∀ (rest acc : List γ), SortedBy cmp acc →
      (∀ x ∈ rest, n ≤ acc.countP (fun y => decide (cmp x y ≠ .lt))) →
      (rest.foldl (fun acc x => insertBy (fun a b => cmp a b == .lt) x acc) acc).take n = acc.take n
  | [], _, _, _ => rfl
  | x :: xs, acc, hsort, hge => by
    rw [List.foldl_cons]
    have hcntx := hge x (List.mem_cons_self ..)
    have hlen : n ≤ acc.length := Nat.le_trans hcntx (List.countP_le_length)
    have hstep := take_insertBy_of_ge h hlen (take_all_le_of_countP h hsort hcntx)
    have hsort' := sorted_insertBy h x acc hsort
    have hge' : ∀ y ∈ xs, n ≤ (insertBy (fun a b => cmp a b == .lt) x acc).countP (fun z => decide (cmp y z ≠ .lt)) := by
      intro y hy
      exact Nat.le_trans (hge y (List.mem_cons_of_mem _ hy)) (countP_insertBy_ge _ _ _ _)
    rw [foldl_insertBy_take_eq h xs _ hsort' hge', hstep]

private theorem sortBy_append_eq_take {γ : Type} {cmp : γ → γ → Ordering}
    (h : TotalPreorder cmp) {n : Nat} {kept dropped : List γ}
    (hge : ∀ x ∈ dropped, n ≤ kept.countP (fun y => decide (cmp x y ≠ .lt))) :
    (sortBy (fun a b => cmp a b == .lt) (kept ++ dropped)).take n =
    (sortBy (fun a b => cmp a b == .lt) kept).take n := by
  unfold sortBy
  rw [List.foldl_append]
  apply foldl_insertBy_take_eq h dropped _ (sorted_sortBy h kept)
  intro x hx
  rw [(perm_sortBy _ kept).countP_eq]
  exact hge x hx

/-- For any sorted list `s`, every element `x ∈ s.drop n` has at least `n` elements in `s.take n`
that are `≤ x`. -/
private theorem sorted_drop_countP_take {γ : Type} {cmp : γ → γ → Ordering}
    {n : Nat} {s : List γ} (hsort : SortedBy cmp s)
    {x : γ} (hx : x ∈ s.drop n) :
    n ≤ (s.take n).countP (fun y => decide (cmp x y ≠ .lt)) := by
  have hlt : n < s.length := by
    cases hle : Nat.decLt n s.length with
    | isTrue h => exact h
    | isFalse h =>
      have : s.drop n = [] := List.drop_eq_nil_of_le (by omega)
      rw [this] at hx; cases hx
  have htake_len : (s.take n).length = n := by simp; omega
  have hsplit : s = s.take n ++ s.drop n := (List.take_append_drop n s).symm
  rw [hsplit] at hsort
  have hall : ∀ y ∈ s.take n, cmp x y ≠ .lt := by
    intro y hy
    exact (List.pairwise_append.mp hsort).2.2 y hy x hx
  have hcnt : (s.take n).countP (fun y => decide (cmp x y ≠ .lt)) = (s.take n).length := by
    rw [List.countP_eq_length]
    intro y hy
    exact decide_eq_true (hall y hy)
  rw [hcnt, htake_len]
  exact Nat.le_refl _

/-- Core Top-K pushdown theorem on lists: replacing each branch `A` with `(sortBy lt A).take n`
produces a list whose sorted top-`n` equals the sorted top-`n` of some permutation of `A`. -/
private theorem topK_branch_split {γ : Type} {cmp : γ → γ → Ordering}
    (h : TotalPreorder cmp) (n : Nat) (A : List γ) :
    let kept := (sortBy (fun a b => cmp a b == .lt) A).take n
    let dropped := (sortBy (fun a b => cmp a b == .lt) A).drop n
    (kept ++ dropped).Perm A ∧
    ∀ x ∈ dropped, n ≤ kept.countP (fun y => decide (cmp x y ≠ .lt)) := by
  refine ⟨?_, fun x hx => sorted_drop_countP_take (sorted_sortBy h A) hx⟩
  rw [List.take_append_drop]
  exact perm_sortBy _ A

/-- Every index produced by `findNameIdx names name = some j` is `< names.length`. -/
private theorem findNameIdx_lt : ∀ {names : List String} {name : String} {j : Nat},
    findNameIdx names name = some j → j < names.length
  | [], _, _, h => by simp [findNameIdx] at h
  | hd :: rest, name, j, h => by
    simp only [findNameIdx, List.findIdx?_cons] at h
    split at h
    · cases h; simp
    · cases hf : rest.findIdx? (· == name) with
      | none => simp [hf] at h
      | some j' =>
        simp [hf] at h
        subst h
        exact Nat.succ_lt_succ (findNameIdx_lt hf)

private theorem mapOrderToUnion_lt {items : List (Expr × String)} {names : List String} :
    ∀ {ord branchOrd : List (Nat × SortDir × NullsOrder)},
      mapOrderToUnion items names ord = some branchOrd →
      ∀ k ∈ branchOrd, k.1 < names.length
  | [], _, h => by simp [mapOrderToUnion] at h; subst h; intro _ hk; cases hk
  | k :: rest, bos, h => by
    simp only [mapOrderToUnion, Option.bind_eq_bind] at h
    cases hk : mapOrderKeyToUnion items names k with
    | none => simp [hk] at h
    | some k' =>
      simp only [hk, Option.bind_some] at h
      cases hr : mapOrderToUnion items names rest with
      | none => simp [hr] at h
      | some rest' =>
        simp [hr] at h
        subst h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · unfold mapOrderKeyToUnion at hk
          split at hk
          · obtain ⟨j, hidx, rfl⟩ := Option.map_eq_some'.mp hk
            exact findNameIdx_lt hidx
          · cases hk
        · exact mapOrderToUnion_lt hr x hx'

/-- Key-comparison agreement between outer projected rows and branch rows (works for any `vals` length). -/
private theorem lookupCell_zip_findNameIdx {names : List String} (hnd : names.Nodup)
    {vals : List (Option α)} {name : String} {j : Nat}
    (hidx : findNameIdx names name = some j) :
    lookupCell (names.zip vals) name = vals[j]?.join := by
  induction names generalizing vals j with
  | nil => simp [findNameIdx] at hidx
  | cons hd rest ih =>
    obtain ⟨hnotmem, hnd_rest⟩ := List.nodup_cons.mp hnd
    simp only [findNameIdx, List.findIdx?_cons] at hidx
    cases vals with
    | nil =>
      split at hidx
      · cases hidx; simp [lookupCell]
      · cases hf : rest.findIdx? (· == name) with
        | none => simp [hf] at hidx
        | some j' =>
          simp [hf] at hidx
          subst hidx; simp [lookupCell]
    | cons v vs =>
      by_cases heq : hd = name
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hidx
        subst hidx
        simp [lookupCell]
      · have hne : (hd == name) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hidx
        cases hf : rest.findIdx? (· == name) with
        | none => simp [hf] at hidx
        | some j' =>
          simp [hf] at hidx
          subst hidx
          simp only [List.zip_cons_cons, lookupCell, List.find?_cons, hne, Bool.false_eq_true, ↓reduceIte]
          exact ih hnd_rest hf

private theorem getElem?_zip_snd (names : List String) (r : OutRow α) {j : Nat} (hj : j < names.length) :
    (names.zip (r.map Prod.snd))[j]?.bind Prod.snd = r[j]?.bind Prod.snd := by
  induction names generalizing r j with
  | nil => simp at hj
  | cons hd rest ih =>
    cases r with
    | nil => simp
    | cons p ps =>
      cases j with
      | zero => simp
      | succ j' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        simp only [List.map_cons, List.zip_cons_cons, List.getElem?_cons_succ]
        exact ih ps hj

private theorem rowCmp_zip_eq (names : List String) (branchOrd : List (Nat × SortDir × NullsOrder))
    (hlt : ∀ k ∈ branchOrd, k.1 < names.length) (r₁ r₂ : OutRow α) :
    rowCmp branchOrd (names.zip (r₁.map Prod.snd)) (names.zip (r₂.map Prod.snd)) =
    rowCmp branchOrd r₁ r₂ := by
  simp only [rowCmp]
  have hm : ∀ r : OutRow α,
      branchOrd.map (fun k => (names.zip (r.map Prod.snd))[k.1]?.bind Prod.snd) =
      branchOrd.map (fun k => r[k.1]?.bind Prod.snd) := fun r =>
    List.map_congr_left fun k hk => getElem?_zip_snd names r (hlt k hk)
  rw [hm r₁, hm r₂]

private theorem evalItems_eq_map (db : Tables α) (S : Stack α) (g : List (Level α)) :
    ∀ (its : List (Expr × String)),
      evalItems db S g its = its.map fun q => (q.2, evalExpr db S g q.1)
  | [] => rfl
  | _ :: xs => by simp [evalItems, evalItems_eq_map db S g xs]

private theorem rowCmp_outer_eq_branch (db : Tables α)
    (items : List (Expr × String)) (names : List String) (hnd : names.Nodup)
    (ord branchOrd : List (Nat × SortDir × NullsOrder))
    (hmap : mapOrderToUnion items names ord = some branchOrd)
    (r₁ r₂ : OutRow α) :
    rowCmp ord
      (evalItems db [[lookupCell (names.zip (r₁.map Prod.snd))]] [[lookupCell (names.zip (r₁.map Prod.snd))]] items)
      (evalItems db [[lookupCell (names.zip (r₂.map Prod.snd))]] [[lookupCell (names.zip (r₂.map Prod.snd))]] items) =
    rowCmp branchOrd r₁ r₂ := by
  have hkeys : ∀ (os bos : List (Nat × SortDir × NullsOrder)),
      mapOrderToUnion items names os = some bos →
      bos.map (fun k => (k.2.1, k.2.2)) = os.map (fun k => (k.2.1, k.2.2)) ∧
      os.map (fun k => ((evalItems db [[lookupCell (names.zip (r₁.map Prod.snd))]]
          [[lookupCell (names.zip (r₁.map Prod.snd))]] items)[k.1]?.bind Prod.snd)) =
      bos.map (fun k => r₁[k.1]?.bind Prod.snd) ∧
      os.map (fun k => ((evalItems db [[lookupCell (names.zip (r₂.map Prod.snd))]]
          [[lookupCell (names.zip (r₂.map Prod.snd))]] items)[k.1]?.bind Prod.snd)) =
      bos.map (fun k => r₂[k.1]?.bind Prod.snd) := by
    intro os
    induction os with
    | nil => intro bos hm; simp [mapOrderToUnion] at hm; subst hm; simp
    | cons k rest ih =>
      intro bos hm
      simp only [mapOrderToUnion, Option.bind_eq_bind] at hm
      cases hk : mapOrderKeyToUnion items names k with
      | none => simp [hk] at hm
      | some k' =>
        simp only [hk, Option.bind_some] at hm
        cases hrest : mapOrderToUnion items names rest with
        | none => simp [hrest] at hm
        | some rest' =>
          simp [hrest] at hm
          subst hm
          obtain ⟨hdirs, hr1, hr2⟩ := ih rest' hrest
          unfold mapOrderKeyToUnion at hk
          split at hk
          · rename_i colName snd hitem
            obtain ⟨j, hidx, rfl⟩ := Option.map_eq_some'.mp hk
            have heval : ∀ r : OutRow α,
                (evalItems db [[lookupCell (names.zip (r.map Prod.snd))]]
                  [[lookupCell (names.zip (r.map Prod.snd))]] items)[k.1]?.bind Prod.snd =
                r[j]?.bind Prod.snd := by
              intro r
              have hget : (evalItems db [[lookupCell (names.zip (r.map Prod.snd))]]
                  [[lookupCell (names.zip (r.map Prod.snd))]] items)[k.1]? =
                  some (snd, lookupCell (names.zip (r.map Prod.snd)) colName) := by
                rw [evalItems_eq_map, List.getElem?_map, hitem]
                simp [evalExpr, lookupCol]
              rw [hget]
              dsimp only [Option.bind]
              rw [lookupCell_zip_findNameIdx hnd hidx, List.getElem?_map]
              cases r[j]? <;> rfl
            refine ⟨by simp [hdirs], by simp [heval r₁, hr1], by simp [heval r₂, hr2]⟩
          · cases hk
  obtain ⟨hdirs, hr1, hr2⟩ := hkeys ord branchOrd hmap
  simp only [rowCmp, hdirs, hr1, hr2]

/-- Core induction on `pushTopKUnion`: the pushed `UNION ALL` returns a subset `kept` of rows
such that there exists `dropped` with `(kept ++ dropped).Perm orig`, and every `x ∈ dropped`
has at least `topN` rows in `kept` that are `≤ x` under `branchOrd`. -/
private theorem pushTopKUnion_spec (hl : Scalar.OrderLaws α) (db : Tables α) (S : Stack α)
    (arity : Nat) (branchOrd : List (Nat × SortDir × NullsOrder))
    (hlt : ∀ k ∈ branchOrd, k.1 < arity) (topN : Nat) :
    ∀ (u : Select),
      ∃ dropped : List (OutRow α),
        (evalSelect db S (pushTopKUnion arity branchOrd topN u) ++ dropped).Perm (evalSelect db S u) ∧
        (∀ x ∈ dropped,
          topN ≤ (evalSelect db S (pushTopKUnion arity branchOrd topN u)).countP
            (fun y => decide (rowCmp branchOrd x y ≠ .lt)))
  | .unionAll names a b => by
    simp only [pushTopKUnion]
    split
    · rename_i harity
      simp only [beq_iff_eq] at harity
      have hlt_n : ∀ k ∈ branchOrd, k.1 < names.length := fun k hk => harity ▸ hlt k hk
      obtain ⟨da, hpa, hgea⟩ := pushTopKUnion_spec hl db S arity branchOrd hlt topN a
      obtain ⟨db', hpb, hgeb⟩ := pushTopKUnion_spec hl db S arity branchOrd hlt topN b
      let renam (r : OutRow α) : OutRow α := names.zip (r.map Prod.snd)
      refine ⟨da.map renam ++ db'.map renam, ?_, ?_⟩
      · simp only [evalSelect]
        have hpa' := hpa.map renam
        have hpb' := hpb.map renam
        rw [List.map_append] at hpa' hpb'
        have hperm : ((evalSelect db S (pushTopKUnion arity branchOrd topN a)).map renam ++
            (evalSelect db S (pushTopKUnion arity branchOrd topN b)).map renam ++
            (da.map renam ++ db'.map renam)).Perm
            (((evalSelect db S (pushTopKUnion arity branchOrd topN a)).map renam ++ da.map renam) ++
             ((evalSelect db S (pushTopKUnion arity branchOrd topN b)).map renam ++ db'.map renam)) := by
          simp only [List.append_assoc]
          apply List.Perm.append_left
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
        exact hperm.trans (hpa'.append hpb')
      · intro x hx
        simp only [evalSelect, List.countP_append, List.countP_map]
        rcases List.mem_append.mp hx with hxa | hxb
        · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hxa
          have h1 := hgea x0 hx0
          have hcongr : (evalSelect db S (pushTopKUnion arity branchOrd topN a)).countP
              ((fun y => decide (rowCmp branchOrd (renam x0) y ≠ .lt)) ∘ renam) =
              (evalSelect db S (pushTopKUnion arity branchOrd topN a)).countP
              (fun y => decide (rowCmp branchOrd x0 y ≠ .lt)) := by
            congr 1; funext y; simp [renam, rowCmp_zip_eq names branchOrd hlt_n]
          rw [hcongr]; omega
        · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hxb
          have h2 := hgeb x0 hx0
          have hcongr : (evalSelect db S (pushTopKUnion arity branchOrd topN b)).countP
              ((fun y => decide (rowCmp branchOrd (renam x0) y ≠ .lt)) ∘ renam) =
              (evalSelect db S (pushTopKUnion arity branchOrd topN b)).countP
              (fun y => decide (rowCmp branchOrd x0 y ≠ .lt)) := by
            congr 1; funext y; simp [renam, rowCmp_zip_eq names branchOrd hlt_n]
          rw [hcongr]; omega
    · exact ⟨[], by simp, fun _ h => by cases h⟩
  | .mk d items froms filter grp [] 0 none => by
    simp only [pushTopKUnion]
    split
    · have hpre : evalSelect db S (.mk d items froms filter grp branchOrd 0 (some topN)) =
          (orderRows branchOrd (evalSelect db S (.mk d items froms filter grp [] 0 none))).take topN := by
        unfold evalSelect
        simp [window, orderRows_nil]
      rw [hpre, orderRows_eq_sortBy]
      obtain ⟨hp, hge⟩ := topK_branch_split (rowCmp_totalPreorder hl branchOrd) topN
        (evalSelect db S (.mk d items froms filter grp [] 0 none))
      exact ⟨_, hp, hge⟩
    · exact ⟨[], by simp, fun _ h => by cases h⟩
  | .mk _ _ _ _ _ (_ :: _) _ _ => ⟨[], by simp [pushTopKUnion], fun _ h => by cases h⟩
  | .mk _ _ _ _ _ [] (_ + 1) _ => ⟨[], by simp [pushTopKUnion], fun _ h => by cases h⟩
  | .mk _ _ _ _ _ [] 0 (some _) => ⟨[], by simp [pushTopKUnion], fun _ h => by cases h⟩

private theorem window_take_add {β : Type} (off k : Nat) (l : List β) :
    window off (some k) l = ((l.take (off + k)).drop off).take k := by
  simp only [window, List.drop_take, Nat.add_sub_cancel_left]
  rw [List.take_take, Nat.min_self]

/-- **`unionTopK_answers`**: Top-K pushdown into `UNION ALL` returns `finishRows q rows` for
some permutation `rows` of `preRows db [] q`. -/
theorem unionTopK_answers (hl : Scalar.OrderLaws α) (db : Tables α) (q : Query) :
    ∃ rows, rows.Perm (preRows db [] q) ∧ evalQuery db (unionTopK q) = finishRows q rows := by
  unfold unionTopK
  split
  · rename_i items' names a b o os off' k
    split
    · rename_i hnd
      cases hmap : mapOrderToUnion items' names (o :: os) with
      | none => exact ⟨_, .refl _, (finishRows_preRows db [] _).symm⟩
      | some branchOrd =>
        have hlt := mapOrderToUnion_lt hmap
        let u := Select.unionAll names a b
        let u' := pushTopKUnion names.length branchOrd (off' + k) u
        obtain ⟨dropped, hperm, hge⟩ := pushTopKUnion_spec hl db [] names.length branchOrd hlt (off' + k) u
        let proj (r : OutRow α) : OutRow α :=
          evalItems db [[lookupCell r]] [[lookupCell r]] items'
        have hproj_cmp : ∀ r₁ r₂ : OutRow α,
            (∃ x₁ : OutRow α, r₁ = names.zip (x₁.map Prod.snd)) →
            (∃ x₂ : OutRow α, r₂ = names.zip (x₂.map Prod.snd)) →
            rowCmp (o :: os) (proj r₁) (proj r₂) = rowCmp branchOrd r₁ r₂ := by
          rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
          rw [rowCmp_outer_eq_branch db items' names hnd (o :: os) branchOrd hmap x₁ x₂,
              rowCmp_zip_eq names branchOrd hlt x₁ x₂]
        have hmem_zip : ∀ (s : Select), s = u ∨ s = u' →
            ∀ r ∈ evalSelect db [] s, ∃ x : OutRow α, r = names.zip (x.map Prod.snd) := by
          intro s hs r hr
          rcases hs with rfl | rfl
          · simp only [u, evalSelect, List.mem_append, List.mem_map] at hr
            rcases hr with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> exact ⟨x, rfl⟩
          · simp only [u', u, pushTopKUnion, beq_self_eq_true, ↓reduceIte, evalSelect,
              List.mem_append, List.mem_map] at hr
            rcases hr with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> exact ⟨x, rfl⟩
        let kept := evalSelect db [] u'
        have hpre_orig : preRows db [] (.mk false items' [.item (.derived u)] [] none (o :: os) off' (some k)) =
            (evalSelect db [] u).map proj := by
          simp only [preRows, evalFroms, evalItem, holdsAll, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte]
          rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.map_map, List.map_map, List.map_map]
          rfl
        have hpre_new : preRows db [] (.mk false items' [.item (.derived u')] [] none (o :: os) off' (some k)) =
            kept.map proj := by
          simp only [preRows, evalFroms, evalItem, holdsAll, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte, kept]
          rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.map_map, List.map_map, List.map_map]
          rfl
        refine ⟨kept.map proj ++ dropped.map proj, ?_, ?_⟩
        · rw [hpre_orig, ← List.map_append]
          exact hperm.map proj
        · dsimp only
          change evalSelect db [] (.mk false items' [.item (.derived u')] [] none (o :: os) off' (some k)) = _
          rw [← finishRows_preRows db [] (.mk false items' [.item (.derived u')] [] none (o :: os) off' (some k)),
              hpre_new]
          simp only [finishRows]
          rw [window_take_add, window_take_add, orderRows_eq_sortBy, orderRows_eq_sortBy]
          congr 2
          symm
          apply sortBy_append_eq_take (rowCmp_totalPreorder hl (o :: os))
          intro px hpx
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hpx
          have hx_zip : ∃ x0 : OutRow α, x = names.zip (x0.map Prod.snd) :=
            hmem_zip u (.inl rfl) x (hperm.mem_iff.mp (List.mem_append_right _ hx))
          rw [List.countP_map]
          have hcongr : kept.countP ((fun y => decide (rowCmp (o :: os) (proj x) y ≠ .lt)) ∘ proj) =
              kept.countP (fun y => decide (rowCmp branchOrd x y ≠ .lt)) := by
            have haux : ∀ (l : List (OutRow α)),
                (∀ y ∈ l, ∃ y0 : OutRow α, y = names.zip (y0.map Prod.snd)) →
                l.countP ((fun y => decide (rowCmp (o :: os) (proj x) y ≠ .lt)) ∘ proj) =
                l.countP (fun y => decide (rowCmp branchOrd x y ≠ .lt)) := by
              intro l hl_zip
              induction l with
              | nil => rfl
              | cons y ys ihy =>
                simp only [List.countP_cons, Function.comp_apply,
                  hproj_cmp x y hx_zip (hl_zip y (List.mem_cons_self ..)),
                  ihy (fun z hz => hl_zip z (List.mem_cons_of_mem _ hz))]
            exact haux kept (hmem_zip u' (.inr rfl))
          rw [hcongr]
          exact hge x hx
    · exact ⟨_, .refl _, (finishRows_preRows db [] _).symm⟩
  · exact ⟨_, .refl _, (finishRows_preRows db [] _).symm⟩

/-- **`unionTopK_observes`**: Top-K pushdown into `UNION ALL` preserves `Observes` under
`Scalar.OrderLaws`. -/
theorem unionTopK_observes (hl : Scalar.OrderLaws α) (db : Tables α) (q : Query) :
    Observes q (evalQuery db (unionTopK q)) (evalQuery db q) := by
  obtain ⟨rows, hp, heq⟩ := unionTopK_answers hl db q
  have horig : evalQuery db q = finishRows q (preRows db [] q) := (finishRows_preRows db [] q).symm
  cases q with
  | unionAll _ _ _ => simp [Observes, unionTopK]
  | mk d items froms filter grp ord off lim =>
    simp only [Observes]
    rw [heq, horig]
    exact window_orderRows_observable hl ord off lim hp

end TopKSoundness

end CypherLean.Sql

