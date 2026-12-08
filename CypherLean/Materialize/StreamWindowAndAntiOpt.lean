import CypherLean.Sql
import CypherLean.Statistics
import CypherLean.Materialize.StreamStateOpt
import CypherLean.Materialize.StreamWorkloadOpt

/-!
# Streaming Windowing, Anti-Join, Set-Op, OR-Join & Temporal Join Optimizations (Wave 5)

Five formally verified Flink streaming optimizations (zero `sorry`):

1. **Window TVF Pane Sharing (`stream.window-tvf-pane-share`)**:
   - `hopWindow_eq_paneSum`: proves that aggregating disjoint panes `[p, p+1)` and summing
     the `W / S` panes in `[start, start + numPanes)` equals directly scanning the full
     overlapping window `[start, start + numPanes)`.
2. **Streaming `NOT EXISTS` Anti-Join via Keyed Zero-Count (`stream.anti-join-zero-count`)**:
   - `notExists_eq_zeroCount_leftJoin`: lowers correlated `NOT EXISTS` into a keyed
     `COUNT(*)` aggregate + `LEFT JOIN ... WHERE COALESCE(__cnt, 0) = 0`, collapsing
     child churn into `0 ↔ >0` transitions.
3. **Streaming `UNION DISTINCT` → Keep-First `Deduplicate` (`stream.union-distinct-dedup`)**:
   - `unionDistinct_eq_dedupKeepFirst_perm`: on key-determined append-only streams,
     `UNION ALL` + retraction-free keep-first `Deduplicate(k)` produces the exact same
     distinct rows as full-row `UNION DISTINCT`.
4. **Streaming `OR`-Predicate Join → Parallel `UNION ALL` Equi-Joins (`stream.or-join-to-union`)**:
   - `orJoin_split_perm`: turns an `O(N²)` non-equi `a.k1 = b.k1 OR a.k2 = b.k2` join
     into two parallel hash-partitioned equi-joins (`k1 = k1` `UNION ALL` `k2 = k2 ∧ k1 ≠ k1`)
     with zero duplicates and unconditional `List.Perm` equivalence!
5. **Versioned Temporal Join Future-Insert Stability (`stream.temporal-versioned-join`)**:
   - `temporalVersion_stable_under_future`: proves that probing the latest dimension version
     at `r.ts ≤ eventTs` is completely invariant to future dimension updates (`r'.ts > eventTs`),
     eliminating retroactive retraction storms in Flink streaming!
-/

namespace CypherLean.Materialize

open CypherLean

/-! ## Part 1: Window TVF Pane Sharing (`stream.window-tvf-pane-share`) -/

/-- Direct count of rows whose pane index falls in `[start, start + numPanes)`. -/
def hopWindowCountDirect {ρ : Type} (paneOf : ρ → Nat) (start numPanes : Nat)
    (rows : List ρ) : Nat :=
  (rows.filter fun r => decide (start ≤ paneOf r ∧ paneOf r < start + numPanes)).length

/-- Pane-shared count: compute per-pane counts once and sum the `numPanes` disjoint panes
`start, start + 1, ..., start + numPanes - 1`. -/
def hopWindowCountViaPanes {ρ : Type} (paneOf : ρ → Nat) (start numPanes : Nat)
    (rows : List ρ) : Nat :=
  Sql.natSum ((List.range numPanes).map fun i =>
    (rows.filter fun r => decide (paneOf r = start + i)).length)

private theorem natSum_append (xs ys : List Nat) :
    Sql.natSum (xs ++ ys) = Sql.natSum xs + Sql.natSum ys := by
  induction xs with
  | nil => simp [Sql.natSum]
  | cons x rest ih => simp [Sql.natSum, ih, Nat.add_assoc]

/-- **`hopWindow_eq_paneSum`**: summing the counts of `numPanes` disjoint panes equals the
exact direct hopping-window count — enabling `W / S`-way pane sharing in Flink Window TVFs! -/
theorem hopWindow_eq_paneSum {ρ : Type} (paneOf : ρ → Nat) (start : Nat) :
    ∀ (numPanes : Nat) (rows : List ρ),
      hopWindowCountViaPanes paneOf start numPanes rows =
        hopWindowCountDirect paneOf start numPanes rows
  | 0, rows => by
    unfold hopWindowCountViaPanes hopWindowCountDirect
    have hempty : rows.filter (fun r => decide (start ≤ paneOf r ∧ paneOf r < start + 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r _; intro h; have := of_decide_eq_true h; omega
    rw [hempty]
    rfl
  | n + 1, rows => by
    unfold hopWindowCountViaPanes hopWindowCountDirect
    rw [List.range_succ, List.map_append, natSum_append, List.map_cons, List.map_nil]
    simp only [Sql.natSum, Nat.add_zero]
    have ih := hopWindow_eq_paneSum paneOf start n rows
    unfold hopWindowCountViaPanes hopWindowCountDirect at ih
    rw [ih]
    -- Split `[start, start + n + 1)` into `[start, start + n)` and `{start + n}`.
    let inAll : ρ → Bool := fun r => decide (start ≤ paneOf r ∧ paneOf r < start + (n + 1))
    let inInit : ρ → Bool := fun r => decide (start ≤ paneOf r ∧ paneOf r < start + n)
    have hpart := Sql.list_filter_split_perm inAll inInit rows
    have hlen := hpart.length_eq
    have h1 : rows.filter (fun r => inAll r && inInit r) = rows.filter inInit := by
      apply List.filter_congr; intro r _
      simp only [inAll, inInit]
      cases h : decide (start ≤ paneOf r ∧ paneOf r < start + n) with
      | false => simp
      | true =>
        have ⟨hlo, hhi⟩ := of_decide_eq_true h
        have hhi' : paneOf r < start + (n + 1) := by omega
        simp [hlo, hhi']
    have h2 : rows.filter (fun r => inAll r && !inInit r) =
        rows.filter (fun r => decide (paneOf r = start + n)) := by
      apply List.filter_congr; intro r _
      simp only [inAll, inInit]
      by_cases heq : paneOf r = start + n
      · have hlo : start ≤ paneOf r := by omega
        have hhi : paneOf r < start + (n + 1) := by omega
        have hnot : ¬ (start ≤ paneOf r ∧ paneOf r < start + n) := by omega
        simp [heq, hlo, hhi, hnot]
      · cases h : decide (start ≤ paneOf r ∧ paneOf r < start + (n + 1)) with
        | false => simp [heq]
        | true =>
          have ⟨hlo, hhi⟩ := of_decide_eq_true h
          have hlt : paneOf r < start + n := by omega
          simp [hlo, hlt, heq]
    rw [List.length_append, h1, h2] at hlen
    exact hlen

/-- Render Flink Window TVF `HOP` pane-shared aggregation SQL. -/
def renderWindowTvfHopFlinkSql (table tsCol groupCols slideInterval sizeInterval : String) : String :=
  let grpPrefix := if groupCols.isEmpty then "" else s!"{groupCols}, "
  s!"SELECT {grpPrefix}window_start, window_end, COUNT(*) AS cnt\n" ++
  s!"FROM TABLE(\n" ++
  s!"  HOP(TABLE {table}, DESCRIPTOR({tsCol}), INTERVAL {slideInterval}, INTERVAL {sizeInterval})\n" ++
  s!")\n" ++
  s!"GROUP BY {grpPrefix}window_start, window_end"

/-! ## Part 2: Streaming `NOT EXISTS` Anti-Join via Keyed Zero-Count (`stream.anti-join-zero-count`) -/

/-- Direct correlated `NOT EXISTS (SELECT 1 FROM children WHERE childKey c = parentKey p)`. -/
def notExistsCorrelated {P C K : Type} [DecidableEq K]
    (pKey : P → K) (cKey : C → K) (parents : List P) (children : List C) : List P :=
  parents.filter fun p => !(children.any fun c => decide (cKey c = pKey p))

/-- Keyed zero-count `LEFT JOIN` lowering for `NOT EXISTS`:
`COALESCE(c.__cnt, 0) = 0`. -/
def notExistsViaZeroCount {P C K : Type} [DecidableEq K]
    (pKey : P → K) (cKey : C → K) (parents : List P) (children : List C) : List P :=
  parents.filter fun p => decide (paramSinkLookup cKey (pKey p) children = 0)

/-- **`notExists_eq_zeroCount_leftJoin`**: lowering correlated `NOT EXISTS` to a keyed
`COUNT(*)` aggregate + `LEFT JOIN ... WHERE COALESCE(__cnt, 0) = 0` produces the **exact
same parent rows** while coalescing child insert/delete storms into `0 ↔ >0` transitions. -/
theorem notExists_eq_zeroCount_leftJoin {P C K : Type} [DecidableEq K]
    (pKey : P → K) (cKey : C → K) (parents : List P) (children : List C) :
    notExistsViaZeroCount pKey cKey parents children =
      notExistsCorrelated pKey cKey parents children := by
  unfold notExistsViaZeroCount notExistsCorrelated
  apply List.filter_congr
  intro p _
  rw [paramSinkLift_sound]
  unfold paramQueryDirect
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false]
  constructor
  · intro hzero c hc
    have hnil : children.filter (fun r => decide (cKey r = pKey p)) = [] :=
      List.eq_nil_of_length_eq_zero hzero
    have hnot : c ∉ children.filter (fun r => decide (cKey r = pKey p)) := by simp [hnil]
    intro hdec
    exact hnot (List.mem_filter.mpr ⟨hc, decide_eq_true hdec⟩)
  · intro hnone
    have hnil : children.filter (fun r => decide (cKey r = pKey p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro c hc
      simp [hnone c hc]
    simp [hnil]

/-- Render Flink SQL lowering correlated `NOT EXISTS` via keyed zero-count `LEFT JOIN`. -/
def renderNotExistsZeroCountFlinkSql (parentTable childTable pKey cKey selectCols : String) : String :=
  s!"SELECT {selectCols}\n" ++
  s!"FROM {parentTable} AS p\n" ++
  s!"LEFT JOIN (SELECT {cKey}, COUNT(*) AS __cnt FROM {childTable} GROUP BY {cKey}) AS c\n" ++
  s!"  ON p.{pKey} = c.{cKey}\n" ++
  s!"WHERE COALESCE(c.__cnt, 0) = 0"

/-! ## Part 3: Streaming `UNION DISTINCT` → Keep-First `Deduplicate` (`stream.union-distinct-dedup`) -/

private theorem mem_dedupKeepFirstAux {ρ K : Type} [DecidableEq K]
    (key : ρ → K) (huniq : ∀ x y : ρ, key x = key y → x = y) :
    ∀ (xs : List ρ) (seen : List K) (z : ρ),
      z ∈ dedupKeepFirstAux key seen xs ↔ (z ∈ xs ∧ seen.contains (key z) = false)
  | [], _, z => by simp [dedupKeepFirstAux]
  | x :: rest, seen, z => by
    simp only [dedupKeepFirstAux]
    cases hcx : seen.contains (key x) with
    | true =>
      simp only [↓reduceIte, mem_dedupKeepFirstAux key huniq rest seen z, List.mem_cons]
      constructor
      · rintro ⟨hz, hns⟩; exact ⟨Or.inr hz, hns⟩
      · rintro ⟨rfl | hz, hns⟩
        · rw [hcx] at hns; contradiction
        · exact ⟨hz, hns⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        mem_dedupKeepFirstAux key huniq rest (key x :: seen) z]
      constructor
      · rintro (rfl | ⟨hz, hns⟩)
        · exact ⟨Or.inl rfl, hcx⟩
        · simp only [List.contains_cons, Bool.or_eq_false_iff] at hns
          exact ⟨Or.inr hz, hns.2⟩
      · rintro ⟨rfl | hz, hns⟩
        · exact Or.inl rfl
        · by_cases hkz : key z = key x
          · exact Or.inl (huniq z x hkz)
          · refine Or.inr ⟨hz, ?_⟩
            simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨hkz, hns⟩

private theorem nodup_dedupKeepFirstAux {ρ K : Type} [DecidableEq K]
    (key : ρ → K) (huniq : ∀ x y : ρ, key x = key y → x = y) :
    ∀ (xs : List ρ) (seen : List K), (dedupKeepFirstAux key seen xs).Nodup
  | [], _ => List.nodup_nil
  | x :: rest, seen => by
    simp only [dedupKeepFirstAux]
    split
    · exact nodup_dedupKeepFirstAux key huniq rest seen
    · rw [List.nodup_cons]
      refine ⟨?_, nodup_dedupKeepFirstAux key huniq rest (key x :: seen)⟩
      rw [mem_dedupKeepFirstAux key huniq rest (key x :: seen) x]
      rintro ⟨_, hns⟩
      simp at hns

private theorem nodup_uniqueBy_id {ρ : Type} [DecidableEq ρ] :
    ∀ xs : List ρ, (uniqueBy id xs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    simp only [uniqueBy]
    split
    · exact nodup_uniqueBy_id xs
    · rename_i hnot
      rw [List.nodup_cons]
      refine ⟨?_, nodup_uniqueBy_id xs⟩
      rw [mem_uniqueBy_id]
      intro hmem
      apply hnot
      simp only [List.any_eq_true, id, decide_eq_true_eq]
      exact ⟨x, hmem, rfl⟩

private theorem nodup_count_eq {ρ : Type} [DecidableEq ρ] :
    ∀ {l : List ρ} {z : ρ}, l.Nodup → l.count z = if z ∈ l then 1 else 0
  | [], _, _ => rfl
  | x :: xs, z, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.count_cons, List.mem_cons]
    by_cases hzx : z = x
    · subst hzx
      have h0 : xs.count z = 0 := List.count_eq_zero.mpr hnd.1
      simp [h0]
    · have hne : (x == z) = false := beq_eq_false_iff_ne.mpr (Ne.symm hzx)
      rw [nodup_count_eq hnd.2]
      simp [hne, hzx]

/-- **`unionDistinct_eq_dedupKeepFirst_perm`**: when rows are functionally determined by
key `key` (`key x = key y → x = y`), `UNION ALL` + retraction-free keep-first
`Deduplicate(key)` produces an **exact permutation** of full-row `UNION DISTINCT`! -/
theorem unionDistinct_eq_dedupKeepFirst_perm {ρ K : Type} [DecidableEq ρ] [DecidableEq K]
    (key : ρ → K) (huniq : ∀ x y : ρ, key x = key y → x = y) (xs ys : List ρ) :
    (dedupKeepFirst key (xs ++ ys)).Perm (uniqueBy id (xs ++ ys)) := by
  rw [List.perm_iff_count]
  intro z
  have h1 : (dedupKeepFirst key (xs ++ ys)).Nodup := nodup_dedupKeepFirstAux key huniq (xs ++ ys) []
  have h2 := nodup_uniqueBy_id (xs ++ ys)
  have hmem : z ∈ dedupKeepFirst key (xs ++ ys) ↔ z ∈ uniqueBy id (xs ++ ys) := by
    unfold dedupKeepFirst
    rw [mem_dedupKeepFirstAux key huniq (xs ++ ys) [] z, mem_uniqueBy_id]
    simp
  rw [nodup_count_eq h1, nodup_count_eq h2]
  by_cases hz : z ∈ uniqueBy id (xs ++ ys)
  · simp [hz, hmem.mpr hz]
  · simp [hz, show z ∉ dedupKeepFirst key (xs ++ ys) from fun h => hz (hmem.mp h)]

/-- Render Flink SQL rewriting `UNION DISTINCT` on append-only keyed streams to
`UNION ALL` + keep-first `Deduplicate`. -/
def renderUnionDistinctDedupFlinkSql (tableA tableB keyCol orderCol selectCols : String) : String :=
  s!"SELECT {selectCols}\n" ++
  s!"FROM (\n" ++
  s!"  SELECT *, ROW_NUMBER() OVER (PARTITION BY {keyCol} ORDER BY {orderCol} ASC) AS __rn\n" ++
  s!"  FROM (\n" ++
  s!"    SELECT * FROM {tableA}\n" ++
  s!"    UNION ALL\n" ++
  s!"    SELECT * FROM {tableB}\n" ++
  s!"  )\n" ++
  s!")\n" ++
  s!"WHERE __rn = 1"

/-! ## Part 4: Streaming `OR`-Predicate Join → Parallel `UNION ALL` Equi-Joins (`stream.or-join-to-union`) -/

/-- Direct non-equi `OR` join: `k1L a = k1R b ∨ k2L a = k2R b` (forces `p=1` nested loop in Flink!). -/
def orJoinDirect {A B K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    (k1L : A → K₁) (k1R : B → K₁) (k2L : A → K₂) (k2R : B → K₂)
    (as : List A) (bs : List B) : List (A × B) :=
  as.flatMap fun a =>
    (bs.filter fun b => decide (k1L a = k1R b) || decide (k2L a = k2R b)).map (a, ·)

/-- Disjoint `UNION ALL` of two parallel hash-partitioned equi-joins:
Branch 1: `k1L a = k1R b`, Branch 2: `k2L a = k2R b ∧ k1L a ≠ k1R b`. -/
def orJoinSplitEqui {A B K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    (k1L : A → K₁) (k1R : B → K₁) (k2L : A → K₂) (k2R : B → K₂)
    (as : List A) (bs : List B) : List (A × B) :=
  let branch1 := as.flatMap fun a => (bs.filter fun b => decide (k1L a = k1R b)).map (a, ·)
  let branch2 := as.flatMap fun a =>
    (bs.filter fun b => decide (k2L a = k2R b) && !decide (k1L a = k1R b)).map (a, ·)
  branch1 ++ branch2

/-- **`orJoin_split_perm`**: splitting an `O(N²)` non-equi `OR` join into two disjoint
parallel hash-partitioned equi-joins is **unconditionally bag-equivalent (`List.Perm`)**
with zero duplicates! -/
theorem orJoin_split_perm {A B K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    (k1L : A → K₁) (k1R : B → K₁) (k2L : A → K₂) (k2R : B → K₂)
    (as : List A) (bs : List B) :
    (orJoinSplitEqui k1L k1R k2L k2R as bs).Perm (orJoinDirect k1L k1R k2L k2R as bs) := by
  unfold orJoinSplitEqui orJoinDirect
  induction as with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    let p : B → Bool := fun b => decide (k1L a = k1R b) || decide (k2L a = k2R b)
    let q : B → Bool := fun b => decide (k1L a = k1R b)
    have hpart := Sql.list_filter_split_perm p q bs
    have h1 : bs.filter (fun b => p b && q b) = bs.filter q := by
      apply List.filter_congr; intro b _
      simp only [p, q]
      cases decide (k1L a = k1R b) <;> simp
    have h2 : bs.filter (fun b => p b && !q b) =
        bs.filter (fun b => decide (k2L a = k2R b) && !decide (k1L a = k1R b)) := by
      apply List.filter_congr; intro b _
      simp only [p, q]
      cases decide (k1L a = k1R b) <;> simp
    rw [h1, h2] at hpart
    have hmap := hpart.map (a, ·)
    rw [List.map_append] at hmap
    -- Reorder `(A1 ++ R1) ++ (A2 ++ R2)` ~ `(A1 ++ A2) ++ (R1 ++ R2)`
    let A1 := (bs.filter q).map (a, ·)
    let A2 := (bs.filter fun b => decide (k2L a = k2R b) && !decide (k1L a = k1R b)).map (a, ·)
    let R1 := rest.flatMap fun x => (bs.filter fun b => decide (k1L x = k1R b)).map (x, ·)
    let R2 := rest.flatMap fun x =>
      (bs.filter fun b => decide (k2L x = k2R b) && !decide (k1L x = k1R b)).map (x, ·)
    have hswap : ((A1 ++ R1) ++ (A2 ++ R2)).Perm ((A1 ++ A2) ++ (R1 ++ R2)) := by
      simp only [List.append_assoc]
      apply List.Perm.append_left A1
      rw [← List.append_assoc R1 A2 R2, ← List.append_assoc A2 R1 R2]
      exact List.Perm.append_right R2 List.perm_append_comm
    exact List.Perm.trans hswap (List.Perm.append hmap ih)

/-- Render Flink SQL rewriting an `OR` join into two parallel hash-partitioned equi-joins. -/
def renderOrJoinSplitFlinkSql (leftTable rightTable k1L k1R k2L k2R selectCols : String) : String :=
  s!"SELECT {selectCols}\n" ++
  s!"FROM {leftTable} AS l JOIN {rightTable} AS r ON l.{k1L} = r.{k1R}\n" ++
  s!"UNION ALL\n" ++
  s!"SELECT {selectCols}\n" ++
  s!"FROM {leftTable} AS l JOIN {rightTable} AS r ON l.{k2L} = r.{k2R}\n" ++
  s!"WHERE l.{k1L} <> r.{k1R} OR l.{k1L} IS NULL OR r.{k1R} IS NULL"

/-! ## Part 5: Versioned Temporal Join Future-Insert Stability (`stream.temporal-versioned-join`) -/

/-- A versioned dimension record `(key, val, validFromTs)`. -/
structure VersionedRow (K V : Type) where
  key : K
  val : V
  ts : Nat
  deriving Repr, BEq, DecidableEq

/-- Look up the latest version of `k` with `r.ts ≤ eventTs` from history `hist`. -/
def temporalLookupAt {K V : Type} [DecidableEq K] (k : K) (eventTs : Nat)
    (hist : List (VersionedRow K V)) : Option (VersionedRow K V) :=
  (hist.filter fun r => decide (r.key = k) && decide (r.ts ≤ eventTs)).foldl
    (fun acc r => match acc with
      | none => some r
      | some best => if best.ts ≤ r.ts then some r else some best)
    none

/-- **`temporalVersion_stable_under_future`**: appending any future dimension updates
(`∀ r ∈ future, r.ts > eventTs`) NEVER changes `temporalLookupAt k eventTs` — proving
zero retroactive retractions on historical fact rows! -/
theorem temporalVersion_stable_under_future {K V : Type} [DecidableEq K]
    (k : K) (eventTs : Nat) (hist future : List (VersionedRow K V))
    (hfut : ∀ r ∈ future, eventTs < r.ts) :
    temporalLookupAt k eventTs (hist ++ future) = temporalLookupAt k eventTs hist := by
  unfold temporalLookupAt
  rw [List.filter_append]
  have hempty : future.filter (fun r => decide (r.key = k) && decide (r.ts ≤ eventTs)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    have hgt : eventTs < r.ts := hfut r hr
    have hnot : ¬ r.ts ≤ eventTs := Nat.not_le.mpr hgt
    simp [hnot]
  rw [hempty, List.append_nil]

end CypherLean.Materialize
