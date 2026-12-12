import CypherLean.Distributed.PhysPlan
import CypherLean.Distributed.StreamExec
import CypherLean.Distributed.Storage
import CypherLean.Distributed.BTree
import CypherLean.Distributed.GinIndex
import CypherLean.Distributed.RoaringGin
import CypherLean.Distributed.ColumnarStrip

/-!
# End-to-End Multi-Layout Storage, Query Equivalence, and Crash-Consistency Proofs

Pure Lean 4 (no Mathlib, zero `sorry`, zero warnings, zero custom axioms) formal
verification composing all distributed storage, indexing, and streaming layers:

1. **Label-Ordered Dense DocID + Roaring-Bitmap GIN + Hot Columnar Strip Query Equivalence**:
   - `HotStrip`, `LabelSorted`, `RoaringIdxValid`, `filterStripByRoaring`.
   - `roaringAnd_valid` (closure of `RoaringValid` under 64-bit Roaring intersection).
   - `q1_roaring_strip_exact`: Roaring `AND` + `pnum1 > 100` + `.take 10` equals full relational scan.
   - `q3_roaring_antijoin_exact`: Roaring `AND-NOT` + `pnum1 > 100 ∧ pnum3 < 1500` + `.take 10` equals
     full relational anti-join scan.
   - `q4_roaring_disjunction_exact`: Roaring `OR` over conjunctive branches + Q4 predicate +
     `(·.drop 5 |>.take 10)` equals full relational Q4 scan.
   - `filterStripByRoaring_labelSorted`: filtered hot strip slices preserve `LabelSorted`.

2. **End-to-End Codec + CoW On-Disk Durability + Crash-Recovery Composition**:
   - `DurableMultiLayout`: bundles a committed CoW B+Tree (`PageStore`, `rootPid`, `height`),
     a Roaring-Bitmap GIN entry (`RoaringBitmap`), a Hot Columnar Strip (`List HotProductRow`),
     and a `Manifest`.
   - `multiLayout_disk_roundtrip`: exact checksum-verified byte codec round-trip across
     `BNode`, `RoaringBitmap`, `HotStrip`, `Manifest`, and GIN `PostingList`.
   - `end_to_end_reliable_storage` & `multiLayout_crash_safe_end_to_end`: unified theorem
     composing `btree_cow_crash_safe`, `crash_before_cas_atomic`, and `recovery_exact_equiv`.
-/

namespace CypherLean.Distributed

/-! ## 1. Roaring Validity Preservation under Intersection -/

private theorem u16Intersect_subset_left (xs ys : List UInt16) (z : UInt16)
    (hz : z ∈ u16Intersect xs ys) : z ∈ xs := by
  match xs, ys with
  | [], _ => simp [u16Intersect] at hz
  | _ :: _, [] => simp [u16Intersect] at hz
  | x :: xs, y :: ys =>
    unfold u16Intersect at hz
    split at hz
    · exact List.mem_cons_of_mem x (u16Intersect_subset_left xs (y :: ys) z hz)
    · split at hz
      · exact u16Intersect_subset_left (x :: xs) ys z hz
      · rcases List.mem_cons.mp hz with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (u16Intersect_subset_left xs ys z hrest)
termination_by xs.length + ys.length

private theorem u16Intersect_sorted (xs ys : List UInt16)
    (hxs : U16Sorted xs) (hys : U16Sorted ys) :
    U16Sorted (u16Intersect xs ys) := by
  match xs, ys with
  | [], _ => simp [u16Intersect, U16Sorted]
  | _ :: _, [] => simp [u16Intersect, U16Sorted]
  | x :: xs, y :: ys =>
    have hxs' := hxs
    have hys' := hys
    rcases List.pairwise_cons.mp hxs with ⟨hHeadX, hTailX⟩
    rcases List.pairwise_cons.mp hys with ⟨_, hTailY⟩
    unfold u16Intersect
    split
    · exact u16Intersect_sorted xs (y :: ys) hTailX hys'
    · split
      · exact u16Intersect_sorted (x :: xs) ys hxs' hTailY
      · rw [U16Sorted, List.pairwise_cons]
        refine ⟨?_, u16Intersect_sorted xs ys hTailX hTailY⟩
        intro z hz
        exact hHeadX z (u16Intersect_subset_left xs ys z hz)
termination_by xs.length + ys.length

private theorem chunkAnd_valid (a b : RoaringChunk)
    (ha : RoaringChunkValid a) (hb : RoaringChunkValid b) :
    RoaringChunkValid (chunkAnd a b) := by
  cases a with
  | array xs =>
    cases b with
    | array ys =>
      exact u16Intersect_sorted xs ys ha hb
    | bitset wb =>
      exact List.Pairwise.filter _ ha
  | bitset wa =>
    cases b with
    | array ys =>
      exact List.Pairwise.filter _ hb
    | bitset wb =>
      simp [chunkAnd, RoaringChunkValid, bitsetAnd]

private theorem chunksAnd_subset_left_keys
    (a b : List (UInt32 × RoaringChunk)) (p : UInt32 × RoaringChunk)
    (hp : p ∈ chunksAnd a b) :
    ∃ c1, (p.1, c1) ∈ a := by
  match a, b with
  | [], _ => simp [chunksAnd] at hp
  | _ :: _, [] => simp [chunksAnd] at hp
  | (k1, c1) :: r1, (k2, c2) :: r2 =>
    unfold chunksAnd at hp
    split at hp
    · rcases chunksAnd_subset_left_keys r1 ((k2, c2) :: r2) p hp with ⟨c, hc⟩
      exact ⟨c, List.mem_cons_of_mem _ hc⟩
    · split at hp
      · exact chunksAnd_subset_left_keys ((k1, c1) :: r1) r2 p hp
      · rcases List.mem_cons.mp hp with rfl | hrest
        · exact ⟨c1, List.mem_cons_self⟩
        · rcases chunksAnd_subset_left_keys r1 r2 p hrest with ⟨c, hc⟩
          exact ⟨c, List.mem_cons_of_mem _ hc⟩
termination_by a.length + b.length

private theorem chunksAnd_pairwise (a b : List (UInt32 × RoaringChunk))
    (ha : List.Pairwise (fun p q => p.1 < q.1) a)
    (hb : List.Pairwise (fun p q => p.1 < q.1) b) :
    List.Pairwise (fun p q => p.1 < q.1) (chunksAnd a b) := by
  match a, b with
  | [], _ => simp [chunksAnd]
  | _ :: _, [] => simp [chunksAnd]
  | (k1, c1) :: r1, (k2, c2) :: r2 =>
    have ha' := ha
    have hb' := hb
    rcases List.pairwise_cons.mp ha with ⟨hHeadA, hTailA⟩
    rcases List.pairwise_cons.mp hb with ⟨_, hTailB⟩
    unfold chunksAnd
    split
    · exact chunksAnd_pairwise r1 ((k2, c2) :: r2) hTailA hb'
    · split
      · exact chunksAnd_pairwise ((k1, c1) :: r1) r2 ha' hTailB
      · rw [List.pairwise_cons]
        refine ⟨?_, chunksAnd_pairwise r1 r2 hTailA hTailB⟩
        intro q hq
        rcases chunksAnd_subset_left_keys r1 r2 q hq with ⟨c, hc⟩
        exact hHeadA (q.1, c) hc
termination_by a.length + b.length

private theorem chunksAnd_chunksValid (a b : List (UInt32 × RoaringChunk))
    (ha : ∀ p ∈ a, RoaringChunkValid p.2)
    (hb : ∀ p ∈ b, RoaringChunkValid p.2) :
    ∀ p ∈ chunksAnd a b, RoaringChunkValid p.2 := by
  match a, b with
  | [], _ => intro p hp; simp [chunksAnd] at hp
  | _ :: _, [] => intro p hp; simp [chunksAnd] at hp
  | (k1, c1) :: r1, (k2, c2) :: r2 =>
    have hc1 : RoaringChunkValid c1 := ha (k1, c1) List.mem_cons_self
    have hc2 : RoaringChunkValid c2 := hb (k2, c2) List.mem_cons_self
    have hr1 : ∀ p ∈ r1, RoaringChunkValid p.2 := fun p hp => ha p (List.mem_cons_of_mem _ hp)
    have hr2 : ∀ p ∈ r2, RoaringChunkValid p.2 := fun p hp => hb p (List.mem_cons_of_mem _ hp)
    intro p hp
    unfold chunksAnd at hp
    split at hp
    · exact chunksAnd_chunksValid r1 ((k2, c2) :: r2) hr1 hb p hp
    · split at hp
      · exact chunksAnd_chunksValid ((k1, c1) :: r1) r2 ha hr2 p hp
      · rcases List.mem_cons.mp hp with rfl | hrest
        · exact chunkAnd_valid c1 c2 hc1 hc2
        · exact chunksAnd_chunksValid r1 r2 hr1 hr2 p hrest
termination_by a.length + b.length

/-- `RoaringValid` is closed under 64-bit Roaring Bitmap intersection (`roaringAnd`). -/
theorem roaringAnd_valid (a b : RoaringBitmap)
    (ha : RoaringValid a) (hb : RoaringValid b) :
    RoaringValid (roaringAnd a b) :=
  ⟨chunksAnd_pairwise a.chunks b.chunks ha.1 hb.1,
   chunksAnd_chunksValid a.chunks b.chunks ha.2 hb.2⟩

/-! ## 2. Label-Ordered Dense DocID + Roaring-Bitmap GIN + Hot Columnar Strip -/

/-- A vertically-partitioned hot narrow product strip. -/
abbrev HotStrip := List HotProductRow

/-- Structural invariant: rows in a `HotStrip` are ordered by `HotProductRow.ltByLabel`. -/
def LabelSorted (strip : HotStrip) : Prop :=
  List.Pairwise (fun a b => HotProductRow.ltByLabel a b = true) strip

/-- Validity invariant linking a dense-DocID `HotStrip` (where `docId = i < strip.length`)
    to its Roaring-Bitmap inverted indices `typesRb` and `featsRb` and ground-truth
    relational predicates `hasType` and `hasFeat`. -/
structure RoaringIdxValid
    (strip : HotStrip)
    (typesRb featsRb : Int → RoaringBitmap)
    (hasType hasFeat : Int → Int → Bool) : Prop where
  typesValid : ∀ t, RoaringValid (typesRb t)
  typesExact : ∀ t i, i < strip.length →
    (roaringMem (typesRb t) i = true ↔ hasType (strip[i]!).nr t = true)
  featsValid : ∀ f, RoaringValid (featsRb f)
  featsExact : ∀ f i, i < strip.length →
    (roaringMem (featsRb f) i = true ↔ hasFeat (strip[i]!).nr f = true)

private theorem bool_eq_of_iff' {a b : Bool} (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

theorem RoaringIdxValid.typesMem_eq
    {strip : HotStrip} {typesRb featsRb : Int → RoaringBitmap}
    {hasType hasFeat : Int → Int → Bool}
    (hIdx : RoaringIdxValid strip typesRb featsRb hasType hasFeat)
    (t : Int) (i : Nat) (hi : i < strip.length) :
    roaringMem (typesRb t) i = hasType (strip[i]!).nr t :=
  bool_eq_of_iff' (hIdx.typesExact t i hi)

theorem RoaringIdxValid.featsMem_eq
    {strip : HotStrip} {typesRb featsRb : Int → RoaringBitmap}
    {hasType hasFeat : Int → Int → Bool}
    (hIdx : RoaringIdxValid strip typesRb featsRb hasType hasFeat)
    (f : Int) (i : Nat) (hi : i < strip.length) :
    roaringMem (featsRb f) i = hasFeat (strip[i]!).nr f :=
  bool_eq_of_iff' (hIdx.featsExact f i hi)

/-- Numeric predicate `o > bound` on an optional `Int` column (`none` evaluates to `false`). -/
def pnumGt (o : Option Int) (bound : Int) : Bool :=
  match o with
  | some v => decide (v > bound)
  | none => false

/-- Numeric predicate `o < bound` on an optional `Int` column (`none` evaluates to `false`). -/
def pnumLt (o : Option Int) (bound : Int) : Bool :=
  match o with
  | some v => decide (v < bound)
  | none => false

/-- Single-pass dense-DocID filter over a `HotStrip` starting at index `idx`:
    keeps row `idx` iff `roaringMem rb idx && rowPred row`. -/
def filterStripByRoaringAux (rb : RoaringBitmap) (rowPred : HotProductRow → Bool) (idx : Nat) :
    HotStrip → List HotProductRow
  | [] => []
  | row :: rest =>
    if roaringMem rb idx && rowPred row then
      row :: filterStripByRoaringAux rb rowPred (idx + 1) rest
    else
      filterStripByRoaringAux rb rowPred (idx + 1) rest

/-- Filter a label-sorted `HotStrip` using a 64-bit `RoaringBitmap` over dense DocIDs
    `0, 1, ..., strip.length - 1` combined with an inline hot-column row predicate. -/
def filterStripByRoaring (strip : HotStrip) (rb : RoaringBitmap)
    (rowPred : HotProductRow → Bool) : List HotProductRow :=
  filterStripByRoaringAux rb rowPred 0 strip

private theorem filterStripByRoaringAux_eq_filter
    (rb : RoaringBitmap) (rowPred relPred : HotProductRow → Bool)
    (offset : Nat) (rows : HotStrip)
    (heq : ∀ i, i < rows.length →
      (roaringMem rb (offset + i) && rowPred rows[i]!) = relPred rows[i]!) :
    filterStripByRoaringAux rb rowPred offset rows = rows.filter relPred := by
  induction rows generalizing offset with
  | nil => rfl
  | cons r rs ih =>
    have h0 := heq 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem!_cons_zero] at h0
    simp only [filterStripByRoaringAux, List.filter_cons, h0]
    have htail : ∀ i, i < rs.length →
        (roaringMem rb (offset + 1 + i) && rowPred rs[i]!) = relPred rs[i]! := by
      intro i hi
      have h := heq (i + 1) (Nat.succ_lt_succ hi)
      have hidx : offset + (i + 1) = offset + 1 + i := by omega
      rw [hidx] at h
      simpa using h
    rw [ih (offset + 1) htail]

/-- General equivalence theorem: if `roaringMem rb i && rowPred strip[i]!` agrees with
    `relPred strip[i]!` for every dense DocID `i < strip.length`, then `filterStripByRoaring`
    produces the **exact same list** (preserving label order) as `strip.filter relPred`. -/
theorem filterStripByRoaring_eq_filter
    (strip : HotStrip) (rb : RoaringBitmap)
    (rowPred relPred : HotProductRow → Bool)
    (heq : ∀ i, i < strip.length →
      (roaringMem rb i && rowPred strip[i]!) = relPred strip[i]!) :
    filterStripByRoaring strip rb rowPred = strip.filter relPred := by
  unfold filterStripByRoaring
  apply filterStripByRoaringAux_eq_filter
  intro i hi
  simpa only [Nat.zero_add] using heq i hi

private theorem labelSorted_take (rows : HotStrip) (n : Nat) (hs : LabelSorted rows) :
    LabelSorted (rows.take n) := by
  induction rows generalizing n with
  | nil => simp [LabelSorted]
  | cons r rs ih =>
    cases n with
    | zero => simp [LabelSorted]
    | succ m =>
      rcases List.pairwise_cons.mp hs with ⟨hHead, hTail⟩
      rw [List.take_succ_cons, LabelSorted, List.pairwise_cons]
      exact ⟨fun q hq => hHead q (List.mem_of_mem_take hq), ih m hTail⟩

private theorem labelSorted_drop (rows : HotStrip) (n : Nat) (hs : LabelSorted rows) :
    LabelSorted (rows.drop n) := by
  induction rows generalizing n with
  | nil => simp [LabelSorted]
  | cons r rs ih =>
    cases n with
    | zero => exact hs
    | succ m =>
      rcases List.pairwise_cons.mp hs with ⟨_, hTail⟩
      rw [List.drop_succ_cons]
      exact ih m hTail

/-- Any `filterStripByRoaring` result (and any `.drop` / `.take` slice of it) preserves
    `LabelSorted`, justifying zero-sort Top-K early termination. -/
theorem filterStripByRoaring_labelSorted
    (strip : HotStrip) (rb : RoaringBitmap)
    (rowPred relPred : HotProductRow → Bool) (skip limit : Nat)
    (hSorted : LabelSorted strip)
    (heq : ∀ i, i < strip.length →
      (roaringMem rb i && rowPred strip[i]!) = relPred strip[i]!) :
    LabelSorted (((filterStripByRoaring strip rb rowPred).drop skip).take limit) := by
  rw [filterStripByRoaring_eq_filter strip rb rowPred relPred heq]
  exact labelSorted_take _ limit (labelSorted_drop _ skip (List.Pairwise.filter _ hSorted))

/-! ### Query 1, Query 3, and Query 4 Exact Equivalence Theorems -/

/-- **BSBM Q1 Exact Equivalence**:
    Filtering a label-sorted `HotStrip` with the 64-bit Roaring-Bitmap intersection
    `roaringAnd (roaringAnd (typesRb pt) (featsRb pf1)) (featsRb pf2)` and `pnum1 > 100`
    and taking `.take 10` produces the **exact same list** as scanning all rows of `strip`
    with the relational predicate `hasType row.nr pt ∧ hasFeat row.nr pf1 ∧ hasFeat row.nr pf2 ∧ pnum1 > 100`
    and taking `.take 10`. -/
theorem q1_roaring_strip_exact
    (strip : HotStrip)
    (typesRb featsRb : Int → RoaringBitmap)
    (hasType hasFeat : Int → Int → Bool)
    (pt pf1 pf2 : Int)
    (_hSorted : LabelSorted strip)
    (hIdx : RoaringIdxValid strip typesRb featsRb hasType hasFeat) :
    (filterStripByRoaring strip
      (roaringAnd (roaringAnd (typesRb pt) (featsRb pf1)) (featsRb pf2))
      (fun r => pnumGt r.pnum1 100)).take 10 =
    (strip.filter
      (fun r => hasType r.nr pt && hasFeat r.nr pf1 && hasFeat r.nr pf2 && pnumGt r.pnum1 100)).take 10 := by
  congr 1
  apply filterStripByRoaring_eq_filter
  intro i hi
  have hv1 := hIdx.typesValid pt
  have hv2 := hIdx.featsValid pf1
  have hv3 := hIdx.featsValid pf2
  have hv12 := roaringAnd_valid _ _ hv1 hv2
  rw [roaringAnd_mem _ _ i hv12 hv3, roaringAnd_mem _ _ i hv1 hv2,
      hIdx.typesMem_eq pt i hi, hIdx.featsMem_eq pf1 i hi, hIdx.featsMem_eq pf2 i hi]

/-- **BSBM Q3 Anti-Join Exact Equivalence**:
    Filtering `HotStrip` with the 64-bit Roaring-Bitmap difference
    `roaringAndNot (roaringAnd (typesRb pt) (featsRb pf1)) (featsRb pf2)` and
    `pnum1 > 100 ∧ pnum3 < 1500` and taking `.take 10` produces the **exact same list**
    as scanning all rows of `strip` with the relational anti-join predicate
    `hasType ∧ hasFeat pf1 ∧ ¬hasFeat pf2 ∧ pnum1 > 100 ∧ pnum3 < 1500`. -/
theorem q3_roaring_antijoin_exact
    (strip : HotStrip)
    (typesRb featsRb : Int → RoaringBitmap)
    (hasType hasFeat : Int → Int → Bool)
    (pt pf1 pf2 : Int)
    (_hSorted : LabelSorted strip)
    (hIdx : RoaringIdxValid strip typesRb featsRb hasType hasFeat) :
    (filterStripByRoaring strip
      (roaringAndNot (roaringAnd (typesRb pt) (featsRb pf1)) (featsRb pf2))
      (fun r => pnumGt r.pnum1 100 && pnumLt r.pnum3 1500)).take 10 =
    (strip.filter
      (fun r => hasType r.nr pt && hasFeat r.nr pf1 && !hasFeat r.nr pf2 &&
                pnumGt r.pnum1 100 && pnumLt r.pnum3 1500)).take 10 := by
  congr 1
  apply filterStripByRoaring_eq_filter
  intro i hi
  have hv1 := hIdx.typesValid pt
  have hv2 := hIdx.featsValid pf1
  have hv3 := hIdx.featsValid pf2
  have hv12 := roaringAnd_valid _ _ hv1 hv2
  rw [roaringAndNot_mem _ _ i hv12 hv3, roaringAnd_mem _ _ i hv1 hv2,
      hIdx.typesMem_eq pt i hi, hIdx.featsMem_eq pf1 i hi, hIdx.featsMem_eq pf2 i hi]
  simp only [Bool.and_assoc]

/-- **BSBM Q4 Disjunction Exact Equivalence**:
    Filtering `HotStrip` using the 64-bit Roaring-Bitmap union
    `roaringOr (roaringAnd base (featsRb pf2)) (roaringAnd base (featsRb pf3))`
    (where `base = roaringAnd (typesRb pt) (featsRb pf1)`) combined with the exact Q4
    disjunctive branch predicate and taking `(·.drop 5 |>.take 10)` produces the
    **exact same list** as the full relational Q4 scan. -/
theorem q4_roaring_disjunction_exact
    (strip : HotStrip)
    (typesRb featsRb : Int → RoaringBitmap)
    (hasType hasFeat : Int → Int → Bool)
    (pt pf1 pf2 pf3 : Int) (bound1 bound2 : Int)
    (_hSorted : LabelSorted strip)
    (hIdx : RoaringIdxValid strip typesRb featsRb hasType hasFeat) :
    let base := roaringAnd (typesRb pt) (featsRb pf1)
    let candRb := roaringOr (roaringAnd base (featsRb pf2)) (roaringAnd base (featsRb pf3))
    let q4BranchPred := fun (r : HotProductRow) =>
      (hasFeat r.nr pf2 && pnumGt r.pnum1 bound1) ||
      (hasFeat r.nr pf3 && pnumGt r.pnum2 bound2)
    let q4RelPred := fun (r : HotProductRow) =>
      (hasType r.nr pt && hasFeat r.nr pf1 && hasFeat r.nr pf2 && pnumGt r.pnum1 bound1) ||
      (hasType r.nr pt && hasFeat r.nr pf1 && hasFeat r.nr pf3 && pnumGt r.pnum2 bound2)
    ((filterStripByRoaring strip candRb q4BranchPred).drop 5).take 10 =
    ((strip.filter q4RelPred).drop 5).take 10 := by
  dsimp only
  congr 2
  apply filterStripByRoaring_eq_filter
  intro i hi
  have hvT := hIdx.typesValid pt
  have hv1 := hIdx.featsValid pf1
  have hv2 := hIdx.featsValid pf2
  have hv3 := hIdx.featsValid pf3
  have hvBase := roaringAnd_valid _ _ hvT hv1
  have hvL := roaringAnd_valid _ _ hvBase hv2
  have hvR := roaringAnd_valid _ _ hvBase hv3
  rw [roaringOr_mem _ _ i hvL hvR,
      roaringAnd_mem _ _ i hvBase hv2,
      roaringAnd_mem _ _ i hvBase hv3,
      roaringAnd_mem _ _ i hvT hv1,
      hIdx.typesMem_eq pt i hi,
      hIdx.featsMem_eq pf1 i hi,
      hIdx.featsMem_eq pf2 i hi,
      hIdx.featsMem_eq pf3 i hi]
  cases hasType (strip[i]!).nr pt <;>
    cases hasFeat (strip[i]!).nr pf1 <;>
    cases hasFeat (strip[i]!).nr pf2 <;>
    cases hasFeat (strip[i]!).nr pf3 <;>
    cases pnumGt (strip[i]!).pnum1 bound1 <;>
    cases pnumGt (strip[i]!).pnum2 bound2 <;>
    rfl

/-! ## 3. End-to-End Codec + CoW On-Disk Durability + Crash-Recovery Composition -/

/-- Bundles all multi-layout storage artifacts of a committed durable snapshot:
    - a Copy-on-Write B+Tree (`pageStore`, `rootPid`, `height`),
    - a Roaring-Bitmap GIN entry (`roaringGin`),
    - a vertically-partitioned Hot Columnar Strip (`hotStrip`),
    - and a CoW object-store `Manifest`. -/
structure DurableMultiLayout where
  pageStore : PageStore
  rootPid : Nat
  height : Nat
  roaringGin : RoaringBitmap
  hotStrip : List HotProductRow
  manifest : Manifest
  deriving Repr, DecidableEq

/-- **End-to-End Multi-Layout Codec Round-Trip**:
    Serializing every on-disk storage component (`BNode`, `RoaringBitmap`, `HotStrip`,
    `Manifest`, and delta-encoded GIN `PostingList`) to framed/checksummed `ByteArray`s
    and decoding them back recovers the **exact** in-memory structures with zero data loss. -/
theorem multiLayout_disk_roundtrip
    (layout : DurableMultiLayout) (rootNode : BNode) (postings : PostingList) :
    decodeBNode (encodeBNode rootNode) = .ok rootNode ∧
    decodeRoaring (encodeRoaring layout.roaringGin) = .ok layout.roaringGin ∧
    decodeHotStrip (encodeHotStrip layout.hotStrip) = .ok layout.hotStrip ∧
    decodeManifest (encodeManifest layout.manifest) = .ok layout.manifest ∧
    decodePostingList (encodePostingList postings) = .ok postings :=
  ⟨decodeBNode_encodeBNode rootNode,
   decodeRoaring_encodeRoaring layout.roaringGin,
   decodeHotStrip_encodeHotStrip layout.hotStrip,
   decodeManifest_encodeManifest layout.manifest,
   decodePostingList_encodePostingList postings⟩

/-- **Unified End-to-End Reliable Storage & Streaming Recovery Theorem**:
    Composes all three durability and fault-tolerance guarantees into a single theorem:
    1. **CoW B+Tree Crash-Safety** (`btree_cow_crash_safe`): appending uncommitted CoW pages
       before updating the superblock root cannot alter any lookup on `layout.rootPid`.
    2. **CoW Object/Manifest Crash Atomicity** (`crash_before_cas_atomic`): any prefix of
       immutable shard writes before atomic `casRoot` leaves `readCommitted` identical.
    3. **Flink ABS Streaming Exactly-Once Recovery** (`recovery_exact_equiv`): after
       arbitrary checkpoints, crashes, and replays from `sourceOffset`, once drained at the
       end of the source log, the materialized view Z-set `exec.mvState` is bit-for-bit
       identical to the crash-free `filteredZSet`. -/
theorem end_to_end_reliable_storage
    -- 1. CoW B+Tree inputs
    (layout : DurableMultiLayout) (newPages : PageStore)
    (es : List (Int × ByteArray))
    (hBTreeValid : ValidBTree layout.pageStore layout.height layout.rootPid es)
    -- 2. CoW Object Store / Manifest inputs
    (store store' : ObjStore) (uncommittedOps : List CommitOp)
    (hRunOps : runCommitOps store uncommittedOps = some store')
    (hNoCas : ∀ op ∈ uncommittedOps, ∃ k seg, op = .putShard k seg ∧ k ≠ store.manifestKey ∧
      (∀ mb m, store.objects store.manifestKey = some mb → decodeManifest mb = .ok m →
        k ∉ m.shardKeys))
    -- 3. Flink ABS Streaming Recovery inputs
    {R : Type} [DecidableEq R] (f : R → Bool)
    (log : List (R × Int)) (exec : ExecState R)
    (hReach : ExecStar f (ExecState.init log) exec)
    (hDrained : exec.inFlight = [])
    (hEnd : exec.nextOffset = exec.sourceLog.length) :
    (∀ k, btreeLookup (layout.pageStore ++ newPages) layout.height layout.rootPid k =
          btreeLookup layout.pageStore layout.height layout.rootPid k) ∧
    readCommitted store' = readCommitted store ∧
    exec.mvState = filteredZSet f log :=
  ⟨fun k => btree_cow_crash_safe layout.pageStore newPages layout.height layout.rootPid es hBTreeValid k,
   crash_before_cas_atomic store store' uncommittedOps hRunOps hNoCas,
   recovery_exact_equiv hReach hDrained hEnd⟩

/-- End-to-end crash-safety theorem for `DurableMultiLayout`, combining
    `end_to_end_reliable_storage` with distributed local filter equivalence
    (`gather_localFilter_eq`) across `P` shards. -/
theorem multiLayout_crash_safe_end_to_end
    (layout : DurableMultiLayout) (newPages : PageStore)
    (es : List (Int × ByteArray))
    (hBTreeValid : ValidBTree layout.pageStore layout.height layout.rootPid es)
    (store store' : ObjStore) (uncommittedOps : List CommitOp)
    (hRunOps : runCommitOps store uncommittedOps = some store')
    (hNoCas : ∀ op ∈ uncommittedOps, ∃ k seg, op = .putShard k seg ∧ k ≠ store.manifestKey ∧
      (∀ mb m, store.objects store.manifestKey = some mb → decodeManifest mb = .ok m →
        k ∉ m.shardKeys))
    {R : Type} [DecidableEq R] (f : R → Bool)
    (log : List (R × Int)) (exec : ExecState R)
    (hReach : ExecStar f (ExecState.init log) exec)
    (hDrained : exec.inFlight = [])
    (hEnd : exec.nextOffset = exec.sourceLog.length)
    {α : Type} {P : Nat} (pred : Row α → Bool) (shards : DistRows α P) :
    (∀ k, btreeLookup (layout.pageStore ++ newPages) layout.height layout.rootPid k =
          btreeLookup layout.pageStore layout.height layout.rootPid k) ∧
    readCommitted store' = readCommitted store ∧
    exec.mvState = filteredZSet f log ∧
    gather (fun p => (shards p).filter pred) = (gather shards).filter pred := by
  rcases end_to_end_reliable_storage layout newPages es hBTreeValid
      store store' uncommittedOps hRunOps hNoCas f log exec hReach hDrained hEnd with
    ⟨hBTree, hObj, hStream⟩
  exact ⟨hBTree, hObj, hStream, gather_localFilter_eq pred shards⟩

/-! ## Section 3: Verified LSM L0 Delta Run + Base CoW B+Tree -/

/-- An immutable LSM run stored as an on-disk CoW B+Tree (`PageStore`, `height`, `rootPid`). -/
structure LsmRun where
  ps : PageStore
  height : Nat
  rootPid : Nat

/-- Lookup key `k` across a stack of immutable LSM B+Tree runs (newest L0 first, down to base). -/
def lsmLookup : List LsmRun → Int → Option ByteArray
  | [], _ => none
  | run :: rest, k =>
    match btreeLookup run.ps run.height run.rootPid k with
    | some v => some v
    | none => lsmLookup rest k

/-- **LSM L0 Flush Soundness**: flushing a valid sorted CDC delta batch `deltaEs` as a new
    immutable L0 CoW B+Tree run on top of `base` serves every updated key from `deltaEs` and
    falls back to `base` for untouched keys. -/
theorem lsmLookup_flush_sound (l0 : LsmRun) (rest : List LsmRun)
    (deltaEs : List (Int × ByteArray))
    (hValid : ValidBTree l0.ps l0.height l0.rootPid deltaEs) (k : Int) :
    lsmLookup (l0 :: rest) k =
      match deltaEs.lookup k with
      | some v => some v
      | none => lsmLookup rest k := by
  simp only [lsmLookup, btreeLookup_sound l0.ps l0.height l0.rootPid deltaEs hValid k]

/-- **LSM CoW Crash Safety**: appending uncommitted pages to any run before the atomic
    manifest switch leaves `lsmLookup` completely unchanged. -/
theorem lsm_cow_crash_safe (run : LsmRun) (rest : List LsmRun)
    (newPages : PageStore) (es : List (Int × ByteArray))
    (hValid : ValidBTree run.ps run.height run.rootPid es) (k : Int) :
    lsmLookup ({ run with ps := run.ps ++ newPages } :: rest) k =
      lsmLookup (run :: rest) k := by
  simp only [lsmLookup, btree_cow_crash_safe run.ps newPages run.height run.rootPid es hValid k]

end CypherLean.Distributed
