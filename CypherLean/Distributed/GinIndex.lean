import CypherLean.Distributed.Storage

/-!
# Verified Generalized Inverted Index (GIN)

Pure Lean 4 (no Mathlib, zero `sorry`) implementation and formal verification of:
1. On-disk delta-encoded GIN posting-list binary codec (`encodePostingList`,
   `decodePostingList`) with unconditional round-trip proof.
2. Fast `O(|A| + |B|)` sorted posting-list set algebra (`postInsert`, `postDelete`,
   `postIntersect`, `postUnion`, `postDiff`, `postIntersectAll`, `postUnionAll`).
3. Formal preservation of `StrictlySorted` and exact set-membership soundness proofs
   for all posting-list operations.
4. Abstract GIN index model (`GinMap`, `GinValid`) and query/update equivalence theorems
   (`ginQueryAnd_sound`, `ginQueryAndNot_sound`, `ginQueryOr_sound`,
   `ginInsertDoc_preserves_valid`).
-/

namespace CypherLean.Distributed

/-! ## 1. On-Disk GIN Posting-List Codec (Delta + Zig-Zag LEB128) -/

/-- A posting list is a list of document/product IDs (strictly sorted in valid GIN indices). -/
abbrev PostingList := List Int

/-- Delta-encode the tail of a posting list relative to the previous ID `prev`. -/
def deltaEncodeAux (prev : Int) : List Int → List Int
  | [] => []
  | x :: xs => (x - prev) :: deltaEncodeAux x xs

/-- Delta-encode a posting list: `[d_0, d_1, d_2, ...] ↦ [d_0, d_1 - d_0, d_2 - d_1, ...]`. -/
def deltaEncode : List Int → List Int
  | [] => []
  | x :: xs => x :: deltaEncodeAux x xs

/-- Reconstruct the tail of a posting list from deltas relative to `prev`. -/
def deltaDecodeAux (prev : Int) : List Int → List Int
  | [] => []
  | d :: ds =>
    let x := prev + d
    x :: deltaDecodeAux x ds

/-- Reconstruct a posting list from its delta-encoded representation. -/
def deltaDecode : List Int → List Int
  | [] => []
  | x :: ds => x :: deltaDecodeAux x ds

theorem deltaDecodeAux_deltaEncodeAux (prev : Int) (xs : List Int) :
    deltaDecodeAux prev (deltaEncodeAux prev xs) = xs := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    simp only [deltaEncodeAux, deltaDecodeAux]
    have hadd : prev + (x - prev) = x := by omega
    rw [hadd, ih x]

theorem deltaDecode_deltaEncode (ids : List Int) :
    deltaDecode (deltaEncode ids) = ids := by
  cases ids with
  | nil => rfl
  | cons x xs =>
    simp only [deltaEncode, deltaDecode, deltaDecodeAux_deltaEncodeAux]

/-- Encode a posting list into a compact `ByteArray` using delta encoding + zig-zag LEB128. -/
def encodePostingList (ids : PostingList) : ByteArray :=
  bytesToByteArray (encodeList encodeInt (deltaEncode ids))

/-- Decode a posting list from its compact `ByteArray` representation. -/
def decodePostingList (b : ByteArray) : Except String PostingList := do
  let (deltas, trailing) ← decodeList decodeInt b.data.toList
  if trailing.isEmpty then
    .ok (deltaDecode deltas)
  else
    .error "trailing bytes in posting list"

/-- Exact round-trip soundness of the on-disk GIN posting-list codec for all `List Int`. -/
theorem decodePostingList_encodePostingList (ids : PostingList) :
    decodePostingList (encodePostingList ids) = .ok ids := by
  simp only [decodePostingList, encodePostingList, byteArray_data_toList_bytesToByteArray]
  have h := decodeList_encodeList encodeInt decodeInt decodeInt_encodeInt (deltaEncode ids) []
  rw [List.append_nil] at h
  rw [h]
  simp [bind, Except.bind, deltaDecode_deltaEncode]

/-! ## 2. Sorted Posting-List Set Algebra -/

/-- A posting list is strictly sorted when its elements are pairwise strictly increasing. -/
def StrictlySorted (xs : List Int) : Prop :=
  List.Pairwise (· < ·) xs

/-- Sorted, deduplicated insertion into a posting list. -/
def postInsert (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: postInsert x ys

/-- Sorted deletion from a posting list. -/
def postDelete (x : Int) : List Int → List Int
  | [] => []
  | y :: ys =>
    if x < y then y :: ys
    else if x == y then ys
    else y :: postDelete x ys

/-- `O(|xs| + |ys|)` sorted 2-way intersection (for multi-feature `AND` queries). -/
def postIntersect : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    if x < y then postIntersect xs (y :: ys)
    else if y < x then postIntersect (x :: xs) ys
    else x :: postIntersect xs ys
termination_by xs ys => xs.length + ys.length

/-- `O(|xs| + |ys|)` sorted 2-way union (for `OR` and shared-feature queries). -/
def postUnion : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: postUnion xs (y :: ys)
    else if y < x then y :: postUnion (x :: xs) ys
    else x :: postUnion xs ys
termination_by xs ys => xs.length + ys.length

/-- `O(|xs| + |ys|)` sorted set difference `xs \ ys` (for `feat1 AND NOT feat2` queries). -/
def postDiff : List Int → List Int → List Int
  | [], _ => []
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: postDiff xs (y :: ys)
    else if y < x then postDiff (x :: xs) ys
    else postDiff xs ys
termination_by xs ys => xs.length + ys.length

/-- N-way sorted intersection across a list of posting lists. -/
def postIntersectAll : List (List Int) → List Int
  | [] => []
  | xs :: xss => xss.foldl postIntersect xs

/-- N-way sorted union across a list of posting lists. -/
def postUnionAll (xss : List (List Int)) : List Int :=
  xss.foldl postUnion []

/-! ## 3. Formal Soundness Proofs -/

private theorem strictlySorted_cons {x : Int} {xs : List Int} :
    StrictlySorted (x :: xs) ↔ (∀ y ∈ xs, x < y) ∧ StrictlySorted xs :=
  List.pairwise_cons

private theorem not_mem_of_lt_head {z x : Int} {xs : List Int}
    (hs : StrictlySorted (x :: xs)) (hlt : z < x) : z ∉ x :: xs := by
  rw [strictlySorted_cons] at hs
  intro hmem
  rcases List.mem_cons.mp hmem with rfl | htail
  · omega
  · have := hs.1 z htail; omega

private theorem not_mem_tail_of_le_head {z x : Int} {xs : List Int}
    (hs : StrictlySorted (x :: xs)) (hle : z ≤ x) : z ∉ xs := by
  rw [strictlySorted_cons] at hs
  intro hmem
  have := hs.1 z hmem
  omega

/-! ### `postInsert` -/

theorem postInsert_mem (x y : Int) (xs : List Int) :
    y ∈ postInsert x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [postInsert]
  | cons a as ih =>
    simp only [postInsert]
    split
    · simp only [List.mem_cons, or_assoc]
    · split
      · rename_i _ heq
        have hxa : x = a := by simpa using heq
        subst hxa
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | h)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr h
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

theorem postInsert_sorted (x : Int) (xs : List Int) (hs : StrictlySorted xs) :
    StrictlySorted (postInsert x xs) := by
  induction xs with
  | nil =>
    simp [postInsert, StrictlySorted]
  | cons a as ih =>
    rw [strictlySorted_cons] at hs
    rcases hs with ⟨hlt, hsAs⟩
    simp only [postInsert]
    split
    · rename_i hxa
      rw [strictlySorted_cons]
      refine ⟨?_, strictlySorted_cons.mpr ⟨hlt, hsAs⟩⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyAs
      · exact hxa
      · have := hlt y hyAs; omega
    · split
      · exact strictlySorted_cons.mpr ⟨hlt, hsAs⟩
      · rename_i hnotLt hnotEq
        have hne : x ≠ a := by simpa using hnotEq
        have hax : a < x := by omega
        rw [strictlySorted_cons]
        refine ⟨?_, ih hsAs⟩
        intro y hy
        rw [postInsert_mem] at hy
        rcases hy with rfl | hyAs
        · exact hax
        · exact hlt y hyAs

/-! ### `postDelete` -/

theorem postDelete_mem (x y : Int) (xs : List Int) (hs : StrictlySorted xs) :
    y ∈ postDelete x xs ↔ y ∈ xs ∧ y ≠ x := by
  induction xs with
  | nil => simp [postDelete]
  | cons a as ih =>
    have hs' := hs
    rw [strictlySorted_cons] at hs
    rcases hs with ⟨hlt, hsAs⟩
    simp only [postDelete]
    split
    · rename_i hxa
      constructor
      · intro hy
        refine ⟨hy, ?_⟩
        intro heq
        subst heq
        exact not_mem_of_lt_head hs' hxa hy
      · intro hy
        exact hy.1
    · split
      · rename_i _ heq
        have hxa : x = a := by simpa using heq
        subst hxa
        constructor
        · intro hyAs
          refine ⟨List.mem_cons_of_mem x hyAs, ?_⟩
          have := hlt y hyAs
          omega
        · intro ⟨hy, hne⟩
          rcases List.mem_cons.mp hy with rfl | hyAs
          · exact absurd rfl hne
          · exact hyAs
      · rename_i hnotLt hnotEq
        have hne : x ≠ a := by simpa using hnotEq
        simp only [List.mem_cons, ih hsAs]
        constructor
        · rintro (rfl | ⟨hyAs, hyNe⟩)
          · exact ⟨Or.inl rfl, Ne.symm hne⟩
          · exact ⟨Or.inr hyAs, hyNe⟩
        · rintro ⟨rfl | hyAs, hyNe⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyAs, hyNe⟩

theorem postDelete_sorted (x : Int) (xs : List Int) (hs : StrictlySorted xs) :
    StrictlySorted (postDelete x xs) := by
  induction xs with
  | nil => exact hs
  | cons a as ih =>
    have hs' := hs
    rw [strictlySorted_cons] at hs
    rcases hs with ⟨hlt, hsAs⟩
    simp only [postDelete]
    split
    · exact hs'
    · split
      · exact hsAs
      · rw [strictlySorted_cons]
        refine ⟨?_, ih hsAs⟩
        intro y hy
        rw [postDelete_mem x y as hsAs] at hy
        exact hlt y hy.1

/-! ### `postIntersect` -/

theorem postIntersect_mem (xs ys : List Int) (z : Int)
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys) :
    z ∈ postIntersect xs ys ↔ z ∈ xs ∧ z ∈ ys := by
  match xs, ys with
  | [], _ => simp [postIntersect]
  | _ :: _, [] => simp [postIntersect]
  | x :: xs, y :: ys =>
    have hxs' := hxs
    have hys' := hys
    rw [strictlySorted_cons] at hxs hys
    unfold postIntersect
    split
    · rename_i hxy
      rw [postIntersect_mem xs (y :: ys) z hxs.2 hys']
      constructor
      · rintro ⟨hzxs, hzy⟩
        exact ⟨List.mem_cons_of_mem x hzxs, hzy⟩
      · rintro ⟨hzx, hzy⟩
        rcases List.mem_cons.mp hzx with rfl | hzxs
        · exact absurd hzy (not_mem_of_lt_head hys' hxy)
        · exact ⟨hzxs, hzy⟩
    · split
      · rename_i _ hyx
        rw [postIntersect_mem (x :: xs) ys z hxs' hys.2]
        constructor
        · rintro ⟨hzx, hzys⟩
          exact ⟨hzx, List.mem_cons_of_mem y hzys⟩
        · rintro ⟨hzx, hzy⟩
          rcases List.mem_cons.mp hzy with rfl | hzys
          · exact absurd hzx (not_mem_of_lt_head hxs' hyx)
          · exact ⟨hzx, hzys⟩
      · rename_i hnotLt1 hnotLt2
        have hxy : x = y := by omega
        subst hxy
        simp only [List.mem_cons]
        rw [postIntersect_mem xs ys z hxs.2 hys.2]
        constructor
        · rintro (rfl | ⟨hzxs, hzys⟩)
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · exact ⟨Or.inr hzxs, Or.inr hzys⟩
        · rintro ⟨rfl | hzxs, h | hzys⟩
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inl h
          · exact Or.inr ⟨hzxs, hzys⟩
termination_by xs.length + ys.length

theorem postIntersect_sorted (xs ys : List Int)
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys) :
    StrictlySorted (postIntersect xs ys) := by
  match xs, ys with
  | [], _ => simp [postIntersect, StrictlySorted]
  | _ :: _, [] => simp [postIntersect, StrictlySorted]
  | x :: xs, y :: ys =>
    have hxs' := hxs
    have hys' := hys
    rw [strictlySorted_cons] at hxs hys
    unfold postIntersect
    split
    · exact postIntersect_sorted xs (y :: ys) hxs.2 hys'
    · split
      · exact postIntersect_sorted (x :: xs) ys hxs' hys.2
      · rw [strictlySorted_cons]
        refine ⟨?_, postIntersect_sorted xs ys hxs.2 hys.2⟩
        intro z hz
        rw [postIntersect_mem xs ys z hxs.2 hys.2] at hz
        exact hxs.1 z hz.1
termination_by xs.length + ys.length

/-! ### `postUnion` -/

theorem postUnion_mem (xs ys : List Int) (z : Int)
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys) :
    z ∈ postUnion xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  match xs, ys with
  | [], ys => simp [postUnion]
  | x :: xs, [] => simp [postUnion]
  | x :: xs, y :: ys =>
    have hxs' := hxs
    have hys' := hys
    rw [strictlySorted_cons] at hxs hys
    unfold postUnion
    split
    · simp only [List.mem_cons]
      rw [postUnion_mem xs (y :: ys) z hxs.2 hys']
      simp only [List.mem_cons, or_assoc]
    · split
      · simp only [List.mem_cons]
        rw [postUnion_mem (x :: xs) ys z hxs' hys.2]
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | (rfl | hzxs) | hzys)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr hzxs)
          · exact Or.inr (Or.inr hzys)
        · rintro ((rfl | hzxs) | (rfl | hzys))
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inr (Or.inl (Or.inr hzxs))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hzys)
      · rename_i hnotLt1 hnotLt2
        have hxy : x = y := by omega
        subst hxy
        simp only [List.mem_cons]
        rw [postUnion_mem xs ys z hxs.2 hys.2]
        constructor
        · rintro (rfl | hzxs | hzys)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr hzxs)
          · exact Or.inr (Or.inr hzys)
        · rintro ((rfl | hzxs) | (rfl | hzys))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hzxs)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hzys)
termination_by xs.length + ys.length

theorem postUnion_sorted (xs ys : List Int)
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys) :
    StrictlySorted (postUnion xs ys) := by
  match xs, ys with
  | [], ys => simpa [postUnion] using hys
  | x :: xs, [] => simpa [postUnion] using hxs
  | x :: xs, y :: ys =>
    have hxs' := hxs
    have hys' := hys
    rw [strictlySorted_cons] at hxs hys
    unfold postUnion
    split
    · rename_i hxy
      rw [strictlySorted_cons]
      refine ⟨?_, postUnion_sorted xs (y :: ys) hxs.2 hys'⟩
      intro z hz
      rw [postUnion_mem xs (y :: ys) z hxs.2 hys'] at hz
      rcases hz with hzxs | hzy
      · exact hxs.1 z hzxs
      · rcases List.mem_cons.mp hzy with rfl | hzys
        · exact hxy
        · have := hys.1 z hzys; omega
    · split
      · rename_i _ hyx
        rw [strictlySorted_cons]
        refine ⟨?_, postUnion_sorted (x :: xs) ys hxs' hys.2⟩
        intro z hz
        rw [postUnion_mem (x :: xs) ys z hxs' hys.2] at hz
        rcases hz with hzx | hzys
        · rcases List.mem_cons.mp hzx with rfl | hzxs
          · exact hyx
          · have := hxs.1 z hzxs; omega
        · exact hys.1 z hzys
      · rename_i hnotLt1 hnotLt2
        have hxy : x = y := by omega
        subst hxy
        rw [strictlySorted_cons]
        refine ⟨?_, postUnion_sorted xs ys hxs.2 hys.2⟩
        intro z hz
        rw [postUnion_mem xs ys z hxs.2 hys.2] at hz
        rcases hz with hzxs | hzys
        · exact hxs.1 z hzxs
        · exact hys.1 z hzys
termination_by xs.length + ys.length

/-! ### `postDiff` -/

theorem postDiff_mem (xs ys : List Int) (z : Int)
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys) :
    z ∈ postDiff xs ys ↔ z ∈ xs ∧ z ∉ ys := by
  match xs, ys with
  | [], _ => simp [postDiff]
  | x :: xs, [] => simp [postDiff]
  | x :: xs, y :: ys =>
    have hxs' := hxs
    have hys' := hys
    rw [strictlySorted_cons] at hxs hys
    unfold postDiff
    split
    · rename_i hxy
      rw [List.mem_cons, List.mem_cons]
      rw [postDiff_mem xs (y :: ys) z hxs.2 hys']
      constructor
      · rintro (rfl | ⟨hzxs, hzy⟩)
        · exact ⟨Or.inl rfl, not_mem_of_lt_head hys' hxy⟩
        · exact ⟨Or.inr hzxs, hzy⟩
      · rintro ⟨rfl | hzxs, hzy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzxs, hzy⟩
    · split
      · rename_i _ hyx
        rw [postDiff_mem (x :: xs) ys z hxs' hys.2]
        constructor
        · rintro ⟨hzx, hzys⟩
          refine ⟨hzx, ?_⟩
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact not_mem_of_lt_head hxs' hyx hzx
          · exact hzys hmem'
        · rintro ⟨hzx, hzy⟩
          exact ⟨hzx, fun hmem => hzy (List.mem_cons_of_mem y hmem)⟩
      · rename_i hnotLt1 hnotLt2
        have hxy : x = y := by omega
        subst hxy
        rw [postDiff_mem xs ys z hxs.2 hys.2]
        constructor
        · rintro ⟨hzxs, hzys⟩
          refine ⟨List.mem_cons_of_mem _ hzxs, ?_⟩
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · have := hxs.1 _ hzxs; omega
          · exact hzys hmem'
        · rintro ⟨hzx, hzy⟩
          rcases List.mem_cons.mp hzx with rfl | hzxs
          · exact absurd (List.mem_cons_self ..) hzy
          · exact ⟨hzxs, fun hmem => hzy (List.mem_cons_of_mem _ hmem)⟩
termination_by xs.length + ys.length

theorem postDiff_sorted (xs ys : List Int)
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys) :
    StrictlySorted (postDiff xs ys) := by
  match xs, ys with
  | [], _ => simp [postDiff, StrictlySorted]
  | x :: xs, [] => simpa [postDiff] using hxs
  | x :: xs, y :: ys =>
    have hxs' := hxs
    have hys' := hys
    rw [strictlySorted_cons] at hxs hys
    unfold postDiff
    split
    · rw [strictlySorted_cons]
      refine ⟨?_, postDiff_sorted xs (y :: ys) hxs.2 hys'⟩
      intro z hz
      rw [postDiff_mem xs (y :: ys) z hxs.2 hys'] at hz
      exact hxs.1 z hz.1
    · split
      · exact postDiff_sorted (x :: xs) ys hxs' hys.2
      · exact postDiff_sorted xs ys hxs.2 hys.2
termination_by xs.length + ys.length

/-! ### `postIntersectAll` and `postUnionAll` -/

private theorem foldl_postIntersect_sorted (acc : List Int) (xss : List (List Int))
    (hacc : StrictlySorted acc) (hxss : ∀ xs ∈ xss, StrictlySorted xs) :
    StrictlySorted (xss.foldl postIntersect acc) := by
  induction xss generalizing acc with
  | nil => exact hacc
  | cons xs rest ih =>
    simp only [List.foldl_cons]
    exact ih (postIntersect acc xs)
      (postIntersect_sorted acc xs hacc (hxss xs (by simp)))
      (fun ys hys => hxss ys (by simp [hys]))

private theorem foldl_postIntersect_mem (acc : List Int) (xss : List (List Int)) (z : Int)
    (hacc : StrictlySorted acc) (hxss : ∀ xs ∈ xss, StrictlySorted xs) :
    z ∈ xss.foldl postIntersect acc ↔ z ∈ acc ∧ ∀ xs ∈ xss, z ∈ xs := by
  induction xss generalizing acc with
  | nil => simp
  | cons xs rest ih =>
    have hxs : StrictlySorted xs := hxss xs (by simp)
    have hrest : ∀ ys ∈ rest, StrictlySorted ys := fun ys hys => hxss ys (by simp [hys])
    simp only [List.foldl_cons]
    rw [ih (postIntersect acc xs) (postIntersect_sorted acc xs hacc hxs) hrest]
    rw [postIntersect_mem acc xs z hacc hxs]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

theorem postIntersectAll_sorted (xss : List (List Int))
    (hxss : ∀ xs ∈ xss, StrictlySorted xs) :
    StrictlySorted (postIntersectAll xss) := by
  cases xss with
  | nil => simp [postIntersectAll, StrictlySorted]
  | cons xs rest =>
    exact foldl_postIntersect_sorted xs rest
      (hxss xs (by simp))
      (fun ys hys => hxss ys (by simp [hys]))

theorem postIntersectAll_mem (xs : List Int) (rest : List (List Int)) (z : Int)
    (hxs : StrictlySorted xs) (hrest : ∀ ys ∈ rest, StrictlySorted ys) :
    z ∈ postIntersectAll (xs :: rest) ↔ ∀ ys ∈ xs :: rest, z ∈ ys := by
  simp only [postIntersectAll]
  rw [foldl_postIntersect_mem xs rest z hxs hrest]
  simp only [List.mem_cons, forall_eq_or_imp]

private theorem foldl_postUnion_sorted (acc : List Int) (xss : List (List Int))
    (hacc : StrictlySorted acc) (hxss : ∀ xs ∈ xss, StrictlySorted xs) :
    StrictlySorted (xss.foldl postUnion acc) := by
  induction xss generalizing acc with
  | nil => exact hacc
  | cons xs rest ih =>
    simp only [List.foldl_cons]
    exact ih (postUnion acc xs)
      (postUnion_sorted acc xs hacc (hxss xs (by simp)))
      (fun ys hys => hxss ys (by simp [hys]))

private theorem foldl_postUnion_mem (acc : List Int) (xss : List (List Int)) (z : Int)
    (hacc : StrictlySorted acc) (hxss : ∀ xs ∈ xss, StrictlySorted xs) :
    z ∈ xss.foldl postUnion acc ↔ z ∈ acc ∨ ∃ xs ∈ xss, z ∈ xs := by
  induction xss generalizing acc with
  | nil => simp
  | cons xs rest ih =>
    have hxs : StrictlySorted xs := hxss xs (by simp)
    have hrest : ∀ ys ∈ rest, StrictlySorted ys := fun ys hys => hxss ys (by simp [hys])
    simp only [List.foldl_cons]
    rw [ih (postUnion acc xs) (postUnion_sorted acc xs hacc hxs) hrest]
    rw [postUnion_mem acc xs z hacc hxs]
    constructor
    · rintro ((hzacc | hzxs) | ⟨ys, hys, hzys⟩)
      · exact Or.inl hzacc
      · exact Or.inr ⟨xs, by simp, hzxs⟩
      · exact Or.inr ⟨ys, by simp [hys], hzys⟩
    · rintro (hzacc | ⟨ys, hys, hzys⟩)
      · exact Or.inl (Or.inl hzacc)
      · rcases List.mem_cons.mp hys with rfl | hys'
        · exact Or.inl (Or.inr hzys)
        · exact Or.inr ⟨ys, hys', hzys⟩

theorem postUnionAll_sorted (xss : List (List Int))
    (hxss : ∀ xs ∈ xss, StrictlySorted xs) :
    StrictlySorted (postUnionAll xss) :=
  foldl_postUnion_sorted [] xss List.Pairwise.nil hxss

theorem postUnionAll_mem (xss : List (List Int)) (z : Int)
    (hxss : ∀ xs ∈ xss, StrictlySorted xs) :
    z ∈ postUnionAll xss ↔ ∃ xs ∈ xss, z ∈ xs := by
  simp only [postUnionAll]
  rw [foldl_postUnion_mem [] xss z List.Pairwise.nil hxss]
  simp

/-! ## 4. Abstract GIN Index Model & Equivalence Theorems -/

/-- Abstract GIN index mapping each `token : Int` to its sorted `PostingList`. -/
abbrev GinMap := Int → List Int

/-- Invariant: every token's posting list is strictly sorted and contains exactly
    the document IDs whose token list includes that token. -/
def GinValid (g : GinMap) (docs : Int → List Int) : Prop :=
  ∀ tok, StrictlySorted (g tok) ∧ (∀ docId, docId ∈ g tok ↔ tok ∈ docs docId)

/-- Empty GIN index. -/
def ginEmpty : GinMap := fun _ => []

theorem ginEmpty_valid : GinValid ginEmpty (fun _ => []) := by
  intro tok
  exact ⟨List.Pairwise.nil, fun _ => by simp [ginEmpty]⟩

/-- Conjunctive GIN lookup (`t1 ∈ docs d ∧ t2 ∈ docs d`). -/
def ginQueryAnd (g : GinMap) (t1 t2 : Int) : List Int :=
  postIntersect (g t1) (g t2)

/-- Difference GIN lookup (`tPos ∈ docs d ∧ tNeg ∉ docs d`). -/
def ginQueryAndNot (g : GinMap) (tPos tNeg : Int) : List Int :=
  postDiff (g tPos) (g tNeg)

/-- Disjunctive GIN lookup (`t1 ∈ docs d ∨ t2 ∈ docs d`). -/
def ginQueryOr (g : GinMap) (t1 t2 : Int) : List Int :=
  postUnion (g t1) (g t2)

/-- Insert a single `(tok, docId)` entry into a `GinMap`. -/
def ginInsertToken (g : GinMap) (tok docId : Int) : GinMap :=
  fun t => if t == tok then postInsert docId (g t) else g t

/-- Index all `tokens` of `docId` into a `GinMap` via `postInsert`. -/
def ginInsertDoc (g : GinMap) (docId : Int) (tokens : List Int) : GinMap :=
  tokens.foldl (fun acc tok => ginInsertToken acc tok docId) g

theorem ginQueryAnd_sound (g : GinMap) (docs : Int → List Int)
    (hvalid : GinValid g docs) (t1 t2 d : Int) :
    d ∈ ginQueryAnd g t1 t2 ↔ t1 ∈ docs d ∧ t2 ∈ docs d := by
  unfold ginQueryAnd
  rw [postIntersect_mem (g t1) (g t2) d (hvalid t1).1 (hvalid t2).1]
  rw [(hvalid t1).2 d, (hvalid t2).2 d]

theorem ginQueryAndNot_sound (g : GinMap) (docs : Int → List Int)
    (hvalid : GinValid g docs) (tPos tNeg d : Int) :
    d ∈ ginQueryAndNot g tPos tNeg ↔ tPos ∈ docs d ∧ tNeg ∉ docs d := by
  unfold ginQueryAndNot
  rw [postDiff_mem (g tPos) (g tNeg) d (hvalid tPos).1 (hvalid tNeg).1]
  rw [(hvalid tPos).2 d, (hvalid tNeg).2 d]

theorem ginQueryOr_sound (g : GinMap) (docs : Int → List Int)
    (hvalid : GinValid g docs) (t1 t2 d : Int) :
    d ∈ ginQueryOr g t1 t2 ↔ t1 ∈ docs d ∨ t2 ∈ docs d := by
  unfold ginQueryOr
  rw [postUnion_mem (g t1) (g t2) d (hvalid t1).1 (hvalid t2).1]
  rw [(hvalid t1).2 d, (hvalid t2).2 d]

private theorem ginInsertToken_preserves_valid (g : GinMap) (docs : Int → List Int)
    (hvalid : GinValid g docs) (tok docId : Int) :
    GinValid (ginInsertToken g tok docId)
      (fun d => if d == docId then tok :: docs d else docs d) := by
  intro t
  unfold ginInsertToken
  by_cases ht : t = tok
  · subst ht
    simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨postInsert_sorted docId (g t) (hvalid t).1, ?_⟩
    intro d
    rw [postInsert_mem, (hvalid t).2 d]
    by_cases hd : d = docId
    · subst hd
      simp
    · simp [beq_eq_false_iff_ne.mpr hd, hd]
  · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte]
    refine ⟨(hvalid t).1, ?_⟩
    intro d
    rw [(hvalid t).2 d]
    by_cases hd : d = docId
    · subst hd
      simp [ht]
    · simp [beq_eq_false_iff_ne.mpr hd]

/-- Inserting `(docId, tokens)` into a valid GIN index via `postInsert` preserves `GinValid`
    with respect to the updated document store where `tokens` are attached to `docId`. -/
theorem ginInsertDoc_preserves_valid (g : GinMap) (docs : Int → List Int)
    (hvalid : GinValid g docs) (docId : Int) (tokens : List Int) :
    GinValid (ginInsertDoc g docId tokens)
      (fun d => if d == docId then tokens ++ docs d else docs d) := by
  unfold ginInsertDoc
  induction tokens generalizing g docs with
  | nil =>
    simpa [List.foldl] using hvalid
  | cons tok rest ih =>
    simp only [List.foldl_cons]
    let g1 := ginInsertToken g tok docId
    let docs1 : Int → List Int := fun d => if d == docId then tok :: docs d else docs d
    have hvalid1 : GinValid g1 docs1 := ginInsertToken_preserves_valid g docs hvalid tok docId
    have hrest := ih g1 docs1 hvalid1
    intro t
    refine ⟨(hrest t).1, ?_⟩
    intro d
    rw [(hrest t).2 d]
    by_cases hd : d = docId
    · subst hd
      simp only [docs1, beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_cons]
      constructor
      · rintro (hr | rfl | hd)
        · exact Or.inl (Or.inr hr)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hd
      · rintro ((rfl | hr) | hd)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hr
        · exact Or.inr (Or.inr hd)
    · simp [docs1, beq_eq_false_iff_ne.mpr hd, hd]

/-- Corollary for inserting a fresh document (`docs docId = []`) with `tokens`. -/
theorem ginInsertFreshDoc_preserves_valid (g : GinMap) (docs : Int → List Int)
    (hvalid : GinValid g docs) (docId : Int) (tokens : List Int)
    (hfresh : docs docId = []) :
    GinValid (ginInsertDoc g docId tokens)
      (fun d => if d == docId then tokens else docs d) := by
  have h := ginInsertDoc_preserves_valid g docs hvalid docId tokens
  intro t
  refine ⟨(h t).1, ?_⟩
  intro d
  rw [(h t).2 d]
  by_cases hd : d = docId
  · subst hd
    simp [hfresh]
  · simp [beq_eq_false_iff_ne.mpr hd]

end CypherLean.Distributed
