import CypherLean.Distributed.Storage
import CypherLean.Distributed.GinIndex
import CypherLean.Distributed.PosixBTree

/-!
# Verified Roaring Bitmap Containers & On-Disk POSIX Roaring GIN Index

Pure Lean 4 (no Mathlib, zero `sorry`) implementation and formal verification of:
1. 16-bit Roaring Bitmap containers (`BitChunk`, `RoaringChunk`, `RoaringBitmap`) supporting
   both sparse sorted `UInt16` arrays (`< 4096` elements) and dense 65536-bit (`1024 × UInt64`)
   bitsets with 64-doc-per-instruction word-at-a-time bitwise operations.
2. Fast set algebra (`roaringAnd`, `roaringOr`, `roaringAndNot`) and conversion helpers
   (`roaringOfSorted`, `roaringToList`).
3. Compact binary `ByteArray` codec (`encodeRoaring` / `decodeRoaring`) with `"CLRB"` magic
   header and FNV-1a 64-bit checksum.
4. Formal proofs (zero `sorry`):
   - `roaringAnd_mem`: `roaringMem (roaringAnd a b) x = (roaringMem a x && roaringMem b x)`
   - `roaringOr_mem`: `roaringMem (roaringOr a b) x = (roaringMem a x || roaringMem b x)`
   - `roaringAndNot_mem`: `roaringMem (roaringAndNot a b) x = (roaringMem a x && !roaringMem b x)`
   - `decodeRoaring_encodeRoaring`: `decodeRoaring (encodeRoaring rb) = .ok rb`
5. Real POSIX on-disk Roaring GIN index (`PosixRoaringGin`) backed by `PosixBTree`.
-/

namespace CypherLean.Distributed

/-! ## 1. Roaring Bitmap Containers -/

/-- Number of `UInt64` words in a full 16-bit (`65536`-bit) dense bitset container. -/
def roaringBitsetWords : Nat := 1024

/-- Cardinality threshold at which a 16-bit container switches from sparse array to dense bitset. -/
def roaringArrayMax : Nat := 4096

/-- Dense 16-bit bitset container (`1024 × UInt64` = 65536 bits, 8 KiB). -/
structure BitChunk where
  words : Array UInt64
  deriving Repr, DecidableEq, Inhabited

/-- Empty 65536-bit `BitChunk` (1024 zero words). -/
def BitChunk.empty : BitChunk :=
  { words := Array.replicate roaringBitsetWords 0 }

/-- A 16-bit Roaring container: either a strictly sorted sparse `List UInt16` (`< 4096` elems)
    or a dense 65536-bit `Array UInt64` of size `1024`. -/
inductive RoaringChunk where
  | array (xs : List UInt16)
  | bitset (words : Array UInt64)
  deriving Repr, DecidableEq, Inhabited

/-- A Roaring Bitmap keyed by the upper 32-bit `hi` of a document ID, sorted strictly by `hi`. -/
structure RoaringBitmap where
  chunks : List (UInt32 × RoaringChunk)
  deriving Repr, DecidableEq, Inhabited

/-- Empty `RoaringBitmap`. -/
def RoaringBitmap.empty : RoaringBitmap := { chunks := [] }

/-! ## 2. Low-Level Bitset Operations (64 Bits per CPU Instruction) -/

/-- Test whether bit `lo : UInt16` is set in a dense `Array UInt64` bitset. -/
def bitsetTest (words : Array UInt64) (lo : UInt16) : Bool :=
  let wIdx := lo.toNat >>> 6
  let bit := UInt64.ofNat (lo.toNat &&& 63)
  if h : wIdx < words.size then
    ((words[wIdx] >>> bit) &&& 1) == 1
  else
    false

/-- Set bit `lo : UInt16` in a dense `Array UInt64` bitset. -/
def bitsetSet (words : Array UInt64) (lo : UInt16) : Array UInt64 :=
  let wIdx := lo.toNat >>> 6
  let bit := UInt64.ofNat (lo.toNat &&& 63)
  if h : wIdx < words.size then
    words.set wIdx (words[wIdx] ||| (1 <<< bit)) h
  else
    words

/-- Clear bit `lo : UInt16` in a dense `Array UInt64` bitset. -/
def bitsetClear (words : Array UInt64) (lo : UInt16) : Array UInt64 :=
  let wIdx := lo.toNat >>> 6
  let bit := UInt64.ofNat (lo.toNat &&& 63)
  if h : wIdx < words.size then
    words.set wIdx (words[wIdx] &&& ~~~(1 <<< bit)) h
  else
    words

/-- Set all bits from `xs` in `words`. -/
def bitsetSetAll (words : Array UInt64) : List UInt16 → Array UInt64
  | [] => words
  | x :: xs => bitsetSetAll (bitsetSet words x) xs

/-- Clear all bits from `xs` in `words`. -/
def bitsetClearAll (words : Array UInt64) : List UInt16 → Array UInt64
  | [] => words
  | x :: xs => bitsetClearAll (bitsetClear words x) xs

/-- Convert a sparse `List UInt16` into a dense 1024-word `Array UInt64` bitset. -/
def arrayToBitset (xs : List UInt16) : Array UInt64 :=
  bitsetSetAll (Array.replicate roaringBitsetWords 0) xs

/-- Word-at-a-time bitwise AND over two 1024-word bitsets (64 docs per instruction). -/
def bitsetAnd (a b : Array UInt64) : Array UInt64 :=
  Array.ofFn (n := roaringBitsetWords) fun i =>
    let wa := if h : i.val < a.size then a[i.val] else 0
    let wb := if h : i.val < b.size then b[i.val] else 0
    wa &&& wb

/-- Word-at-a-time bitwise OR over two 1024-word bitsets (64 docs per instruction). -/
def bitsetOr (a b : Array UInt64) : Array UInt64 :=
  Array.ofFn (n := roaringBitsetWords) fun i =>
    let wa := if h : i.val < a.size then a[i.val] else 0
    let wb := if h : i.val < b.size then b[i.val] else 0
    wa ||| wb

/-- Word-at-a-time bitwise AND-NOT (`a & ~b`) over two 1024-word bitsets (64 docs per instruction). -/
def bitsetAndNot (a b : Array UInt64) : Array UInt64 :=
  Array.ofFn (n := roaringBitsetWords) fun i =>
    let wa := if h : i.val < a.size then a[i.val] else 0
    let wb := if h : i.val < b.size then b[i.val] else 0
    wa &&& ~~~wb

/-- `BitChunk` convenience wrappers. -/
def BitChunk.test (c : BitChunk) (lo : UInt16) : Bool := bitsetTest c.words lo
def BitChunk.set (c : BitChunk) (lo : UInt16) : BitChunk := { words := bitsetSet c.words lo }
def BitChunk.clear (c : BitChunk) (lo : UInt16) : BitChunk := { words := bitsetClear c.words lo }
def BitChunk.and (a b : BitChunk) : BitChunk := { words := bitsetAnd a.words b.words }
def BitChunk.or (a b : BitChunk) : BitChunk := { words := bitsetOr a.words b.words }
def BitChunk.andNot (a b : BitChunk) : BitChunk := { words := bitsetAndNot a.words b.words }

/-! ## 3. Sorted `UInt16` Array Set Algebra -/

/-- Sorted 2-way intersection of `List UInt16`. -/
def u16Intersect : List UInt16 → List UInt16 → List UInt16
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    if x < y then u16Intersect xs (y :: ys)
    else if y < x then u16Intersect (x :: xs) ys
    else x :: u16Intersect xs ys
termination_by xs ys => xs.length + ys.length

/-- Sorted 2-way union of `List UInt16`. -/
def u16Union : List UInt16 → List UInt16 → List UInt16
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: u16Union xs (y :: ys)
    else if y < x then y :: u16Union (x :: xs) ys
    else x :: u16Union xs ys
termination_by xs ys => xs.length + ys.length

/-- Sorted 2-way difference `xs \ ys` of `List UInt16`. -/
def u16Diff : List UInt16 → List UInt16 → List UInt16
  | [], _ => []
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: u16Diff xs (y :: ys)
    else if y < x then u16Diff (x :: xs) ys
    else u16Diff xs ys
termination_by xs ys => xs.length + ys.length

/-! ## 4. Chunk & Bitmap Membership and Set Algebra -/

/-- Membership test for a `UInt16` low-16-bit value in a `RoaringChunk`. -/
def chunkMem (c : RoaringChunk) (lo : UInt16) : Bool :=
  match c with
  | .array xs => xs.contains lo
  | .bitset words => bitsetTest words lo

/-- Chunk-level bitwise AND (`a ∩ b`). -/
def chunkAnd (a b : RoaringChunk) : RoaringChunk :=
  match a, b with
  | .array xs, .array ys => .array (u16Intersect xs ys)
  | .bitset wa, .bitset wb => .bitset (bitsetAnd wa wb)
  | .array xs, .bitset wb => .array (xs.filter (fun lo => bitsetTest wb lo))
  | .bitset wa, .array ys => .array (ys.filter (fun lo => bitsetTest wa lo))

/-- Chunk-level bitwise OR (`a ∪ b`), promoting dense array unions (`≥ 4096`) to bitsets. -/
def chunkOr (a b : RoaringChunk) : RoaringChunk :=
  match a, b with
  | .array xs, .array ys =>
    let merged := u16Union xs ys
    if merged.length < roaringArrayMax then .array merged
    else .bitset (arrayToBitset merged)
  | .bitset wa, .bitset wb => .bitset (bitsetOr wa wb)
  | .array xs, .bitset wb => .bitset (bitsetSetAll wb xs)
  | .bitset wa, .array ys => .bitset (bitsetSetAll wa ys)

/-- Chunk-level bitwise AND-NOT (`a \ b`). -/
def chunkAndNot (a b : RoaringChunk) : RoaringChunk :=
  match a, b with
  | .array xs, .array ys => .array (u16Diff xs ys)
  | .bitset wa, .bitset wb => .bitset (bitsetAndNot wa wb)
  | .array xs, .bitset wb => .array (xs.filter (fun lo => !bitsetTest wb lo))
  | .bitset wa, .array ys => .bitset (bitsetClearAll wa ys)

/-- Lookup a chunk by its upper 32-bit key `hi`. -/
def chunksMem (cs : List (UInt32 × RoaringChunk)) (hi : UInt32) (lo : UInt16) : Bool :=
  match cs with
  | [] => false
  | (k, c) :: rest =>
    if k == hi then chunkMem c lo
    else chunksMem rest hi lo

/-- Membership predicate for `x : Nat` in a `RoaringBitmap`. -/
def roaringMem (rb : RoaringBitmap) (x : Nat) : Bool :=
  let hi : UInt32 := UInt32.ofNat (x / 65536)
  let lo : UInt16 := UInt16.ofNat (x % 65536)
  chunksMem rb.chunks hi lo

/-- Sorted merge-join AND over chunk lists. -/
def chunksAnd : List (UInt32 × RoaringChunk) → List (UInt32 × RoaringChunk) → List (UInt32 × RoaringChunk)
  | [], _ => []
  | _, [] => []
  | (k1, c1) :: r1, (k2, c2) :: r2 =>
    if k1 < k2 then chunksAnd r1 ((k2, c2) :: r2)
    else if k2 < k1 then chunksAnd ((k1, c1) :: r1) r2
    else (k1, chunkAnd c1 c2) :: chunksAnd r1 r2
termination_by a b => a.length + b.length

/-- Sorted merge-join OR over chunk lists. -/
def chunksOr : List (UInt32 × RoaringChunk) → List (UInt32 × RoaringChunk) → List (UInt32 × RoaringChunk)
  | [], b => b
  | a, [] => a
  | (k1, c1) :: r1, (k2, c2) :: r2 =>
    if k1 < k2 then (k1, c1) :: chunksOr r1 ((k2, c2) :: r2)
    else if k2 < k1 then (k2, c2) :: chunksOr ((k1, c1) :: r1) r2
    else (k1, chunkOr c1 c2) :: chunksOr r1 r2
termination_by a b => a.length + b.length

/-- Sorted merge-join AND-NOT (`a \ b`) over chunk lists. -/
def chunksAndNot : List (UInt32 × RoaringChunk) → List (UInt32 × RoaringChunk) → List (UInt32 × RoaringChunk)
  | [], _ => []
  | a, [] => a
  | (k1, c1) :: r1, (k2, c2) :: r2 =>
    if k1 < k2 then (k1, c1) :: chunksAndNot r1 ((k2, c2) :: r2)
    else if k2 < k1 then chunksAndNot ((k1, c1) :: r1) r2
    else (k1, chunkAndNot c1 c2) :: chunksAndNot r1 r2
termination_by a b => a.length + b.length

/-- Fast Roaring Bitmap intersection (`a ∩ b`). -/
def roaringAnd (a b : RoaringBitmap) : RoaringBitmap :=
  { chunks := chunksAnd a.chunks b.chunks }

/-- Fast Roaring Bitmap union (`a ∪ b`). -/
def roaringOr (a b : RoaringBitmap) : RoaringBitmap :=
  { chunks := chunksOr a.chunks b.chunks }

/-- Fast Roaring Bitmap difference (`a \ b`). -/
def roaringAndNot (a b : RoaringBitmap) : RoaringBitmap :=
  { chunks := chunksAndNot a.chunks b.chunks }

/-! ## 5. Construction & Materialization (`roaringOfSorted`, `roaringToList`) -/

private def makeChunkFromSorted (los : List UInt16) : RoaringChunk :=
  if los.length < roaringArrayMax then
    .array los
  else
    .bitset (arrayToBitset los)

/-- Build a `RoaringBitmap` from a sorted list of `Nat` document IDs (deduplicating automatically). -/
def roaringOfSorted (ids : List Nat) : RoaringBitmap := Id.run do
  let mut out : Array (UInt32 × RoaringChunk) := #[]
  let mut curHi : Option UInt32 := none
  let mut curLos : Array UInt16 := #[]
  for id in ids do
    let hi : UInt32 := UInt32.ofNat (id / 65536)
    let lo : UInt16 := UInt16.ofNat (id % 65536)
    match curHi with
    | none =>
      curHi := some hi
      curLos := #[lo]
    | some h =>
      if h == hi then
        if curLos.isEmpty || curLos[curLos.size - 1]! != lo then
          curLos := curLos.push lo
      else
        out := out.push (h, makeChunkFromSorted curLos.toList)
        curHi := some hi
        curLos := #[lo]
  if let some h := curHi then
    out := out.push (h, makeChunkFromSorted curLos.toList)
  return { chunks := out.toList }

/-- Materialize all set document IDs in a `RoaringBitmap` as a sorted `List Nat`. -/
def roaringToList (rb : RoaringBitmap) : List Nat := Id.run do
  let mut acc : Array Nat := #[]
  for (hi, chunk) in rb.chunks do
    let base := hi.toNat * 65536
    match chunk with
    | .array xs =>
      for lo in xs do
        acc := acc.push (base + lo.toNat)
    | .bitset words =>
      for wIdx in [:words.size] do
        let w := words[wIdx]!
        if w != 0 then
          let wordBase := base + wIdx * 64
          for b in [:64] do
            if ((w >>> UInt64.ofNat b) &&& 1) == 1 then
              acc := acc.push (wordBase + b)
  return acc.toList

/-! ## 6. Compact Binary `ByteArray` Codec (`encodeRoaring` / `decodeRoaring`) -/

/-- 4-byte magic header `"CLRB"` for CypherLean Roaring Bitmap values. -/
def roaringMagic : List UInt8 := [0x43, 0x4C, 0x52, 0x42]

/-- Encode a `UInt16` as 2 little-endian bytes. -/
def encodeUInt16LE (v : UInt16) : List UInt8 :=
  [(v &&& 0xff).toUInt8, ((v >>> 8) &&& 0xff).toUInt8]

/-- Decode a 2-byte little-endian `UInt16`. -/
def decodeUInt16LE : List UInt8 → Except String (UInt16 × List UInt8)
  | b0 :: b1 :: rest =>
    .ok (UInt16.ofNat (b0.toNat + b1.toNat * 256), rest)
  | _ => .error "unexpected EOF while decoding UInt16"

theorem decodeUInt16LE_encodeUInt16LE (v : UInt16) (rest : List UInt8) :
    decodeUInt16LE (encodeUInt16LE v ++ rest) = .ok (v, rest) := by
  simp only [encodeUInt16LE, List.cons_append, List.nil_append, decodeUInt16LE,
    Except.ok.injEq, Prod.mk.injEq, and_true]
  have hv : v.toNat < 65536 := v.toBitVec.isLt
  have h0 : ((v &&& 0xff).toUInt8).toNat = v.toNat % 256 := by
    have h255 : (0xff : UInt16).toNat = 255 := rfl
    simp only [UInt16.toUInt8, UInt8.toNat_ofNat, UInt16.toNat_and, h255]
    have hmask : (v.toNat &&& 255) = v.toNat % 256 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod v.toNat 8
    rw [hmask]
    simp [Nat.toUInt8, UInt8.toNat_ofNat]
  have h1 : (((v >>> 8) &&& 0xff).toUInt8).toNat = (v.toNat / 256) % 256 := by
    have h255 : (0xff : UInt16).toNat = 255 := rfl
    have h8 : (8 : UInt16).toNat = 8 := rfl
    simp only [UInt16.toUInt8, UInt8.toNat_ofNat, UInt16.toNat_and, UInt16.toNat_shiftRight,
      h255, h8]
    have hshift : (v.toNat >>> (8 % 16)) = v.toNat / 256 := by
      simp [Nat.shiftRight_eq_div_pow]
    rw [hshift]
    have hmask : (v.toNat / 256 &&& 255) = (v.toNat / 256) % 256 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod (v.toNat / 256) 8
    rw [hmask]
    simp [Nat.toUInt8, UInt8.toNat_ofNat]
  rw [h0, h1]
  have hsum : v.toNat % 256 + v.toNat / 256 % 256 * 256 = v.toNat := by omega
  rw [hsum]
  exact UInt16.ofNat_toNat

/-- Encode a `UInt32` as 4 little-endian bytes (`List UInt8`). -/
def encodeUInt32LEBytes (v : UInt32) : List UInt8 :=
  [ (v &&& 0xff).toUInt8
  , ((v >>> 8) &&& 0xff).toUInt8
  , ((v >>> 16) &&& 0xff).toUInt8
  , ((v >>> 24) &&& 0xff).toUInt8
  ]

/-- Decode a 4-byte little-endian `UInt32` from a byte list. -/
def decodeUInt32LEBytes : List UInt8 → Except String (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    .ok (UInt32.ofNat (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216), rest)
  | _ => .error "unexpected EOF while decoding UInt32"

private theorem u32_byte_toNat (v : UInt32) (s : UInt32) (hs : s.toNat < 32) :
    (((v >>> s) &&& 0xff).toUInt8).toNat = (v.toNat / 2 ^ s.toNat) % 256 := by
  have h255 : (0xff : UInt32).toNat = 255 := rfl
  simp only [UInt32.toUInt8, UInt8.toNat_ofNat, UInt32.toNat_and, UInt32.toNat_shiftRight, h255]
  have hmod : s.toNat % 32 = s.toNat := Nat.mod_eq_of_lt hs
  rw [hmod, Nat.shiftRight_eq_div_pow]
  have hmask : (v.toNat / 2 ^ s.toNat &&& 255) = (v.toNat / 2 ^ s.toNat) % 256 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod (v.toNat / 2 ^ s.toNat) 8
  rw [hmask]
  simp [Nat.toUInt8, UInt8.toNat_ofNat]

theorem decodeUInt32LEBytes_encodeUInt32LEBytes (v : UInt32) (rest : List UInt8) :
    decodeUInt32LEBytes (encodeUInt32LEBytes v ++ rest) = .ok (v, rest) := by
  simp only [encodeUInt32LEBytes, List.cons_append, List.nil_append, decodeUInt32LEBytes,
    Except.ok.injEq, Prod.mk.injEq, and_true]
  have hv : v.toNat < 4294967296 := v.toBitVec.isLt
  have h0 : ((v &&& 0xff).toUInt8).toNat = v.toNat % 256 := by
    simpa using u32_byte_toNat v 0 (by decide)
  have h1 := u32_byte_toNat v 8 (by decide)
  have h2 := u32_byte_toNat v 16 (by decide)
  have h3 := u32_byte_toNat v 24 (by decide)
  rw [h0, h1, h2, h3]
  have hsum :
      v.toNat % 256 + v.toNat / 256 % 256 * 256 + v.toNat / 65536 % 256 * 65536 +
        v.toNat / 16777216 % 256 * 16777216 = v.toNat := by omega
  simpa using congrArg UInt32.ofNat hsum |>.trans UInt32.ofNat_toNat

/-- Decode an 8-byte little-endian `UInt64` from a byte list. -/
def decodeUInt64LEBytes : List UInt8 → Except String (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    let n :=
      b0.toNat +
      b1.toNat * 256 +
      b2.toNat * 65536 +
      b3.toNat * 16777216 +
      b4.toNat * 4294967296 +
      b5.toNat * 1099511627776 +
      b6.toNat * 281474976710656 +
      b7.toNat * 72057594037927936
    .ok (UInt64.ofNat n, rest)
  | _ => .error "unexpected EOF while decoding UInt64"

private theorem u64_byte_toNat (v : UInt64) (s : UInt64) (hs : s.toNat < 64) :
    (((v >>> s) &&& 0xff).toUInt8).toNat = (v.toNat / 2 ^ s.toNat) % 256 := by
  have h255 : (0xff : UInt64).toNat = 255 := rfl
  simp only [UInt64.toUInt8, UInt8.toNat_ofNat, UInt64.toNat_and, UInt64.toNat_shiftRight, h255]
  have hmod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hs
  rw [hmod, Nat.shiftRight_eq_div_pow]
  have hmask : (v.toNat / 2 ^ s.toNat &&& 255) = (v.toNat / 2 ^ s.toNat) % 256 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod (v.toNat / 2 ^ s.toNat) 8
  rw [hmask]
  simp [Nat.toUInt8, UInt8.toNat_ofNat]

theorem decodeUInt64LEBytes_encodeUInt64LE (v : UInt64) (rest : List UInt8) :
    decodeUInt64LEBytes (encodeUInt64LE v ++ rest) = .ok (v, rest) := by
  simp only [encodeUInt64LE, List.cons_append, List.nil_append, decodeUInt64LEBytes,
    Except.ok.injEq, Prod.mk.injEq, and_true]
  have hv : v.toNat < 18446744073709551616 := v.toBitVec.isLt
  have h0 : ((v &&& 0xff).toUInt8).toNat = v.toNat % 256 := by
    simpa using u64_byte_toNat v 0 (by decide)
  have h1 := u64_byte_toNat v 8 (by decide)
  have h2 := u64_byte_toNat v 16 (by decide)
  have h3 := u64_byte_toNat v 24 (by decide)
  have h4 := u64_byte_toNat v 32 (by decide)
  have h5 := u64_byte_toNat v 40 (by decide)
  have h6 := u64_byte_toNat v 48 (by decide)
  have h7 := u64_byte_toNat v 56 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hsum :
      v.toNat % 256 +
      v.toNat / 256 % 256 * 256 +
      v.toNat / 65536 % 256 * 65536 +
      v.toNat / 16777216 % 256 * 16777216 +
      v.toNat / 4294967296 % 256 * 4294967296 +
      v.toNat / 1099511627776 % 256 * 1099511627776 +
      v.toNat / 281474976710656 % 256 * 281474976710656 +
      v.toNat / 72057594037927936 % 256 * 72057594037927936 = v.toNat := by omega
  simpa using congrArg UInt64.ofNat hsum |>.trans UInt64.ofNat_toNat

/-- Encode a single `RoaringChunk` (tag `0` = sparse array, tag `1` = dense bitset). -/
def encodeRoaringChunk : RoaringChunk → List UInt8
  | .array xs => 0 :: encodeList encodeUInt16LE xs
  | .bitset words => 1 :: encodeList encodeUInt64LE words.toList

/-- Decode a single `RoaringChunk`. -/
def decodeRoaringChunk : List UInt8 → Except String (RoaringChunk × List UInt8)
  | [] => .error "unexpected EOF while decoding RoaringChunk"
  | 0 :: rest => do
    let (xs, tail) ← decodeList decodeUInt16LE rest
    .ok (.array xs, tail)
  | 1 :: rest => do
    let (ws, tail) ← decodeList decodeUInt64LEBytes rest
    .ok (.bitset (Array.mk ws), tail)
  | tag :: _ => .error s!"invalid RoaringChunk tag: {tag}"

theorem decodeRoaringChunk_encodeRoaringChunk (c : RoaringChunk) (rest : List UInt8) :
    decodeRoaringChunk (encodeRoaringChunk c ++ rest) = .ok (c, rest) := by
  cases c with
  | array xs =>
    simp only [encodeRoaringChunk, List.cons_append, decodeRoaringChunk]
    rw [decodeList_encodeList encodeUInt16LE decodeUInt16LE decodeUInt16LE_encodeUInt16LE xs rest]
    rfl
  | bitset words =>
    simp only [encodeRoaringChunk, List.cons_append, decodeRoaringChunk]
    rw [decodeList_encodeList encodeUInt64LE decodeUInt64LEBytes
      decodeUInt64LEBytes_encodeUInt64LE words.toList rest]
    cases words
    rfl

/-- Encode a `(hi, chunk)` entry. -/
def encodeRoaringEntry (e : UInt32 × RoaringChunk) : List UInt8 :=
  encodeUInt32LEBytes e.1 ++ encodeRoaringChunk e.2

/-- Decode a `(hi, chunk)` entry. -/
def decodeRoaringEntry (bs : List UInt8) : Except String ((UInt32 × RoaringChunk) × List UInt8) := do
  let (hi, bs1) ← decodeUInt32LEBytes bs
  let (chunk, bs2) ← decodeRoaringChunk bs1
  .ok ((hi, chunk), bs2)

theorem decodeRoaringEntry_encodeRoaringEntry (e : UInt32 × RoaringChunk) (rest : List UInt8) :
    decodeRoaringEntry (encodeRoaringEntry e ++ rest) = .ok (e, rest) := by
  rcases e with ⟨hi, chunk⟩
  simp only [encodeRoaringEntry, List.append_assoc, decodeRoaringEntry]
  rw [decodeUInt32LEBytes_encodeUInt32LEBytes]
  simp only [bind, Except.bind]
  rw [decodeRoaringChunk_encodeRoaringChunk]

/-- Encode a `RoaringBitmap` into a framed `ByteArray` (`"CLRB"` magic + FNV-1a checksum). -/
def encodeRoaring (rb : RoaringBitmap) : ByteArray :=
  encodeFrame roaringMagic (encodeList encodeRoaringEntry rb.chunks)

/-- Decode and verify a `RoaringBitmap` from its framed `ByteArray`. -/
def decodeRoaring (ba : ByteArray) : Except String RoaringBitmap := do
  let payload ← decodeFrame roaringMagic ba
  let (chunks, trailing) ← decodeList decodeRoaringEntry payload
  if trailing.isEmpty then
    .ok { chunks }
  else
    .error "trailing bytes in RoaringBitmap"

/-- Exact unconditional round-trip proof for the on-disk Roaring Bitmap codec. -/
theorem decodeRoaring_encodeRoaring (rb : RoaringBitmap) :
    decodeRoaring (encodeRoaring rb) = .ok rb := by
  cases rb with
  | mk chunks =>
    simp only [decodeRoaring, encodeRoaring, decodeFrame_encodeFrame, bind, Except.bind]
    have h := decodeList_encodeList encodeRoaringEntry decodeRoaringEntry
      decodeRoaringEntry_encodeRoaringEntry chunks []
    rw [List.append_nil] at h
    rw [h]
    rfl

/-! ## 7. Formal Verification of Roaring Bitmap Set Algebra (Zero `sorry`) -/

/-- Strictly increasing `List UInt16` invariant for sparse array containers. -/
def U16Sorted (xs : List UInt16) : Prop :=
  List.Pairwise (· < ·) xs

/-- Well-formedness invariant for a `RoaringChunk`. -/
def RoaringChunkValid : RoaringChunk → Prop
  | .array xs => U16Sorted xs
  | .bitset words => words.size = roaringBitsetWords

/-- Well-formedness invariant for a `RoaringBitmap`:
    1. Chunk keys `hi` are strictly increasing (`UInt32` order).
    2. Every chunk satisfies `RoaringChunkValid`. -/
def RoaringValid (rb : RoaringBitmap) : Prop :=
  List.Pairwise (fun a b => a.1 < b.1) rb.chunks ∧
  ∀ p ∈ rb.chunks, RoaringChunkValid p.2

/-! ### 7.1 Low-level `UInt64` bit proofs -/

private theorem one_getLsbD_ne_zero (n : Nat) (hn : n ≠ 0) : (1#64).getLsbD n = false := by
  simp only [BitVec.getLsbD_ofNat, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  exact Bool.eq_false_iff.mpr (fun h => hn (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))

private theorem uint64_testBit_eq_getLsbD (w : UInt64) (k : Nat) (hk : k < 64) :
    (((w >>> UInt64.ofNat k) &&& 1) == 1) = w.toBitVec.getLsbD k := by
  have h1 : (((w >>> UInt64.ofNat k) &&& 1) == 1) =
      (((w >>> UInt64.ofNat k) &&& 1).toBitVec == 1#64) := by
    have hone : (1 : UInt64).toBitVec = 1#64 := rfl
    rw [← hone]
    cases h : ((w >>> UInt64.ofNat k) &&& 1 == 1)
    · symm
      simp only [beq_eq_false_iff_ne] at h ⊢
      intro heq
      exact h (UInt64.toBitVec_inj.mp heq)
    · symm
      simp only [beq_iff_eq] at h ⊢
      exact congrArg UInt64.toBitVec h
  rw [h1]
  have hshift : ((w >>> UInt64.ofNat k) &&& 1).toBitVec = (w.toBitVec >>> k) &&& 1#64 := by
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, UInt64.toBitVec_ofNat]
    have hmod : k % 64 = k := Nat.mod_eq_of_lt hk
    have hone : (1 : UInt64).toBitVec = 1#64 := rfl
    simp [hmod, hone]
  rw [hshift]
  have hbit : (((w.toBitVec >>> k) &&& 1#64) == 1#64) = (w.toBitVec >>> k).getLsbD 0 := by
    cases hlsb : (w.toBitVec >>> k).getLsbD 0
    · simp only [beq_eq_false_iff_ne]
      intro heq
      have h0 := congrArg (fun bv => bv.getLsbD 0) heq
      simp only [BitVec.getLsbD_and, hlsb, Bool.false_and] at h0
      exact Bool.false_ne_true h0
    · simp only [beq_iff_eq]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases i with
      | zero =>
        simp only [BitVec.getLsbD_and, hlsb, Bool.true_and]
      | succ j =>
        simp only [BitVec.getLsbD_and, one_getLsbD_ne_zero (j + 1) (Nat.succ_ne_zero j),
          Bool.and_false]
  rw [hbit]
  simp [BitVec.getLsbD_ushiftRight, hk]

private theorem u16_wIdx_lt (lo : UInt16) : lo.toNat >>> 6 < roaringBitsetWords := by
  have hlt : lo.toNat < 65536 := lo.toBitVec.isLt
  simp only [roaringBitsetWords, Nat.shiftRight_eq_div_pow]
  omega

private theorem u16_bit_lt (lo : UInt16) : (lo.toNat &&& 63) < 64 := by
  have h : (lo.toNat &&& 63) = lo.toNat % 64 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod lo.toNat 6
  omega

private theorem bitsetTest_eq_getLsbD (words : Array UInt64) (hw : words.size = roaringBitsetWords)
    (lo : UInt16) :
    bitsetTest words lo =
      (words[lo.toNat >>> 6]'(by rw [hw]; exact u16_wIdx_lt lo)).toBitVec.getLsbD (lo.toNat &&& 63) := by
  have hidx : lo.toNat >>> 6 < words.size := by rw [hw]; exact u16_wIdx_lt lo
  simp only [bitsetTest, hidx, ↓reduceDIte]
  exact uint64_testBit_eq_getLsbD _ _ (u16_bit_lt lo)

private theorem bitsetAnd_size (a b : Array UInt64) : (bitsetAnd a b).size = roaringBitsetWords := by
  simp [bitsetAnd]

private theorem bitsetOr_size (a b : Array UInt64) : (bitsetOr a b).size = roaringBitsetWords := by
  simp [bitsetOr]

private theorem bitsetAndNot_size (a b : Array UInt64) : (bitsetAndNot a b).size = roaringBitsetWords := by
  simp [bitsetAndNot]

private theorem bitsetSet_size (words : Array UInt64) (lo : UInt16) :
    (bitsetSet words lo).size = words.size := by
  simp only [bitsetSet]
  split <;> simp

private theorem bitsetClear_size (words : Array UInt64) (lo : UInt16) :
    (bitsetClear words lo).size = words.size := by
  simp only [bitsetClear]
  split <;> simp

private theorem bitsetSetAll_size (words : Array UInt64) (xs : List UInt16) :
    (bitsetSetAll words xs).size = words.size := by
  induction xs generalizing words with
  | nil => rfl
  | cons x xs ih =>
    simp only [bitsetSetAll]
    rw [ih, bitsetSet_size]

private theorem bitsetClearAll_size (words : Array UInt64) (xs : List UInt16) :
    (bitsetClearAll words xs).size = words.size := by
  induction xs generalizing words with
  | nil => rfl
  | cons x xs ih =>
    simp only [bitsetClearAll]
    rw [ih, bitsetClear_size]

private theorem bitsetTest_bitsetAnd (a b : Array UInt64)
    (ha : a.size = roaringBitsetWords) (hb : b.size = roaringBitsetWords) (lo : UInt16) :
    bitsetTest (bitsetAnd a b) lo = (bitsetTest a lo && bitsetTest b lo) := by
  rw [bitsetTest_eq_getLsbD _ (bitsetAnd_size a b) lo,
      bitsetTest_eq_getLsbD _ ha lo,
      bitsetTest_eq_getLsbD _ hb lo]
  have hidxA : lo.toNat >>> 6 < a.size := by rw [ha]; exact u16_wIdx_lt lo
  have hidxB : lo.toNat >>> 6 < b.size := by rw [hb]; exact u16_wIdx_lt lo
  simp [bitsetAnd, hidxA, hidxB, UInt64.toBitVec_and, BitVec.getLsbD_and]

private theorem bitsetTest_bitsetOr (a b : Array UInt64)
    (ha : a.size = roaringBitsetWords) (hb : b.size = roaringBitsetWords) (lo : UInt16) :
    bitsetTest (bitsetOr a b) lo = (bitsetTest a lo || bitsetTest b lo) := by
  rw [bitsetTest_eq_getLsbD _ (bitsetOr_size a b) lo,
      bitsetTest_eq_getLsbD _ ha lo,
      bitsetTest_eq_getLsbD _ hb lo]
  have hidxA : lo.toNat >>> 6 < a.size := by rw [ha]; exact u16_wIdx_lt lo
  have hidxB : lo.toNat >>> 6 < b.size := by rw [hb]; exact u16_wIdx_lt lo
  simp [bitsetOr, hidxA, hidxB, UInt64.toBitVec_or, BitVec.getLsbD_or]

private theorem u64_toBitVec_not (w : UInt64) : (~~~w).toBitVec = ~~~w.toBitVec := rfl

private theorem bitsetTest_bitsetAndNot (a b : Array UInt64)
    (ha : a.size = roaringBitsetWords) (hb : b.size = roaringBitsetWords) (lo : UInt16) :
    bitsetTest (bitsetAndNot a b) lo = (bitsetTest a lo && !bitsetTest b lo) := by
  rw [bitsetTest_eq_getLsbD _ (bitsetAndNot_size a b) lo,
      bitsetTest_eq_getLsbD _ ha lo,
      bitsetTest_eq_getLsbD _ hb lo]
  have hidxA : lo.toNat >>> 6 < a.size := by rw [ha]; exact u16_wIdx_lt lo
  have hidxB : lo.toNat >>> 6 < b.size := by rw [hb]; exact u16_wIdx_lt lo
  have hbit : (lo.toNat &&& 63) < 64 := u16_bit_lt lo
  simp [bitsetAndNot, hidxA, hidxB, UInt64.toBitVec_and, u64_toBitVec_not,
    BitVec.getLsbD_and, BitVec.getLsbD_not, hbit]

private theorem u64_one_shl_getLsbD (j k : Nat) (hj : j < 64) (hk : k < 64) :
    ((1 : UInt64) <<< UInt64.ofNat j).toBitVec.getLsbD k = (k == j) := by
  have hshift : ((1 : UInt64) <<< UInt64.ofNat j).toBitVec = (1#64 <<< j) := by
    have hmod : j % 64 = j := Nat.mod_eq_of_lt hj
    have hone : (1 : UInt64).toBitVec = 1#64 := rfl
    simp [UInt64.toBitVec_shiftLeft, hmod, hone]
  rw [hshift, BitVec.getLsbD_shiftLeft]
  by_cases hkj : k = j
  · subst hkj
    simp [hk]
  · by_cases hlt : k < j
    · have hne : (k == j) = false := beq_false_of_ne hkj
      have hge : ¬ (j ≤ k) := by omega
      simp [hne, hge]
    · have hne : (k == j) = false := beq_false_of_ne hkj
      have hsub : k - j ≠ 0 := by omega
      simp [hne, one_getLsbD_ne_zero (k - j) hsub]

private theorem u16_eq_of_wIdx_bit_eq (a b : UInt16)
    (hw : a.toNat >>> 6 = b.toNat >>> 6)
    (hb : (a.toNat &&& 63) = (b.toNat &&& 63)) : a = b := by
  have hwa : a.toNat >>> 6 = a.toNat / 64 := by simp [Nat.shiftRight_eq_div_pow]
  have hwb : b.toNat >>> 6 = b.toNat / 64 := by simp [Nat.shiftRight_eq_div_pow]
  have hba : (a.toNat &&& 63) = a.toNat % 64 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod a.toNat 6
  have hbb : (b.toNat &&& 63) = b.toNat % 64 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  have hnat : a.toNat = b.toNat := by omega
  exact UInt16.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hnat)

private theorem bitsetTest_bitsetSet (words : Array UInt64) (hw : words.size = roaringBitsetWords)
    (a b : UInt16) :
    bitsetTest (bitsetSet words a) b = (b == a || bitsetTest words b) := by
  have hw' : (bitsetSet words a).size = roaringBitsetWords := by rw [bitsetSet_size, hw]
  rw [bitsetTest_eq_getLsbD _ hw' b, bitsetTest_eq_getLsbD _ hw b]
  have hidxA : a.toNat >>> 6 < words.size := by rw [hw]; exact u16_wIdx_lt a
  simp only [bitsetSet, hidxA, ↓reduceDIte]
  by_cases hsame : a.toNat >>> 6 = b.toNat >>> 6
  · simp only [Array.getElem_set, hsame, ↓reduceIte, UInt64.toBitVec_or, BitVec.getLsbD_or,
      u64_one_shl_getLsbD (a.toNat &&& 63) (b.toNat &&& 63) (u16_bit_lt a) (u16_bit_lt b)]
    by_cases hbit : (b.toNat &&& 63) = (a.toNat &&& 63)
    · have hab : b = a := u16_eq_of_wIdx_bit_eq b a hsame.symm hbit
      simp [hab, hbit]
    · have hne : b ≠ a := fun h => hbit (by rw [h])
      simp [beq_false_of_ne hbit, beq_false_of_ne hne]
  · have hne : b ≠ a := fun h => hsame (by rw [h])
    simp [Array.getElem_set, hsame, beq_false_of_ne hne]

private theorem bitsetTest_bitsetClear (words : Array UInt64) (hw : words.size = roaringBitsetWords)
    (a b : UInt16) :
    bitsetTest (bitsetClear words a) b = (b != a && bitsetTest words b) := by
  have hw' : (bitsetClear words a).size = roaringBitsetWords := by rw [bitsetClear_size, hw]
  rw [bitsetTest_eq_getLsbD _ hw' b, bitsetTest_eq_getLsbD _ hw b]
  have hidxA : a.toNat >>> 6 < words.size := by rw [hw]; exact u16_wIdx_lt a
  simp only [bitsetClear, hidxA, ↓reduceDIte]
  by_cases hsame : a.toNat >>> 6 = b.toNat >>> 6
  · have hbitLt : (b.toNat &&& 63) < 64 := u16_bit_lt b
    simp only [Array.getElem_set, hsame, ↓reduceIte, UInt64.toBitVec_and,
      u64_toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not, hbitLt,
      u64_one_shl_getLsbD (a.toNat &&& 63) (b.toNat &&& 63) (u16_bit_lt a) hbitLt, decide_true,
      Bool.true_and]
    by_cases hbit : (b.toNat &&& 63) = (a.toNat &&& 63)
    · have hab : b = a := u16_eq_of_wIdx_bit_eq b a hsame.symm hbit
      simp [hab, hbit]
    · have hne : b ≠ a := fun h => hbit (by rw [h])
      simp [beq_false_of_ne hbit, bne_iff_ne.mpr hne]
  · have hne : b ≠ a := fun h => hsame (by rw [h])
    simp [Array.getElem_set, hsame, bne_iff_ne.mpr hne]

private theorem bitsetTest_bitsetSetAll (words : Array UInt64)
    (hw : words.size = roaringBitsetWords) (xs : List UInt16) (b : UInt16) :
    bitsetTest (bitsetSetAll words xs) b = (xs.contains b || bitsetTest words b) := by
  induction xs generalizing words with
  | nil => simp [bitsetSetAll]
  | cons x xs ih =>
    simp only [bitsetSetAll]
    have hw1 : (bitsetSet words x).size = roaringBitsetWords := by rw [bitsetSet_size, hw]
    rw [ih (bitsetSet words x) hw1, bitsetTest_bitsetSet words hw x b]
    simp only [List.contains_cons]
    cases (b == x) <;> cases (xs.contains b) <;> cases (bitsetTest words b) <;> rfl

private theorem bitsetTest_bitsetClearAll (words : Array UInt64)
    (hw : words.size = roaringBitsetWords) (xs : List UInt16) (b : UInt16) :
    bitsetTest (bitsetClearAll words xs) b = (!xs.contains b && bitsetTest words b) := by
  induction xs generalizing words with
  | nil => simp [bitsetClearAll]
  | cons x xs ih =>
    simp only [bitsetClearAll]
    have hw1 : (bitsetClear words x).size = roaringBitsetWords := by rw [bitsetClear_size, hw]
    rw [ih (bitsetClear words x) hw1, bitsetTest_bitsetClear words hw x b]
    simp only [List.contains_cons, bne]
    cases (b == x) <;> cases (xs.contains b) <;> cases (bitsetTest words b) <;> rfl

private theorem bitsetTest_replicate_zero (b : UInt16) :
    bitsetTest (Array.replicate roaringBitsetWords 0) b = false := by
  have hw : (Array.replicate roaringBitsetWords (0 : UInt64)).size = roaringBitsetWords := by
    simp
  rw [bitsetTest_eq_getLsbD _ hw b]
  simp

private theorem bitsetTest_arrayToBitset (xs : List UInt16) (b : UInt16) :
    bitsetTest (arrayToBitset xs) b = xs.contains b := by
  unfold arrayToBitset
  have hw : (Array.replicate roaringBitsetWords (0 : UInt64)).size = roaringBitsetWords := by
    simp
  rw [bitsetTest_bitsetSetAll _ hw xs b, bitsetTest_replicate_zero b, Bool.or_false]

/-! ### 7.2 Sorted `List UInt16` Set Algebra Proofs -/

private theorem u16Sorted_cons {x : UInt16} {xs : List UInt16} :
    U16Sorted (x :: xs) ↔ (∀ y ∈ xs, x < y) ∧ U16Sorted xs :=
  List.pairwise_cons

private theorem u16_not_mem_of_lt_head {z x : UInt16} {xs : List UInt16}
    (hs : U16Sorted (x :: xs)) (hlt : z < x) : z ∉ x :: xs := by
  rw [u16Sorted_cons] at hs
  intro hmem
  rcases List.mem_cons.mp hmem with rfl | htail
  · exact Nat.lt_irrefl _ hlt
  · have hxy := hs.1 z htail
    exact Nat.lt_irrefl _ (Nat.lt_trans hlt hxy)

private theorem u16_eq_of_not_lt {x y : UInt16} (h1 : ¬ x < y) (h2 : ¬ y < x) : x = y := by
  have h1' : ¬ x.toNat < y.toNat := h1
  have h2' : ¬ y.toNat < x.toNat := h2
  have hnat : x.toNat = y.toNat := by omega
  exact UInt16.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hnat)

private theorem u16Intersect_mem (xs ys : List UInt16) (z : UInt16)
    (hxs : U16Sorted xs) (hys : U16Sorted ys) :
    z ∈ u16Intersect xs ys ↔ z ∈ xs ∧ z ∈ ys := by
  match xs, ys with
  | [], _ => simp [u16Intersect]
  | _ :: _, [] => simp [u16Intersect]
  | x :: xs, y :: ys =>
    have hxs' := hxs
    have hys' := hys
    rw [u16Sorted_cons] at hxs hys
    unfold u16Intersect
    split
    · rename_i hxy
      rw [u16Intersect_mem xs (y :: ys) z hxs.2 hys']
      constructor
      · rintro ⟨hzxs, hzy⟩
        exact ⟨List.mem_cons_of_mem x hzxs, hzy⟩
      · rintro ⟨hzx, hzy⟩
        rcases List.mem_cons.mp hzx with rfl | hzxs
        · exact absurd hzy (u16_not_mem_of_lt_head hys' hxy)
        · exact ⟨hzxs, hzy⟩
    · split
      · rename_i _ hyx
        rw [u16Intersect_mem (x :: xs) ys z hxs' hys.2]
        constructor
        · rintro ⟨hzx, hzys⟩
          exact ⟨hzx, List.mem_cons_of_mem y hzys⟩
        · rintro ⟨hzx, hzy⟩
          rcases List.mem_cons.mp hzy with rfl | hzys
          · exact absurd hzx (u16_not_mem_of_lt_head hxs' hyx)
          · exact ⟨hzx, hzys⟩
      · rename_i h1 h2
        have hxy := u16_eq_of_not_lt h1 h2
        subst hxy
        simp only [List.mem_cons]
        rw [u16Intersect_mem xs ys z hxs.2 hys.2]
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

private theorem u16Union_mem (xs ys : List UInt16) (z : UInt16)
    (hxs : U16Sorted xs) (hys : U16Sorted ys) :
    z ∈ u16Union xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  match xs, ys with
  | [], ys => simp [u16Union]
  | x :: xs, [] => simp [u16Union]
  | x :: xs, y :: ys =>
    have hxs' := hxs
    have hys' := hys
    rw [u16Sorted_cons] at hxs hys
    unfold u16Union
    split
    · simp only [List.mem_cons]
      rw [u16Union_mem xs (y :: ys) z hxs.2 hys']
      simp only [List.mem_cons, or_assoc]
    · split
      · simp only [List.mem_cons]
        rw [u16Union_mem (x :: xs) ys z hxs' hys.2]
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
      · rename_i h1 h2
        have hxy := u16_eq_of_not_lt h1 h2
        subst hxy
        simp only [List.mem_cons]
        rw [u16Union_mem xs ys z hxs.2 hys.2]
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

private theorem u16Diff_mem (xs ys : List UInt16) (z : UInt16)
    (hxs : U16Sorted xs) (hys : U16Sorted ys) :
    z ∈ u16Diff xs ys ↔ z ∈ xs ∧ z ∉ ys := by
  match xs, ys with
  | [], _ => simp [u16Diff]
  | x :: xs, [] => simp [u16Diff]
  | x :: xs, y :: ys =>
    have hxs' := hxs
    have hys' := hys
    rw [u16Sorted_cons] at hxs hys
    unfold u16Diff
    split
    · rename_i hxy
      rw [List.mem_cons, List.mem_cons]
      rw [u16Diff_mem xs (y :: ys) z hxs.2 hys']
      constructor
      · rintro (rfl | ⟨hzxs, hnoty⟩)
        · exact ⟨Or.inl rfl, u16_not_mem_of_lt_head hys' hxy⟩
        · exact ⟨Or.inr hzxs, hnoty⟩
      · rintro ⟨rfl | hzxs, hnoty⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzxs, hnoty⟩
    · split
      · rename_i _ hyx
        rw [u16Diff_mem (x :: xs) ys z hxs' hys.2]
        constructor
        · rintro ⟨hzx, hnotys⟩
          refine ⟨hzx, ?_⟩
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | hzys
          · exact u16_not_mem_of_lt_head hxs' hyx hzx
          · exact hnotys hzys
        · rintro ⟨hzx, hnoty⟩
          exact ⟨hzx, fun hzys => hnoty (List.mem_cons_of_mem y hzys)⟩
      · rename_i h1 h2
        have hxy := u16_eq_of_not_lt h1 h2
        subst hxy
        rw [u16Diff_mem xs ys z hxs.2 hys.2]
        constructor
        · rintro ⟨hzxs, hnotys⟩
          refine ⟨List.mem_cons_of_mem x hzxs, ?_⟩
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | hzys
          · exact Nat.lt_irrefl _ (hxs.1 _ hzxs)
          · exact hnotys hzys
        · rintro ⟨hzx, hnoty⟩
          rcases List.mem_cons.mp hzx with rfl | hzxs
          · exact absurd List.mem_cons_self hnoty
          · exact ⟨hzxs, fun hzys => hnoty (List.mem_cons_of_mem x hzys)⟩
termination_by xs.length + ys.length

/-! ### 7.3 Chunk-Level Membership Proofs -/

private theorem bool_eq_of_iff {a b : Bool} (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem chunkAnd_mem (a b : RoaringChunk) (lo : UInt16)
    (ha : RoaringChunkValid a) (hb : RoaringChunkValid b) :
    chunkMem (chunkAnd a b) lo = (chunkMem a lo && chunkMem b lo) := by
  cases a with
  | array xs =>
    cases b with
    | array ys =>
      simp only [chunkAnd, chunkMem]
      apply bool_eq_of_iff
      simp only [List.contains_iff_mem, Bool.and_eq_true]
      exact u16Intersect_mem xs ys lo ha hb
    | bitset wb =>
      simp only [chunkAnd, chunkMem]
      apply bool_eq_of_iff
      simp [List.contains_iff_mem, List.mem_filter]
  | bitset wa =>
    cases b with
    | array ys =>
      simp only [chunkAnd, chunkMem]
      apply bool_eq_of_iff
      simp [List.contains_iff_mem, List.mem_filter, and_comm]
    | bitset wb =>
      simp only [chunkAnd, chunkMem]
      exact bitsetTest_bitsetAnd wa wb ha hb lo

private theorem chunkOr_mem (a b : RoaringChunk) (lo : UInt16)
    (ha : RoaringChunkValid a) (hb : RoaringChunkValid b) :
    chunkMem (chunkOr a b) lo = (chunkMem a lo || chunkMem b lo) := by
  cases a with
  | array xs =>
    cases b with
    | array ys =>
      simp only [chunkOr]
      split
      · simp only [chunkMem]
        apply bool_eq_of_iff
        simp only [List.contains_iff_mem, Bool.or_eq_true]
        exact u16Union_mem xs ys lo ha hb
      · simp only [chunkMem, bitsetTest_arrayToBitset]
        apply bool_eq_of_iff
        simp only [List.contains_iff_mem, Bool.or_eq_true]
        exact u16Union_mem xs ys lo ha hb
    | bitset wb =>
      simp only [chunkOr, chunkMem]
      exact bitsetTest_bitsetSetAll wb hb xs lo
  | bitset wa =>
    cases b with
    | array ys =>
      simp only [chunkOr, chunkMem]
      rw [bitsetTest_bitsetSetAll wa ha ys lo, Bool.or_comm]
    | bitset wb =>
      simp only [chunkOr, chunkMem]
      exact bitsetTest_bitsetOr wa wb ha hb lo

private theorem chunkAndNot_mem (a b : RoaringChunk) (lo : UInt16)
    (ha : RoaringChunkValid a) (hb : RoaringChunkValid b) :
    chunkMem (chunkAndNot a b) lo = (chunkMem a lo && !chunkMem b lo) := by
  cases a with
  | array xs =>
    cases b with
    | array ys =>
      simp only [chunkAndNot, chunkMem]
      apply bool_eq_of_iff
      simp only [List.contains_iff_mem, Bool.and_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq]
      exact u16Diff_mem xs ys lo ha hb
    | bitset wb =>
      simp only [chunkAndNot, chunkMem]
      apply bool_eq_of_iff
      simp [List.contains_iff_mem, List.mem_filter]
  | bitset wa =>
    cases b with
    | array ys =>
      simp only [chunkAndNot, chunkMem]
      rw [bitsetTest_bitsetClearAll wa ha ys lo, Bool.and_comm]
    | bitset wb =>
      simp only [chunkAndNot, chunkMem]
      exact bitsetTest_bitsetAndNot wa wb ha hb lo

/-! ### 7.4 Bitmap-Level Membership Proofs (`roaringAnd_mem`, `roaringOr_mem`, `roaringAndNot_mem`) -/

private theorem u32_eq_of_not_lt {x y : UInt32} (h1 : ¬ x < y) (h2 : ¬ y < x) : x = y := by
  have h1' : ¬ x.toNat < y.toNat := h1
  have h2' : ¬ y.toNat < x.toNat := h2
  have hnat : x.toNat = y.toNat := by omega
  exact UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hnat)

private theorem chunksMem_eq_false_of_lt_head {hi k : UInt32} {c : RoaringChunk}
    {rest : List (UInt32 × RoaringChunk)} {lo : UInt16}
    (hs : List.Pairwise (fun a b => a.1 < b.1) ((k, c) :: rest))
    (hlt : hi < k) :
    chunksMem ((k, c) :: rest) hi lo = false := by
  induction rest generalizing k c with
  | nil =>
    have hne : k ≠ hi := fun h => Nat.lt_irrefl _ (h ▸ hlt)
    simp [chunksMem, beq_false_of_ne hne]
  | cons p ps ih =>
    rcases List.pairwise_cons.mp hs with ⟨hltHead, htail⟩
    have hne : k ≠ hi := fun h => Nat.lt_irrefl _ (h ▸ hlt)
    have hltP : hi < p.1 := Nat.lt_trans hlt (hltHead p List.mem_cons_self)
    simp only [chunksMem, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact ih htail hltP

private theorem chunksAnd_mem
    (a b : List (UInt32 × RoaringChunk)) (hi : UInt32) (lo : UInt16)
    (haS : List.Pairwise (fun p q => p.1 < q.1) a)
    (hbS : List.Pairwise (fun p q => p.1 < q.1) b)
    (haV : ∀ p ∈ a, RoaringChunkValid p.2)
    (hbV : ∀ p ∈ b, RoaringChunkValid p.2) :
    chunksMem (chunksAnd a b) hi lo = (chunksMem a hi lo && chunksMem b hi lo) := by
  match a, b with
  | [], _ => simp [chunksAnd, chunksMem]
  | _ :: _, [] => simp [chunksAnd, chunksMem]
  | (k1, c1) :: r1, (k2, c2) :: r2 =>
    have haS' := haS
    have hbS' := hbS
    rcases List.pairwise_cons.mp haS with ⟨_, hr1S⟩
    rcases List.pairwise_cons.mp hbS with ⟨_, hr2S⟩
    have hc1V : RoaringChunkValid c1 := haV (k1, c1) List.mem_cons_self
    have hc2V : RoaringChunkValid c2 := hbV (k2, c2) List.mem_cons_self
    have hr1V : ∀ p ∈ r1, RoaringChunkValid p.2 := fun p hp => haV p (List.mem_cons_of_mem _ hp)
    have hr2V : ∀ p ∈ r2, RoaringChunkValid p.2 := fun p hp => hbV p (List.mem_cons_of_mem _ hp)
    unfold chunksAnd
    split
    · rename_i h12
      rw [chunksAnd_mem r1 ((k2, c2) :: r2) hi lo hr1S hbS' hr1V hbV]
      by_cases hk : k1 = hi
      · subst hk
        have hfalse : chunksMem ((k2, c2) :: r2) k1 lo = false :=
          chunksMem_eq_false_of_lt_head hbS' h12
        rw [hfalse]
        simp
      · simp [chunksMem, beq_false_of_ne hk]
    · split
      · rename_i _ h21
        rw [chunksAnd_mem ((k1, c1) :: r1) r2 hi lo haS' hr2S haV hr2V]
        by_cases hk : k2 = hi
        · subst hk
          have hfalse : chunksMem ((k1, c1) :: r1) k2 lo = false :=
            chunksMem_eq_false_of_lt_head haS' h21
          rw [hfalse]
          simp
        · simp [chunksMem, beq_false_of_ne hk]
      · rename_i h1 h2
        have hkeq := u32_eq_of_not_lt h1 h2
        subst hkeq
        by_cases hk : k1 = hi
        · subst hk
          simp only [chunksMem, beq_self_eq_true, ↓reduceIte]
          exact chunkAnd_mem c1 c2 lo hc1V hc2V
        · simp only [chunksMem, beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
          exact chunksAnd_mem r1 r2 hi lo hr1S hr2S hr1V hr2V
termination_by a.length + b.length

private theorem chunksOr_mem
    (a b : List (UInt32 × RoaringChunk)) (hi : UInt32) (lo : UInt16)
    (haS : List.Pairwise (fun p q => p.1 < q.1) a)
    (hbS : List.Pairwise (fun p q => p.1 < q.1) b)
    (haV : ∀ p ∈ a, RoaringChunkValid p.2)
    (hbV : ∀ p ∈ b, RoaringChunkValid p.2) :
    chunksMem (chunksOr a b) hi lo = (chunksMem a hi lo || chunksMem b hi lo) := by
  match a, b with
  | [], b => simp [chunksOr, chunksMem]
  | (k1, c1) :: r1, [] => simp [chunksOr, chunksMem]
  | (k1, c1) :: r1, (k2, c2) :: r2 =>
    have haS' := haS
    have hbS' := hbS
    rcases List.pairwise_cons.mp haS with ⟨_, hr1S⟩
    rcases List.pairwise_cons.mp hbS with ⟨_, hr2S⟩
    have hc1V : RoaringChunkValid c1 := haV (k1, c1) List.mem_cons_self
    have hc2V : RoaringChunkValid c2 := hbV (k2, c2) List.mem_cons_self
    have hr1V : ∀ p ∈ r1, RoaringChunkValid p.2 := fun p hp => haV p (List.mem_cons_of_mem _ hp)
    have hr2V : ∀ p ∈ r2, RoaringChunkValid p.2 := fun p hp => hbV p (List.mem_cons_of_mem _ hp)
    unfold chunksOr
    split
    · rename_i h12
      by_cases hk : k1 = hi
      · subst hk
        have hfalse : chunksMem ((k2, c2) :: r2) k1 lo = false :=
          chunksMem_eq_false_of_lt_head hbS' h12
        rw [hfalse]
        simp [chunksMem]
      · simp only [chunksMem, beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
        exact chunksOr_mem r1 ((k2, c2) :: r2) hi lo hr1S hbS' hr1V hbV
    · split
      · rename_i _ h21
        by_cases hk : k2 = hi
        · subst hk
          have hfalse : chunksMem ((k1, c1) :: r1) k2 lo = false :=
            chunksMem_eq_false_of_lt_head haS' h21
          rw [hfalse]
          simp [chunksMem]
        · simp only [chunksMem, beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
          exact chunksOr_mem ((k1, c1) :: r1) r2 hi lo haS' hr2S haV hr2V
      · rename_i h1 h2
        have hkeq := u32_eq_of_not_lt h1 h2
        subst hkeq
        by_cases hk : k1 = hi
        · subst hk
          simp only [chunksMem, beq_self_eq_true, ↓reduceIte]
          exact chunkOr_mem c1 c2 lo hc1V hc2V
        · simp only [chunksMem, beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
          exact chunksOr_mem r1 r2 hi lo hr1S hr2S hr1V hr2V
termination_by a.length + b.length

private theorem chunksAndNot_mem
    (a b : List (UInt32 × RoaringChunk)) (hi : UInt32) (lo : UInt16)
    (haS : List.Pairwise (fun p q => p.1 < q.1) a)
    (hbS : List.Pairwise (fun p q => p.1 < q.1) b)
    (haV : ∀ p ∈ a, RoaringChunkValid p.2)
    (hbV : ∀ p ∈ b, RoaringChunkValid p.2) :
    chunksMem (chunksAndNot a b) hi lo = (chunksMem a hi lo && !chunksMem b hi lo) := by
  match a, b with
  | [], _ => simp [chunksAndNot, chunksMem]
  | (k1, c1) :: r1, [] => simp [chunksAndNot, chunksMem]
  | (k1, c1) :: r1, (k2, c2) :: r2 =>
    have haS' := haS
    have hbS' := hbS
    rcases List.pairwise_cons.mp haS with ⟨_, hr1S⟩
    rcases List.pairwise_cons.mp hbS with ⟨_, hr2S⟩
    have hc1V : RoaringChunkValid c1 := haV (k1, c1) List.mem_cons_self
    have hc2V : RoaringChunkValid c2 := hbV (k2, c2) List.mem_cons_self
    have hr1V : ∀ p ∈ r1, RoaringChunkValid p.2 := fun p hp => haV p (List.mem_cons_of_mem _ hp)
    have hr2V : ∀ p ∈ r2, RoaringChunkValid p.2 := fun p hp => hbV p (List.mem_cons_of_mem _ hp)
    unfold chunksAndNot
    split
    · rename_i h12
      by_cases hk : k1 = hi
      · subst hk
        have hfalse : chunksMem ((k2, c2) :: r2) k1 lo = false :=
          chunksMem_eq_false_of_lt_head hbS' h12
        rw [hfalse]
        simp [chunksMem]
      · simp only [chunksMem, beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
        exact chunksAndNot_mem r1 ((k2, c2) :: r2) hi lo hr1S hbS' hr1V hbV
    · split
      · rename_i _ h21
        rw [chunksAndNot_mem ((k1, c1) :: r1) r2 hi lo haS' hr2S haV hr2V]
        by_cases hk : k2 = hi
        · subst hk
          have hfalse : chunksMem ((k1, c1) :: r1) k2 lo = false :=
            chunksMem_eq_false_of_lt_head haS' h21
          rw [hfalse]
          simp
        · simp [chunksMem, beq_false_of_ne hk]
      · rename_i h1 h2
        have hkeq := u32_eq_of_not_lt h1 h2
        subst hkeq
        by_cases hk : k1 = hi
        · subst hk
          simp only [chunksMem, beq_self_eq_true, ↓reduceIte]
          exact chunkAndNot_mem c1 c2 lo hc1V hc2V
        · simp only [chunksMem, beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
          exact chunksAndNot_mem r1 r2 hi lo hr1S hr2S hr1V hr2V
termination_by a.length + b.length

/-- Formal membership soundness of `roaringAnd` (`a ∩ b`). -/
theorem roaringAnd_mem (a b : RoaringBitmap) (x : Nat)
    (ha : RoaringValid a) (hb : RoaringValid b) :
    roaringMem (roaringAnd a b) x = (roaringMem a x && roaringMem b x) :=
  chunksAnd_mem a.chunks b.chunks (UInt32.ofNat (x / 65536)) (UInt16.ofNat (x % 65536))
    ha.1 hb.1 ha.2 hb.2

/-- Formal membership soundness of `roaringOr` (`a ∪ b`). -/
theorem roaringOr_mem (a b : RoaringBitmap) (x : Nat)
    (ha : RoaringValid a) (hb : RoaringValid b) :
    roaringMem (roaringOr a b) x = (roaringMem a x || roaringMem b x) :=
  chunksOr_mem a.chunks b.chunks (UInt32.ofNat (x / 65536)) (UInt16.ofNat (x % 65536))
    ha.1 hb.1 ha.2 hb.2

/-- Formal membership soundness of `roaringAndNot` (`a \ b`). -/
theorem roaringAndNot_mem (a b : RoaringBitmap) (x : Nat)
    (ha : RoaringValid a) (hb : RoaringValid b) :
    roaringMem (roaringAndNot a b) x = (roaringMem a x && !roaringMem b x) :=
  chunksAndNot_mem a.chunks b.chunks (UInt32.ofNat (x / 65536)) (UInt16.ofNat (x % 65536))
    ha.1 hb.1 ha.2 hb.2

/-! ## 8. Real POSIX On-Disk Roaring GIN Index (`PosixRoaringGin`) -/

/-- Durable on-disk Roaring Bitmap GIN inverted index backed by `PosixBTree`.
    Stores compact `"CLRB"`-framed Roaring Bitmaps directly inside B+Tree leaf pages
    for 64-doc-per-instruction bitwise `AND` / `AND-NOT` / `OR` index evaluation. -/
structure PosixRoaringGin where
  tree : PosixBTree

/-- Open or create an on-disk `PosixRoaringGin` at `<dir>/<name>.{btree,meta}`. -/
def PosixRoaringGin.openOrCreate (dir : System.FilePath) (name : String) : IO PosixRoaringGin := do
  let tree ← PosixBTree.openOrCreate dir name
  return { tree }

/-- Bulk-load `(token, docId)` pairs into `gin`: groups by `token`, sorts each posting list,
    builds a `RoaringBitmap` via `roaringOfSorted`, encodes with `encodeRoaring`, and commits
    durably via `PosixBTree.bulkLoadCommit`. -/
def PosixRoaringGin.bulkLoadCommit (gin : PosixRoaringGin) (pairs : Array (Int × Nat))
    (epoch : Nat) : IO PosixRoaringGin := do
  let mut grouped : Std.HashMap Int (Array Nat) := Std.HashMap.emptyWithCapacity 0
  for (tok, docId) in pairs do
    match grouped.get? tok with
    | some arr => grouped := grouped.insert tok (arr.push docId)
    | none => grouped := grouped.insert tok #[docId]
  let mut entries : Array (Int × ByteArray) := Array.emptyWithCapacity grouped.size
  for (tok, docIds) in grouped.toList do
    let sortedIds := (docIds.qsort (· < ·)).toList
    let rb := roaringOfSorted sortedIds
    entries := entries.push (tok, encodeRoaring rb)
  let tree' ← gin.tree.bulkLoadCommit entries epoch
  return { tree := tree' }

/-- Look up and decode the `RoaringBitmap` for `token` from POSIX disk. -/
def PosixRoaringGin.lookup (gin : PosixRoaringGin) (token : Int) : IO RoaringBitmap := do
  match ← gin.tree.lookup token with
  | none => return RoaringBitmap.empty
  | some bytes =>
    match decodeRoaring bytes with
    | .ok rb => return rb
    | .error err =>
      throw (IO.userError s!"PosixRoaringGin.lookup decode error for token {token}: {err}")

/-- Conjunctive Roaring GIN query (`t1 ∧ t2`) using verified `roaringAnd`. -/
def PosixRoaringGin.queryAnd (gin : PosixRoaringGin) (t1 t2 : Int) : IO RoaringBitmap := do
  let r1 ← gin.lookup t1
  let r2 ← gin.lookup t2
  return roaringAnd r1 r2

/-- Difference Roaring GIN query (`tPos ∧ ¬tNeg`) using verified `roaringAndNot`. -/
def PosixRoaringGin.queryAndNot (gin : PosixRoaringGin) (tPos tNeg : Int) : IO RoaringBitmap := do
  let rPos ← gin.lookup tPos
  let rNeg ← gin.lookup tNeg
  return roaringAndNot rPos rNeg

/-- Disjunctive Roaring GIN query (`t1 ∨ t2`) using verified `roaringOr`. -/
def PosixRoaringGin.queryOr (gin : PosixRoaringGin) (t1 t2 : Int) : IO RoaringBitmap := do
  let r1 ← gin.lookup t1
  let r2 ← gin.lookup t2
  return roaringOr r1 r2

/-- Close the underlying `PosixBTree` file descriptor. -/
def PosixRoaringGin.close (gin : PosixRoaringGin) : IO Unit :=
  gin.tree.close

end CypherLean.Distributed
