import CypherLean.Distributed.Storage

/-!
# Verified Copy-on-Write (CoW) On-Disk B+Tree

Pure Lean 4 (no Mathlib, zero `sorry`) implementation and formal verification of:
1. On-disk CoW B+Tree page model (`PageStore`, `BNode`) with a verified framed binary
   page codec (`encodeBNode`, `decodeBNode`, magic `"CLBT"`, FNV-1a 64-bit checksum).
2. Real B+Tree operations: `btreeLookup`, `btreeRangeScan`, O(N) bottom-up
   `btreeBulkLoad`, and CoW path-copying `btreeInsert` with leaf splitting.
3. Formal correctness and crash-safety proofs:
   - `decodeBNode_encodeBNode`
   - `PageStore.read_append_self`, `PageStore.read_append_lt`
   - `validBTree_mono_append`, `btree_cow_crash_safe`
   - `btreeLookup_sound`
   - `leafInsert_lookup_self`, `leafInsert_lookup_ne`, `leafInsert_sorted`
   - `btreeInsert_sound`
-/

namespace CypherLean.Distributed

/-! ## 1. On-Disk CoW B+Tree Page Model & Verified Binary Codec -/

/-- Append-only page store representing a `.btree` file where page ID `pid : Nat`
    maps to the `pid`-th page frame. -/
abbrev PageStore := Array ByteArray

instance : Repr ByteArray where
  reprPrec ba n := reprPrec ba.data.toList n

instance : DecidableEq ByteArray := fun a b =>
  match decEq a.data b.data with
  | isTrue h => isTrue (by cases a; cases b; simp_all)
  | isFalse h => isFalse (fun hab => h (by cases hab; rfl))

/-- A B+Tree page node: either a sorted leaf of `(key, value)` entries or an
    internal routing node with separator `keys` and child page IDs `children`. -/
inductive BNode where
  | leaf (entries : List (Int × ByteArray))
  | internal (keys : List Int) (children : List Nat)
  deriving Repr, DecidableEq, Inhabited

/-- 4-byte magic header `"CLBT"` for B+Tree pages. -/
def btreeMagic : List UInt8 := [0x43, 0x4C, 0x42, 0x54]

def encodeUInt8 (b : UInt8) : List UInt8 := [b]

def decodeUInt8 : List UInt8 → Except String (UInt8 × List UInt8)
  | [] => .error "unexpected EOF while decoding UInt8"
  | b :: rest => .ok (b, rest)

theorem decodeUInt8_encodeUInt8 (b : UInt8) (rest : List UInt8) :
    decodeUInt8 (encodeUInt8 b ++ rest) = .ok (b, rest) := rfl

def encodeByteArray (ba : ByteArray) : List UInt8 :=
  encodeList encodeUInt8 ba.data.toList

def decodeByteArray (bs : List UInt8) : Except String (ByteArray × List UInt8) := do
  let (bytes, rest) ← decodeList decodeUInt8 bs
  .ok (bytesToByteArray bytes, rest)

theorem bytesToByteArray_data_toList (ba : ByteArray) :
    bytesToByteArray ba.data.toList = ba := by
  cases ba with
  | mk data =>
    cases data with
    | mk l => rfl

theorem decodeByteArray_encodeByteArray (ba : ByteArray) (rest : List UInt8) :
    decodeByteArray (encodeByteArray ba ++ rest) = .ok (ba, rest) := by
  simp only [encodeByteArray, decodeByteArray]
  rw [decodeList_encodeList encodeUInt8 decodeUInt8 decodeUInt8_encodeUInt8 ba.data.toList rest]
  simp only [bind, Except.bind, bytesToByteArray_data_toList]

def encodeLeafEntry (e : Int × ByteArray) : List UInt8 :=
  encodeInt e.1 ++ encodeByteArray e.2

def decodeLeafEntry (bs : List UInt8) : Except String ((Int × ByteArray) × List UInt8) := do
  let (k, bs1) ← decodeInt bs
  let (v, bs2) ← decodeByteArray bs1
  .ok ((k, v), bs2)

theorem decodeLeafEntry_encodeLeafEntry (e : Int × ByteArray) (rest : List UInt8) :
    decodeLeafEntry (encodeLeafEntry e ++ rest) = .ok (e, rest) := by
  rcases e with ⟨k, v⟩
  simp only [encodeLeafEntry, List.append_assoc, decodeLeafEntry]
  rw [decodeInt_encodeInt]
  simp only [bind, Except.bind]
  rw [decodeByteArray_encodeByteArray]

def encodeBNodePayload : BNode → List UInt8
  | .leaf entries => 0 :: encodeList encodeLeafEntry entries
  | .internal keys children => 1 :: (encodeList encodeInt keys ++ encodeList encodeNat children)

def decodeBNodePayload : List UInt8 → Except String (BNode × List UInt8)
  | [] => .error "unexpected EOF while decoding BNode"
  | 0 :: rest => do
    let (entries, tail) ← decodeList decodeLeafEntry rest
    .ok (.leaf entries, tail)
  | 1 :: rest => do
    let (keys, bs1) ← decodeList decodeInt rest
    let (children, tail) ← decodeList decodeNat bs1
    .ok (.internal keys children, tail)
  | tag :: _ => .error s!"unknown BNode tag: {tag}"

theorem decodeBNodePayload_encodeBNodePayload (n : BNode) (rest : List UInt8) :
    decodeBNodePayload (encodeBNodePayload n ++ rest) = .ok (n, rest) := by
  cases n with
  | leaf entries =>
    simp only [encodeBNodePayload, List.cons_append, decodeBNodePayload]
    rw [decodeList_encodeList encodeLeafEntry decodeLeafEntry decodeLeafEntry_encodeLeafEntry]
    rfl
  | internal keys children =>
    simp only [encodeBNodePayload, List.cons_append, List.append_assoc, decodeBNodePayload]
    rw [decodeList_encodeList encodeInt decodeInt decodeInt_encodeInt]
    simp only [bind, Except.bind]
    rw [decodeList_encodeList encodeNat decodeNat decodeNat_encodeNat]

/-- Encode a `BNode` into a framed `ByteArray` with magic `"CLBT"` and FNV-1a checksum. -/
def encodeBNode (n : BNode) : ByteArray :=
  encodeFrame btreeMagic (encodeBNodePayload n)

/-- Decode and verify a framed `BNode` page. -/
def decodeBNode (ba : ByteArray) : Except String BNode := do
  let payload ← decodeFrame btreeMagic ba
  let (n, trailing) ← decodeBNodePayload payload
  if trailing.isEmpty then
    .ok n
  else
    .error "trailing bytes in BNode page"

theorem decodeBNode_encodeBNode (n : BNode) :
    decodeBNode (encodeBNode n) = .ok n := by
  simp only [decodeBNode, encodeBNode, decodeFrame_encodeFrame, bind, Except.bind]
  have h := decodeBNodePayload_encodeBNodePayload n []
  rw [List.append_nil] at h
  rw [h]
  rfl

/-! ### CoW Page Store Operations -/

/-- Append a new encoded `BNode` page to `ps`, returning the updated store and its new page ID. -/
def PageStore.append (ps : PageStore) (n : BNode) : PageStore × Nat :=
  (ps.push (encodeBNode n), ps.size)

/-- Read and decode page `pid` from `ps`. -/
def PageStore.read (ps : PageStore) (pid : Nat) : Except String BNode :=
  if h : pid < ps.size then
    decodeBNode ps[pid]
  else
    .error s!"page ID {pid} out of bounds (size={ps.size})"

theorem PageStore.read_append_self (ps : PageStore) (n : BNode) :
    (ps.append n).1.read (ps.append n).2 = .ok n := by
  simp only [PageStore.append, PageStore.read]
  have hlt : ps.size < (ps.push (encodeBNode n)).size := by
    simp [Array.size_push]
  simp only [hlt, ↓reduceDIte]
  rw [Array.getElem_push_eq]
  exact decodeBNode_encodeBNode n

theorem PageStore.read_push_lt (ps : PageStore) (b : ByteArray) (j : Nat) (hj : j < ps.size) :
    PageStore.read (ps.push b) j = ps.read j := by
  simp only [PageStore.read]
  have hj' : j < (ps.push b).size := by
    simp [Array.size_push]
    omega
  simp only [hj, hj', ↓reduceDIte]
  rw [Array.getElem_push_lt hj]

theorem PageStore.read_append_lt (ps : PageStore) (n : BNode) (j : Nat) (hj : j < ps.size) :
    (ps.append n).1.read j = ps.read j :=
  PageStore.read_push_lt ps (encodeBNode n) j hj

/-- `PageStoreExt ps ps'` holds when `ps'` is an append-only extension of `ps`:
    every existing page `j < ps.size` reads identically. -/
def PageStoreExt (ps ps' : PageStore) : Prop :=
  ps.size ≤ ps'.size ∧ ∀ j, j < ps.size → ps'.read j = ps.read j

theorem pageStoreExt_refl (ps : PageStore) : PageStoreExt ps ps :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem pageStoreExt_trans {ps1 ps2 ps3 : PageStore}
    (h12 : PageStoreExt ps1 ps2) (h23 : PageStoreExt ps2 ps3) : PageStoreExt ps1 ps3 := by
  rcases h12 with ⟨hle12, hread12⟩
  rcases h23 with ⟨hle23, hread23⟩
  refine ⟨Nat.le_trans hle12 hle23, fun j hj => ?_⟩
  rw [hread23 j (Nat.lt_of_lt_of_le hj hle12), hread12 j hj]

theorem pageStoreExt_push (ps : PageStore) (b : ByteArray) :
    PageStoreExt ps (ps.push b) := by
  refine ⟨by simp [Array.size_push], fun j hj => PageStore.read_push_lt ps b j hj⟩

theorem pageStoreExt_append_array (ps extra : PageStore) :
    PageStoreExt ps (ps ++ extra) := by
  refine ⟨by simp [Array.size_append], fun j hj => ?_⟩
  simp only [PageStore.read]
  have hj' : j < (ps ++ extra).size := by
    simp [Array.size_append]
    omega
  simp only [hj, hj', ↓reduceDIte]
  rw [Array.getElem_append_left hj]

/-! ## 2. Real B+Tree Operations -/

/-- Route a lookup key `k` through an internal node's separator `keys` and `children`.
    Child `0` covers `k < keys[0]`, child `i` covers `keys[i-1] ≤ k < keys[i]`,
    and the last child covers `keys.last ≤ k`. -/
def routeChild (k : Int) : List Int → List Nat → Option Nat
  | [], [c] => some c
  | sep :: ks, c :: cs =>
    if k < sep then some c
    else routeChild k ks cs
  | _, _ => none

/-- Point lookup in a B+Tree rooted at `pid` with `fuel` (typically tree height). -/
def btreeLookup (ps : PageStore) : Nat → Nat → Int → Option ByteArray
  | 0, pid, k =>
    match ps.read pid with
    | .ok (.leaf entries) => entries.lookup k
    | _ => none
  | fuel + 1, pid, k =>
    match ps.read pid with
    | .ok (.leaf entries) => entries.lookup k
    | .ok (.internal keys children) =>
      match routeChild k keys children with
      | some childPid => btreeLookup ps fuel childPid k
      | none => none
    | .error _ => none

/-- Helper to scan only children whose key range overlaps `[lo, hi]`. -/
def scanChildrenAux (scan : Nat → List (Int × ByteArray)) (lo hi : Int) :
    List Int → List Nat → List (Int × ByteArray)
  | [], [c] => scan c
  | sep :: ks, c :: cs =>
    let left := if lo < sep then scan c else []
    let right := if sep ≤ hi then scanChildrenAux scan lo hi ks cs else []
    left ++ right
  | _, _ => []

/-- Range scan returning all `(k, v)` pairs with `lo ≤ k ≤ hi` in ascending key order. -/
def btreeRangeScan (ps : PageStore) : Nat → Nat → Int → Int → List (Int × ByteArray)
  | 0, pid, lo, hi =>
    match ps.read pid with
    | .ok (.leaf entries) => entries.filter (fun p => decide (lo ≤ p.1 ∧ p.1 ≤ hi))
    | _ => []
  | fuel + 1, pid, lo, hi =>
    match ps.read pid with
    | .ok (.leaf entries) => entries.filter (fun p => decide (lo ≤ p.1 ∧ p.1 ≤ hi))
    | .ok (.internal keys children) =>
      scanChildrenAux (fun c => btreeRangeScan ps fuel c lo hi) lo hi keys children
    | .error _ => []

/-! ### Bottom-Up O(N) Bulk Loader -/

/-- Partition a list into contiguous chunks of size `cap` (`cap ≥ 1`). -/
def chunkList {α : Type} (cap : Nat) (hcap : 0 < cap) : List α → List (List α)
  | [] => []
  | a :: as =>
    let xs := a :: as
    let chunk := xs.take cap
    let rest := xs.drop cap
    chunk :: chunkList cap hcap rest
termination_by xs => xs.length
decreasing_by
  simp only [xs, List.length_drop, List.length_cons]
  omega

/-- Write one level of leaf chunks into `ps`, returning `(ps', level)` where each
    entry of `level` is `(pageId, firstKeyOfSubtree)`. -/
def buildLeafLevel (ps : PageStore) : List (List (Int × ByteArray)) → PageStore × List (Nat × Int)
  | [] => (ps, [])
  | chunk :: rest =>
    let (ps1, pid) := ps.append (.leaf chunk)
    let firstKey := match chunk with | (k, _) :: _ => k | [] => 0
    let (ps2, tail) := buildLeafLevel ps1 rest
    (ps2, (pid, firstKey) :: tail)

/-- Write one level of internal nodes from chunked `(childPid, firstKey)` groups. -/
def buildInternalLevel (ps : PageStore) : List (List (Nat × Int)) → PageStore × List (Nat × Int)
  | [] => (ps, [])
  | group :: rest =>
    let children := group.map Prod.fst
    let keys := (group.tail).map Prod.snd
    let firstKey := match group with | (_, k) :: _ => k | [] => 0
    let (ps1, pid) := ps.append (.internal keys children)
    let (ps2, tail) := buildInternalLevel ps1 rest
    (ps2, (pid, firstKey) :: tail)

private theorem length_buildInternalLevel (ps : PageStore) (groups : List (List (Nat × Int))) :
    (buildInternalLevel ps groups).2.length = groups.length := by
  induction groups generalizing ps with
  | nil => rfl
  | cons g gs ih =>
    simp only [buildInternalLevel, List.length_cons]
    exact congrArg (· + 1) (ih _)

private theorem length_chunkList_lt {α : Type} (cap : Nat) (hcap : 2 ≤ cap)
    (xs : List α) (hlen : 2 ≤ xs.length) :
    (chunkList cap (by omega) xs).length < xs.length := by
  match xs with
  | [] => simp at hlen
  | x :: xs' =>
    unfold chunkList
    simp only [List.length_cons]
    have hdropLen : ((x :: xs').drop cap).length = xs'.length + 1 - cap := by
      simp [List.length_drop]
    by_cases hrem : ((x :: xs').drop cap).length < 2
    · -- Remaining list has 0 or 1 elements, so chunkList produces at most 1 more chunk
      match hdrop : (x :: xs').drop cap with
      | [] =>
        simp only [chunkList, List.length_nil]
        simp only [List.length_cons] at hlen
        omega
      | [y] =>
        have h1 : (chunkList cap (by omega) [y]).length = 1 := by
          unfold chunkList
          have : ([y].drop cap) = [] := by
            simp [List.drop_eq_nil_iff]
            omega
          simp [this, chunkList]
        rw [h1]
        have : xs'.length + 1 > cap := by
          have : ((x :: xs').drop cap).length = 1 := by rw [hdrop]; rfl
          omega
        omega
      | y :: z :: zs =>
        rw [hdrop] at hrem
        simp only [List.length_cons] at hrem
        omega
    · have ih := length_chunkList_lt cap hcap ((x :: xs').drop cap) (by omega)
      omega
termination_by xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Repeatedly build internal levels bottom-up until a single root remains. -/
def buildLevels (ps : PageStore) (intCap : Nat) (hcap : 2 ≤ intCap)
    (level : List (Nat × Int)) (height : Nat) : PageStore × Nat × Nat :=
  match level with
  | [] =>
    let (ps', root) := ps.append (.leaf [])
    (ps', root, height)
  | [(root, _)] => (ps, root, height)
  | a :: b :: rest =>
    let lvl := a :: b :: rest
    let groups := chunkList intCap (by omega) lvl
    let res := buildInternalLevel ps groups
    buildLevels res.1 intCap hcap res.2 (height + 1)
termination_by level.length
decreasing_by
  simp only [res, groups, length_buildInternalLevel]
  exact length_chunkList_lt intCap hcap lvl (by simp [lvl])

/-- Build a balanced multi-level B+Tree bottom-up in O(N) from sorted `entries`,
    returning `(ps', rootPid, height)`. -/
def btreeBulkLoad (ps : PageStore) (entries : List (Int × ByteArray))
    (leafCap : Nat := 64) (intCap : Nat := 64) : PageStore × Nat × Nat :=
  let lc := max 1 leafCap
  let ic := max 2 intCap
  match entries with
  | [] =>
    let (ps', root) := ps.append (.leaf [])
    (ps', root, 0)
  | _ =>
    let chunks := chunkList lc (by omega) entries
    let (ps1, leafLevel) := buildLeafLevel ps chunks
    buildLevels ps1 ic (by omega) leafLevel 0

/-! ### CoW Path-Copying Insert with Leaf Splitting -/

/-- Insert `(k, v)` into a sorted leaf entry list (updating existing `k` in place). -/
def leafInsert (k : Int) (v : ByteArray) : List (Int × ByteArray) → List (Int × ByteArray)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k < k' then (k, v) :: (k', v') :: rest
    else if k == k' then (k, v) :: rest
    else (k', v') :: leafInsert k v rest

/-- Result of inserting into a B+Tree subtree: either a single replacement page ID
    or a split into `(leftPid, sepKey, rightPid)`. -/
inductive InsertResult where
  | single (pid : Nat)
  | split (leftPid : Nat) (sepKey : Int) (rightPid : Nat)
  deriving Repr, DecidableEq

/-- Helper for CoW path-copying insertion into an internal node's child list. -/
def insertIntoChildren
    (ins : Nat → PageStore × InsertResult) (ps : PageStore) (k : Int) :
    List Int → List Nat → PageStore × List Int × List Nat
  | [], [c] =>
    match ins c with
    | (ps', .single c') => (ps', [], [c'])
    | (ps', .split l sep r) => (ps', [sep], [l, r])
  | sep :: ks, c :: cs =>
    if k < sep then
      match ins c with
      | (ps', .single c') => (ps', sep :: ks, c' :: cs)
      | (ps', .split l sep' r) => (ps', sep' :: sep :: ks, l :: r :: cs)
    else
      let (ps', ks', cs') := insertIntoChildren ins ps k ks cs
      (ps', sep :: ks', c :: cs')
  | ks, cs => (ps, ks, cs)

/-- Recursive CoW insert returning either a replacement page or a split pair. -/
def btreeInsertAux (ps : PageStore) :
    Nat → Nat → Int → ByteArray → Nat → PageStore × InsertResult
  | 0, pid, k, v, maxLeaf =>
    match ps.read pid with
    | .ok (.leaf entries) =>
      let entries' := leafInsert k v entries
      if entries'.length > maxLeaf ∧ 2 ≤ entries'.length then
        let mid := entries'.length / 2
        let left := entries'.take mid
        let right := entries'.drop mid
        match right with
        | (sepKey, _) :: _ =>
          let (ps1, lPid) := ps.append (.leaf left)
          let (ps2, rPid) := ps1.append (.leaf right)
          (ps2, .split lPid sepKey rPid)
        | [] =>
          let (ps1, newPid) := ps.append (.leaf entries')
          (ps1, .single newPid)
      else
        let (ps1, newPid) := ps.append (.leaf entries')
        (ps1, .single newPid)
    | _ => (ps, .single pid)
  | fuel + 1, pid, k, v, maxLeaf =>
    match ps.read pid with
    | .ok (.leaf entries) =>
      let entries' := leafInsert k v entries
      if entries'.length > maxLeaf ∧ 2 ≤ entries'.length then
        let mid := entries'.length / 2
        let left := entries'.take mid
        let right := entries'.drop mid
        match right with
        | (sepKey, _) :: _ =>
          let (ps1, lPid) := ps.append (.leaf left)
          let (ps2, rPid) := ps1.append (.leaf right)
          (ps2, .split lPid sepKey rPid)
        | [] =>
          let (ps1, newPid) := ps.append (.leaf entries')
          (ps1, .single newPid)
      else
        let (ps1, newPid) := ps.append (.leaf entries')
        (ps1, .single newPid)
    | .ok (.internal keys children) =>
      let (ps1, keys', children') :=
        insertIntoChildren (fun c => btreeInsertAux ps fuel c k v maxLeaf) ps k keys children
      let (ps2, newPid) := ps1.append (.internal keys' children')
      (ps2, .single newPid)
    | .error _ => (ps, .single pid)

/-- CoW path-copying B+Tree insert with leaf splitting when `entries.length > maxLeaf`.
    Returns `(ps', newRootPid)`. -/
def btreeInsert (ps : PageStore) (fuel : Nat) (pid : Nat)
    (k : Int) (v : ByteArray) (maxLeaf : Nat := 64) : PageStore × Nat :=
  match btreeInsertAux ps fuel pid k v maxLeaf with
  | (ps', .single root') => (ps', root')
  | (ps', .split lPid sepKey rPid) =>
    ps'.append (.internal [sepKey] [lPid, rPid])

/-! ## 3. Formal Correctness & Crash-Safety Proofs -/

/-- A list of `(Int, ByteArray)` entries is strictly sorted by ascending key. -/
def SortedEntries (es : List (Int × ByteArray)) : Prop :=
  List.Pairwise (fun a b => a.1 < b.1) es

/-- Structural validity of an internal node's `(keys, children)` given child validity predicate `P`. -/
def ValidChildrenOf (P : Nat → List (Int × ByteArray) → Prop) :
    List Int → List Nat → List (Int × ByteArray) → Prop
  | [], [c], es => P c es
  | sep :: ks, c :: cs, es =>
    ∃ esL esR, es = esL ++ esR ∧
      P c esL ∧
      ValidChildrenOf P ks cs esR ∧
      (∀ p ∈ esL, p.1 < sep) ∧
      (∀ p ∈ esR, sep ≤ p.1)
  | _, _, _ => False

/-- `ValidBTree ps h pid es` asserts that `(h, pid)` in `ps` is a well-formed B+Tree of height `h`
    whose exact abstract sorted key-value contents are `es`:
    - every reachable page ID is `< ps.size`,
    - every leaf has strictly sorted entries,
    - every internal node's separator keys partition its children's key ranges. -/
def ValidBTree (ps : PageStore) : Nat → Nat → List (Int × ByteArray) → Prop
  | 0, pid, es =>
    pid < ps.size ∧ ps.read pid = .ok (.leaf es) ∧ SortedEntries es
  | h + 1, pid, es =>
    pid < ps.size ∧
    ∃ keys children,
      ps.read pid = .ok (.internal keys children) ∧
      ValidChildrenOf (ValidBTree ps h) keys children es

/-! ### Monotonicity & CoW Crash-Safety -/

private theorem validChildrenOf_mono {P Q : Nat → List (Int × ByteArray) → Prop}
    (hPQ : ∀ c es, P c es → Q c es) :
    ∀ keys children es, ValidChildrenOf P keys children es → ValidChildrenOf Q keys children es
  | [], [c], es, h => hPQ c es h
  | _ :: ks, c :: cs, _, ⟨esL, esR, heq, hL, hR, hlt, hge⟩ =>
    ⟨esL, esR, heq, hPQ c esL hL, validChildrenOf_mono hPQ ks cs esR hR, hlt, hge⟩
  | [], [], _, h => False.elim h
  | [], _ :: _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h

theorem validBTree_mono_ext {ps ps' : PageStore} (hext : PageStoreExt ps ps') :
    ∀ h pid es, ValidBTree ps h pid es → ValidBTree ps' h pid es
  | 0, pid, es, ⟨hlt, hread, hsorted⟩ => by
    rcases hext with ⟨hle, hreadEq⟩
    exact ⟨Nat.lt_of_lt_of_le hlt hle, by rw [hreadEq pid hlt]; exact hread, hsorted⟩
  | h + 1, pid, es, ⟨hlt, keys, children, hread, hch⟩ => by
    rcases hext with ⟨hle, hreadEq⟩
    refine ⟨Nat.lt_of_lt_of_le hlt hle, keys, children, ?_, ?_⟩
    · rw [hreadEq pid hlt]; exact hread
    · exact validChildrenOf_mono (fun c es' hc => validBTree_mono_ext ⟨hle, hreadEq⟩ h c es' hc)
        keys children es hch

/-- Appending any new CoW page `b` to `ps` preserves `ValidBTree` for every existing root. -/
theorem validBTree_mono_append (ps : PageStore) (b : ByteArray) (h pid : Nat)
    (es : List (Int × ByteArray)) (hvalid : ValidBTree ps h pid es) :
    ValidBTree (ps.push b) h pid es :=
  validBTree_mono_ext (pageStoreExt_push ps b) h pid es hvalid

/-! ### Lookup Soundness -/

private theorem lookup_append (esL esR : List (Int × ByteArray)) (k : Int) :
    (esL ++ esR).lookup k =
      match esL.lookup k with
      | some v => some v
      | none => esR.lookup k := by
  induction esL with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k', v'⟩
    simp only [List.cons_append, List.lookup]
    cases (k == k') <;> simp [ih]

private theorem lookup_eq_none_of_forall_ne (es : List (Int × ByteArray)) (k : Int)
    (hne : ∀ p ∈ es, p.1 ≠ k) : es.lookup k = none := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k', v'⟩
    have h1 : k' ≠ k := hne (k', v') (by simp)
    have hbeq : (k == k') = false := beq_eq_false_iff_ne.mpr (Ne.symm h1)
    simp only [List.lookup, hbeq]
    exact ih (fun q hq => hne q (by simp [hq]))

private theorem routeChild_lookup (ps : PageStore) (h fuel : Nat) (k : Int)
    (hsub : ∀ c es', ValidBTree ps h c es' → btreeLookup ps fuel c k = es'.lookup k) :
    ∀ keys children es, ValidChildrenOf (ValidBTree ps h) keys children es →
      (match routeChild k keys children with
       | some childPid => btreeLookup ps fuel childPid k
       | none => none) = es.lookup k
  | [], [c], es, hc => by
    simp only [routeChild]
    exact hsub c es hc
  | sep :: ks, c :: cs, es, ⟨esL, esR, heq, hL, hR, hlt, hge⟩ => by
    subst heq
    simp only [routeChild]
    by_cases hklt : k < sep
    · simp only [hklt, ↓reduceIte]
      rw [hsub c esL hL, lookup_append]
      have hnone : esR.lookup k = none :=
        lookup_eq_none_of_forall_ne esR k (fun p hp => by have := hge p hp; omega)
      cases esL.lookup k <;> simp [hnone]
    · simp only [hklt, ↓reduceIte]
      have hnone : esL.lookup k = none :=
        lookup_eq_none_of_forall_ne esL k (fun p hp => by have := hlt p hp; omega)
      rw [lookup_append, hnone]
      exact routeChild_lookup ps h fuel k hsub ks cs esR hR
  | [], [], _, h => False.elim h
  | [], _ :: _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h

/-- General lookup soundness: for any `fuel ≥ h`, `btreeLookup` agrees with `es.lookup`. -/
theorem btreeLookup_sound_ge (ps : PageStore) :
    ∀ h fuel pid es, h ≤ fuel → ValidBTree ps h pid es →
      ∀ k, btreeLookup ps fuel pid k = es.lookup k
  | 0, 0, pid, es, _, ⟨_, hread, _⟩, k => by
    simp [btreeLookup, hread]
  | 0, fuel + 1, pid, es, _, ⟨_, hread, _⟩, k => by
    simp [btreeLookup, hread]
  | h + 1, 0, _, _, hle, _, _ => by omega
  | h + 1, fuel + 1, pid, es, hle, ⟨_, keys, children, hread, hch⟩, k => by
    simp only [btreeLookup, hread]
    exact routeChild_lookup ps h fuel k
      (fun c es' hc => btreeLookup_sound_ge ps h fuel c es' (by omega) hc k)
      keys children es hch

/-- Lookup soundness: if `ValidBTree ps h pid es`, then `btreeLookup ps h pid k = es.lookup k`. -/
theorem btreeLookup_sound (ps : PageStore) (h pid : Nat) (es : List (Int × ByteArray))
    (hvalid : ValidBTree ps h pid es) (k : Int) :
    btreeLookup ps h pid k = es.lookup k :=
  btreeLookup_sound_ge ps h h pid es (Nat.le_refl h) hvalid k

/-- CoW crash-safety: appending any number of new pages `newPages` without updating
    the superblock root `oldRoot` leaves `btreeLookup` completely unchanged for every key `k`. -/
theorem btree_cow_crash_safe (ps newPages : PageStore) (h oldRoot : Nat)
    (es : List (Int × ByteArray)) (hvalid : ValidBTree ps h oldRoot es) (k : Int) :
    btreeLookup (ps ++ newPages) h oldRoot k = btreeLookup ps h oldRoot k := by
  have hvalid' := validBTree_mono_ext (pageStoreExt_append_array ps newPages) h oldRoot es hvalid
  rw [btreeLookup_sound _ h oldRoot es hvalid' k, btreeLookup_sound _ h oldRoot es hvalid k]

/-! ### Sorted Leaf Insert Correctness -/

theorem leafInsert_lookup_self (k : Int) (v : ByteArray) (es : List (Int × ByteArray)) :
    (leafInsert k v es).lookup k = some v := by
  induction es with
  | nil =>
    simp [leafInsert, List.lookup]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [leafInsert]
    split
    · simp [List.lookup]
    · split
      · simp [List.lookup]
      · rename_i h1 h2
        have hbeq : (k == k') = false := by
          cases h : (k == k')
          · rfl
          · exact absurd h h2
        simp only [List.lookup, hbeq]
        exact ih

theorem leafInsert_lookup_ne (k k' : Int) (v : ByteArray) (es : List (Int × ByteArray))
    (hne : k' ≠ k) :
    (leafInsert k v es).lookup k' = es.lookup k' := by
  induction es with
  | nil =>
    have hbeq : (k' == k) = false := beq_eq_false_iff_ne.mpr hne
    simp [leafInsert, List.lookup, hbeq]
  | cons p rest ih =>
    rcases p with ⟨kp, vp⟩
    have hbeqK : (k' == k) = false := beq_eq_false_iff_ne.mpr hne
    simp only [leafInsert]
    split
    · simp only [List.lookup, hbeqK]
    · split
      · rename_i h1 h2
        have hkeq : k = kp := beq_iff_eq.mp h2
        subst hkeq
        simp only [List.lookup, hbeqK]
      · simp only [List.lookup]
        cases (k' == kp)
        · exact ih
        · rfl

theorem leafInsert_mem (k : Int) (v : ByteArray) (es : List (Int × ByteArray))
    (p : Int × ByteArray) (hp : p ∈ leafInsert k v es) :
    p = (k, v) ∨ p ∈ es := by
  induction es with
  | nil =>
    simp only [leafInsert, List.mem_singleton] at hp
    exact Or.inl hp
  | cons q rest ih =>
    rcases q with ⟨kq, vq⟩
    simp only [leafInsert] at hp
    split at hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons.mpr hrest)
    · split at hp
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hrest)
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hrest
        · exact Or.inr (List.mem_cons_self)
        · rcases ih hrest with rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hm)

theorem leafInsert_sorted (k : Int) (v : ByteArray) (es : List (Int × ByteArray))
    (hs : SortedEntries es) : SortedEntries (leafInsert k v es) := by
  induction es with
  | nil =>
    simp [SortedEntries, leafInsert]
  | cons p rest ih =>
    rcases p with ⟨kp, vp⟩
    simp only [SortedEntries, List.pairwise_cons] at hs
    rcases hs with ⟨hhead, htail⟩
    simp only [leafInsert]
    split
    · rename_i hlt
      simp only [SortedEntries, List.pairwise_cons]
      refine ⟨?_, hhead, htail⟩
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hmem
      · exact hlt
      · exact Int.lt_trans hlt (hhead q hmem)
    · split
      · rename_i _ heq
        have hkeq : k = kp := beq_iff_eq.mp heq
        subst hkeq
        simp only [SortedEntries, List.pairwise_cons]
        exact ⟨hhead, htail⟩
      · rename_i hnotlt hnoteq
        have hgt : kp < k := by
          have hne : k ≠ kp := fun h => hnoteq (beq_iff_eq.mpr h)
          omega
        simp only [SortedEntries, List.pairwise_cons]
        refine ⟨?_, ih htail⟩
        intro q hq
        rcases leafInsert_mem k v rest q hq with rfl | hmem
        · exact hgt
        · exact hhead q hmem

/-! ### CoW Insert Soundness (Arbitrary Height) -/

private theorem sorted_take (es : List (Int × ByteArray)) (n : Nat)
    (hs : SortedEntries es) : SortedEntries (es.take n) := by
  induction es generalizing n with
  | nil => simp [SortedEntries]
  | cons p rest ih =>
    cases n with
    | zero => simp [SortedEntries]
    | succ m =>
      simp only [SortedEntries, List.pairwise_cons] at hs
      simp only [List.take_succ_cons, SortedEntries, List.pairwise_cons]
      exact ⟨fun q hq => hs.1 q (List.mem_of_mem_take hq), ih m hs.2⟩

private theorem sorted_drop (es : List (Int × ByteArray)) (n : Nat)
    (hs : SortedEntries es) : SortedEntries (es.drop n) := by
  induction es generalizing n with
  | nil => simp [SortedEntries]
  | cons p rest ih =>
    cases n with
    | zero => exact hs
    | succ m =>
      simp only [SortedEntries, List.pairwise_cons] at hs
      simp only [List.drop_succ_cons]
      exact ih m hs.2

private theorem sorted_append_lt {esL esR : List (Int × ByteArray)}
    (hs : SortedEntries (esL ++ esR)) :
    ∀ a ∈ esL, ∀ b ∈ esR, a.1 < b.1 := by
  induction esL with
  | nil => intro _ h; nomatch h
  | cons p rest ih =>
    simp only [List.cons_append, SortedEntries, List.pairwise_cons] at hs
    intro a ha b hb
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hrest
    · exact hs.1 b (List.mem_append_right rest hb)
    · exact ih hs.2 a hrest b hb

private theorem leafInsert_append_left (k : Int) (v : ByteArray)
    (esL esR : List (Int × ByteArray)) (hlt : ∀ p ∈ esR, k < p.1) :
    leafInsert k v (esL ++ esR) = leafInsert k v esL ++ esR := by
  induction esL with
  | nil =>
    cases esR with
    | nil => rfl
    | cons p rest =>
      have hk : k < p.1 := hlt p (by simp)
      simp [leafInsert, hk]
  | cons p rest ih =>
    rcases p with ⟨kp, vp⟩
    simp only [List.cons_append, leafInsert]
    split
    · rfl
    · split
      · rfl
      · simp only [List.cons_append, ih]

private theorem leafInsert_append_right (k : Int) (v : ByteArray)
    (esL esR : List (Int × ByteArray)) (hgt : ∀ p ∈ esL, p.1 < k) :
    leafInsert k v (esL ++ esR) = esL ++ leafInsert k v esR := by
  induction esL with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨kp, vp⟩
    have hpk : kp < k := hgt (kp, vp) (by simp)
    have hnotlt : ¬ (k < kp) := by omega
    have hnoteq : ¬ (k == kp) = true := by
      intro h; have := beq_iff_eq.mp h; omega
    simp only [List.cons_append, leafInsert, hnotlt, hnoteq, ↓reduceIte]
    exact congrArg ((kp, vp) :: ·) (ih (fun q hq => hgt q (by simp [hq])))

private def InsertValid (ps' : PageStore) (h : Nat) (es' : List (Int × ByteArray)) :
    InsertResult → Prop
  | .single newPid => ValidBTree ps' h newPid es'
  | .split lPid sepKey rPid =>
    ∃ esL esR,
      es' = esL ++ esR ∧
      ValidBTree ps' h lPid esL ∧
      ValidBTree ps' h rPid esR ∧
      (∀ p ∈ esL, p.1 < sepKey) ∧
      (∀ p ∈ esR, sepKey ≤ p.1) ∧
      (∃ v0, (sepKey, v0) ∈ esR)

private theorem leafInsertStep_valid (ps : PageStore) (entries : List (Int × ByteArray))
    (k : Int) (v : ByteArray) (maxLeaf : Nat) (hsorted : SortedEntries entries) :
    let entries' := leafInsert k v entries
    let res : PageStore × InsertResult :=
      if entries'.length > maxLeaf ∧ 2 ≤ entries'.length then
        let mid := entries'.length / 2
        let left := entries'.take mid
        let right := entries'.drop mid
        match right with
        | (sepKey, _) :: _ =>
          let (ps1, lPid) := ps.append (.leaf left)
          let (ps2, rPid) := ps1.append (.leaf right)
          (ps2, .split lPid sepKey rPid)
        | [] =>
          let (ps1, newPid) := ps.append (.leaf entries')
          (ps1, .single newPid)
      else
        let (ps1, newPid) := ps.append (.leaf entries')
        (ps1, .single newPid)
    PageStoreExt ps res.1 ∧ InsertValid res.1 0 entries' res.2 := by
  intro entries'
  have hsorted' : SortedEntries entries' := leafInsert_sorted k v entries hsorted
  dsimp only
  split
  · rename_i hsplit
    have hsplitEq : entries'.take (entries'.length / 2) ++ entries'.drop (entries'.length / 2) = entries' :=
      List.take_append_drop (entries'.length / 2) entries'
    cases hright : entries'.drop (entries'.length / 2) with
    | nil =>
      refine ⟨pageStoreExt_push ps _, ?_⟩
      simp only [InsertValid, ValidBTree]
      exact ⟨by simp [PageStore.append, Array.size_push], PageStore.read_append_self ps (.leaf entries'), hsorted'⟩
    | cons hd tl =>
      rcases hd with ⟨sepKey, sepVal⟩
      let left := entries'.take (entries'.length / 2)
      let ps1 := (ps.append (.leaf left)).1
      let lPid := (ps.append (.leaf left)).2
      let ps2 := (ps1.append (.leaf ((sepKey, sepVal) :: tl))).1
      let rPid := (ps1.append (.leaf ((sepKey, sepVal) :: tl))).2
      have hext1 : PageStoreExt ps ps1 := pageStoreExt_push ps _
      have hext2 : PageStoreExt ps1 ps2 := pageStoreExt_push ps1 _
      refine ⟨pageStoreExt_trans hext1 hext2, ?_⟩
      simp only [InsertValid]
      have hleftValid1 : ValidBTree ps1 0 lPid left :=
        ⟨by simp [ps1, lPid, PageStore.append, Array.size_push],
         PageStore.read_append_self ps (.leaf left),
         sorted_take entries' (entries'.length / 2) hsorted'⟩
      have hleftValid2 : ValidBTree ps2 0 lPid left :=
        validBTree_mono_ext hext2 0 lPid left hleftValid1
      have hrightSorted : SortedEntries ((sepKey, sepVal) :: tl) := by
        rw [← hright]
        exact sorted_drop entries' (entries'.length / 2) hsorted'
      have hrightValid2 : ValidBTree ps2 0 rPid ((sepKey, sepVal) :: tl) :=
        ⟨by simp [ps2, rPid, PageStore.append, Array.size_push],
         PageStore.read_append_self ps1 (.leaf ((sepKey, sepVal) :: tl)),
         hrightSorted⟩
      have hconcat : entries' = left ++ ((sepKey, sepVal) :: tl) := by
        rw [← hright, hsplitEq]
      refine ⟨left, (sepKey, sepVal) :: tl, hconcat, hleftValid2, hrightValid2, ?_, ?_, ⟨sepVal, by simp⟩⟩
      · intro p hp
        have hsortedConcat : SortedEntries (left ++ ((sepKey, sepVal) :: tl)) := by
          rw [← hconcat]; exact hsorted'
        exact sorted_append_lt hsortedConcat p hp (sepKey, sepVal) (by simp)
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | htl
        · exact Int.le_refl sepKey
        · simp only [SortedEntries, List.pairwise_cons] at hrightSorted
          exact Int.le_of_lt (hrightSorted.1 p htl)
  · refine ⟨pageStoreExt_push ps _, ?_⟩
    simp only [InsertValid, ValidBTree]
    exact ⟨by simp [PageStore.append, Array.size_push], PageStore.read_append_self ps (.leaf entries'), hsorted'⟩

private theorem insertIntoChildren_valid
    (ps : PageStore) (h : Nat) (k : Int) (v : ByteArray)
    (ins : Nat → PageStore × InsertResult)
    (hins : ∀ c es', ValidBTree ps h c es' →
      PageStoreExt ps (ins c).1 ∧ InsertValid (ins c).1 h (leafInsert k v es') (ins c).2) :
    ∀ keys children es, ValidChildrenOf (ValidBTree ps h) keys children es →
      let res := insertIntoChildren ins ps k keys children
      PageStoreExt ps res.1 ∧
      ValidChildrenOf (ValidBTree res.1 h) res.2.1 res.2.2 (leafInsert k v es)
  | [], [c], es, hc => by
    simp only [insertIntoChildren]
    have ⟨hext, hval⟩ := hins c es hc
    cases hres : ins c with
    | mk ps' ir =>
      rw [hres] at hext hval
      cases ir with
      | single c' =>
        exact ⟨hext, hval⟩
      | split l sep r =>
        rcases hval with ⟨esL, esR, heq, hL, hR, hlt, hge, _⟩
        exact ⟨hext, ⟨esL, esR, heq, hL, hR, hlt, hge⟩⟩
  | sep :: ks, c :: cs, es, ⟨esL, esR, heq, hL, hR, hlt, hge⟩ => by
    subst heq
    simp only [insertIntoChildren]
    split
    · rename_i hklt
      have ⟨hext, hval⟩ := hins c esL hL
      have hR' : ValidChildrenOf (ValidBTree (ins c).1 h) ks cs esR :=
        validChildrenOf_mono (fun c' es' hc' => validBTree_mono_ext hext h c' es' hc') ks cs esR hR
      have hApp : leafInsert k v (esL ++ esR) = leafInsert k v esL ++ esR :=
        leafInsert_append_left k v esL esR (fun p hp => Int.lt_of_lt_of_le hklt (hge p hp))
      have hLlt : ∀ p ∈ leafInsert k v esL, p.1 < sep := by
        intro p hp
        rcases leafInsert_mem k v esL p hp with rfl | hm
        · exact hklt
        · exact hlt p hm
      cases hres : ins c with
      | mk ps' ir =>
        rw [hres] at hext hval hR'
        cases ir with
        | single c' =>
          exact ⟨hext, ⟨leafInsert k v esL, esR, hApp, hval, hR', hLlt, hge⟩⟩
        | split l sep' r =>
          rcases hval with ⟨esL1, esL2, heqL, hL1, hL2, hlt1, hge2, ⟨v0, hsepMem⟩⟩
          have hsep'lt : sep' < sep := by
            have : (sep', v0) ∈ leafInsert k v esL := by rw [heqL]; exact List.mem_append_right esL1 hsepMem
            exact hLlt (sep', v0) this
          have hL2lt : ∀ p ∈ esL2, p.1 < sep := fun p hp =>
            hLlt p (by rw [heqL]; exact List.mem_append_right esL1 hp)
          have hRge' : ∀ p ∈ esL2 ++ esR, sep' ≤ p.1 := by
            intro p hp
            rcases List.mem_append.mp hp with hp2 | hpR
            · exact hge2 p hp2
            · exact Int.le_trans (Int.le_of_lt hsep'lt) (hge p hpR)
          refine ⟨hext, ⟨esL1, esL2 ++ esR, ?_, hL1, ⟨esL2, esR, rfl, hL2, hR', hL2lt, hge⟩, hlt1, hRge'⟩⟩
          rw [hApp, heqL, List.append_assoc]
    · rename_i hknlt
      have ⟨hext, hR'⟩ := insertIntoChildren_valid ps h k v ins hins ks cs esR hR
      have hL' : ValidBTree (insertIntoChildren ins ps k ks cs).1 h c esL :=
        validBTree_mono_ext hext h c esL hL
      have hApp : leafInsert k v (esL ++ esR) = esL ++ leafInsert k v esR :=
        leafInsert_append_right k v esL esR (fun p hp => by have := hlt p hp; omega)
      have hRge : ∀ p ∈ leafInsert k v esR, sep ≤ p.1 := by
        intro p hp
        rcases leafInsert_mem k v esR p hp with rfl | hm
        · omega
        · exact hge p hm
      exact ⟨hext, ⟨esL, leafInsert k v esR, hApp, hL', hR', hlt, hRge⟩⟩
  | [], [], _, h => False.elim h
  | [], _ :: _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h

theorem btreeInsertAux_valid (ps : PageStore) :
    ∀ h pid es k v maxLeaf, ValidBTree ps h pid es →
      let res := btreeInsertAux ps h pid k v maxLeaf
      PageStoreExt ps res.1 ∧ InsertValid res.1 h (leafInsert k v es) res.2
  | 0, pid, es, k, v, maxLeaf, ⟨_, hread, hsorted⟩ => by
    simp only [btreeInsertAux, hread]
    exact leafInsertStep_valid ps es k v maxLeaf hsorted
  | h + 1, pid, es, k, v, maxLeaf, ⟨_, keys, children, hread, hch⟩ => by
    simp only [btreeInsertAux, hread]
    have hins : ∀ c es', ValidBTree ps h c es' →
        PageStoreExt ps (btreeInsertAux ps h c k v maxLeaf).1 ∧
        InsertValid (btreeInsertAux ps h c k v maxLeaf).1 h (leafInsert k v es')
          (btreeInsertAux ps h c k v maxLeaf).2 :=
      fun c es' hc => btreeInsertAux_valid ps h c es' k v maxLeaf hc
    have ⟨hext1, hch1⟩ := insertIntoChildren_valid ps h k v
      (fun c => btreeInsertAux ps h c k v maxLeaf) hins keys children es hch
    let r := insertIntoChildren (fun c => btreeInsertAux ps h c k v maxLeaf) ps k keys children
    have hext2 : PageStoreExt r.1 (r.1.append (.internal r.2.1 r.2.2)).1 :=
      pageStoreExt_push r.1 _
    refine ⟨pageStoreExt_trans hext1 hext2, ?_⟩
    simp only [InsertValid, ValidBTree]
    refine ⟨by simp [PageStore.append, Array.size_push], r.2.1, r.2.2,
      PageStore.read_append_self r.1 (.internal r.2.1 r.2.2), ?_⟩
    exact validChildrenOf_mono (fun c es' hc => validBTree_mono_ext hext2 h c es' hc)
      r.2.1 r.2.2 (leafInsert k v es) hch1

/-- General CoW insert soundness (for any height `h`, with or without leaf/root split):
    after `let (ps', root') := btreeInsert ps h root k v maxLeaf`,
    looking up `k` returns `some v`, and looking up any `k' ≠ k` returns the exact
    previous value `btreeLookup ps h root k'`. -/
theorem btreeInsert_sound (ps : PageStore) (h root : Nat) (es : List (Int × ByteArray))
    (hvalid : ValidBTree ps h root es) (k : Int) (v : ByteArray) (maxLeaf : Nat) :
    let (ps', root') := btreeInsert ps h root k v maxLeaf
    btreeLookup ps' (h + 1) root' k = some v ∧
    ∀ k', k' ≠ k → btreeLookup ps' (h + 1) root' k' = btreeLookup ps h root k' := by
  have ⟨_, hval⟩ := btreeInsertAux_valid ps h root es k v maxLeaf hvalid
  unfold btreeInsert
  cases hres : btreeInsertAux ps h root k v maxLeaf with
  | mk ps1 ir =>
    rw [hres] at hval
    cases ir with
    | single root' =>
      dsimp only
      constructor
      · rw [btreeLookup_sound_ge ps1 h (h + 1) root' (leafInsert k v es) (Nat.le_succ h) hval k]
        exact leafInsert_lookup_self k v es
      · intro k' hne
        rw [btreeLookup_sound_ge ps1 h (h + 1) root' (leafInsert k v es) (Nat.le_succ h) hval k',
            btreeLookup_sound ps h root es hvalid k']
        exact leafInsert_lookup_ne k k' v es hne
    | split lPid sepKey rPid =>
      rcases hval with ⟨esL, esR, heq, hL, hR, hlt, hge, _⟩
      let ps2 := (ps1.append (.internal [sepKey] [lPid, rPid])).1
      let root2 := (ps1.append (.internal [sepKey] [lPid, rPid])).2
      have hext2 : PageStoreExt ps1 ps2 := pageStoreExt_push ps1 _
      have hvalid2 : ValidBTree ps2 (h + 1) root2 (leafInsert k v es) := by
        refine ⟨by simp [ps2, root2, PageStore.append, Array.size_push],
          [sepKey], [lPid, rPid],
          PageStore.read_append_self ps1 (.internal [sepKey] [lPid, rPid]), ?_⟩
        exact ⟨esL, esR, heq,
          validBTree_mono_ext hext2 h lPid esL hL,
          validBTree_mono_ext hext2 h rPid esR hR,
          hlt, hge⟩
      dsimp only
      constructor
      · rw [btreeLookup_sound ps2 (h + 1) root2 (leafInsert k v es) hvalid2 k]
        exact leafInsert_lookup_self k v es
      · intro k' hne
        rw [btreeLookup_sound ps2 (h + 1) root2 (leafInsert k v es) hvalid2 k',
            btreeLookup_sound ps h root es hvalid k']
        exact leafInsert_lookup_ne k k' v es hne

end CypherLean.Distributed
