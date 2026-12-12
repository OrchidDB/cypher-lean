import CypherLean.Distributed.BTree
import CypherLean.Distributed.GinIndex
import CypherLean.Distributed.PosixFFI
import Std.Data.HashMap

/-!
# Real On-Disk POSIX CoW B+Tree & GIN Inverted Index

Durable, Copy-on-Write (CoW) on-disk B+Tree (`PosixBTree`) and Generalized Inverted Index
(`PosixGin`) backed by real POSIX file I/O (`pread`/`pwrite`/`fsync`/`fsyncDir` + atomic `rename`):
- `<basePath>.btree`: 8-byte `"CLBTFILE"` header followed by append-only framed pages
  `[4-byte LE length][encodeBNode node]` (`"CLBT"` magic + FNV-1a 64-bit checksum).
- `<basePath>.meta`: atomic superblock (`"CLSB"` magic + FNV-1a 64-bit checksum) storing
  `(rootOffset, height, fileEnd, pageCount, epoch)`.
- `PosixGin`: stores delta + zig-zag LEB128 posting lists (`encodePostingList`/`decodePostingList`)
  directly inside a `PosixBTree` and answers conjunctive, difference, and disjunctive queries via
  the formally verified `postIntersect`, `postDiff`, `postUnion`, and `postUnionAll`.
-/

namespace CypherLean.Distributed

/-! ## 1. Framing & Superblock Binary Codec -/

/-- 8-byte file header `"CLBTFILE"` written at byte offset 0 of every `.btree` file. -/
def btreeFileHeader : ByteArray :=
  ByteArray.mk #[0x43, 0x4C, 0x42, 0x54, 0x46, 0x49, 0x4C, 0x45]

/-- 4-byte magic header `"CLSB"` for B+Tree superblocks. -/
def superblockMagic : List UInt8 := [0x43, 0x4C, 0x53, 0x42]

/-- Encode a `UInt32` as 4 little-endian bytes. -/
def encodeUInt32LE (v : UInt32) : ByteArray :=
  ByteArray.mk #[
    (v &&& 0xff).toUInt8,
    ((v >>> 8) &&& 0xff).toUInt8,
    ((v >>> 16) &&& 0xff).toUInt8,
    ((v >>> 24) &&& 0xff).toUInt8
  ]

/-- Decode a 4-byte little-endian `UInt32`. -/
def decodeUInt32LE (ba : ByteArray) : Except String UInt32 :=
  if ba.size < 4 then
    .error s!"truncated 4-byte length prefix (got {ba.size} bytes)"
  else
    let b0 := (ba.get! 0).toUInt32
    let b1 := (ba.get! 1).toUInt32
    let b2 := (ba.get! 2).toUInt32
    let b3 := (ba.get! 3).toUInt32
    .ok (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))

/-- On-disk B+Tree superblock metadata persisted atomically in `<path>.meta`. -/
structure BTreeSuperblock where
  rootOffset : UInt64
  height : Nat
  fileEnd : UInt64
  pageCount : Nat
  epoch : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Encode a `BTreeSuperblock` payload with `encodeNat` and wrap with `"CLSB"` + FNV-1a checksum. -/
def encodeSuperblock (sb : BTreeSuperblock) : ByteArray :=
  let payload :=
    encodeNat sb.rootOffset.toNat ++
    encodeNat sb.height ++
    encodeNat sb.fileEnd.toNat ++
    encodeNat sb.pageCount ++
    encodeNat sb.epoch
  encodeFrame superblockMagic payload

/-- Decode and verify a framed `BTreeSuperblock`. -/
def decodeSuperblock (ba : ByteArray) : Except String BTreeSuperblock := do
  let payload ← decodeFrame superblockMagic ba
  let (rootOffNat, bs1) ← decodeNat payload
  let (height, bs2) ← decodeNat bs1
  let (fileEndNat, bs3) ← decodeNat bs2
  let (pageCount, bs4) ← decodeNat bs3
  let (epoch, trailing) ← decodeNat bs4
  if trailing.isEmpty then
    .ok {
      rootOffset := UInt64.ofNat rootOffNat
      height
      fileEnd := UInt64.ofNat fileEndNat
      pageCount
      epoch
    }
  else
    .error "trailing bytes in BTreeSuperblock"

private def concatByteArrays (chunks : Array ByteArray) : ByteArray := Id.run do
  let mut total := 0
  for c in chunks do
    total := total + c.size
  let mut out := ByteArray.emptyWithCapacity total
  for c in chunks do
    out := out ++ c
  return out

private def dedupSortedEntries (sorted : Array (Int × ByteArray)) : Array (Int × ByteArray) := Id.run do
  let mut out : Array (Int × ByteArray) := Array.emptyWithCapacity sorted.size
  for entry in sorted do
    if out.size > 0 then
      let lastIdx := out.size - 1
      if out[lastIdx]!.1 == entry.1 then
        out := out.set! lastIdx entry
      else
        out := out.push entry
    else
      out := out.push entry
  return out

private def dedupSortedInts (sorted : Array Int) : List Int := Id.run do
  let mut out : Array Int := Array.emptyWithCapacity sorted.size
  for x in sorted do
    if out.size > 0 then
      if out[out.size - 1]! != x then
        out := out.push x
    else
      out := out.push x
  return out.toList

/-! ## 2. Real POSIX CoW B+Tree (`PosixBTree`) -/

/-- Durable on-disk Copy-on-Write B+Tree backed by `<basePath>.btree` and `<basePath>.meta`. -/
structure PosixBTree where
  fd : UInt32
  basePath : System.FilePath
  dirPath : System.FilePath
  rootOffset : UInt64
  height : Nat
  fileEnd : UInt64
  pageCount : Nat
  epoch : Nat
  cache : IO.Ref (Std.HashMap UInt64 BNode)

private def btreeFilePath (basePath : System.FilePath) : String :=
  s!"{basePath}.btree"

private def metaFilePath (basePath : System.FilePath) : System.FilePath :=
  s!"{basePath}.meta"

private def metaTmpFilePath (basePath : System.FilePath) : System.FilePath :=
  s!"{basePath}.meta.tmp"

/-- Atomically write `<basePath>.meta.tmp`, `fsync` it, rename to `<basePath>.meta`,
    and `fsync` the containing directory. -/
private def commitSuperblock (bt : PosixBTree) (sb : BTreeSuperblock) : IO Unit := do
  let tmpPath := metaTmpFilePath bt.basePath
  let metaPath := metaFilePath bt.basePath
  let sbBytes := encodeSuperblock sb
  IO.FS.writeBinFile tmpPath sbBytes
  let tmpFd ← Posix.openRW tmpPath.toString
  try
    Posix.fsync tmpFd
  finally
    Posix.close tmpFd
  IO.FS.rename tmpPath metaPath
  Posix.fsyncDir bt.dirPath.toString

/-- Open an existing `PosixBTree` (verifying its `.meta` superblock and starting with an empty
    in-memory page cache) or initialize a new `.btree` file with the 8-byte `"CLBTFILE"` header. -/
def PosixBTree.openOrCreate (dir : System.FilePath) (name : String) : IO PosixBTree := do
  IO.FS.createDirAll dir
  let basePath := dir / name
  let btreePath := btreeFilePath basePath
  let metaPath := metaFilePath basePath
  let fd ← Posix.openRW btreePath
  let cache ← IO.mkRef (Std.HashMap.emptyWithCapacity 0)
  if ← metaPath.pathExists then
    let metaBytes ← IO.FS.readBinFile metaPath
    match decodeSuperblock metaBytes with
    | .error err =>
      Posix.close fd
      throw (IO.userError s!"PosixBTree superblock decode error ({metaPath}): {err}")
    | .ok sb =>
      return {
        fd
        basePath
        dirPath := dir
        rootOffset := sb.rootOffset
        height := sb.height
        fileEnd := sb.fileEnd
        pageCount := sb.pageCount
        epoch := sb.epoch
        cache
      }
  else
    let sz ← Posix.fileSize fd
    if sz < 8 then
      Posix.pwrite fd 0 btreeFileHeader
      Posix.fsync fd
    return {
      fd
      basePath
      dirPath := dir
      rootOffset := 0
      height := 0
      fileEnd := 8
      pageCount := 0
      epoch := 0
      cache
    }

/-- Read and checksum-verify the `BNode` page at byte offset `off`, consulting `bt.cache` first
    and falling back to `Posix.pread` on cache miss. -/
def PosixBTree.readPage (bt : PosixBTree) (off : UInt64) : IO BNode := do
  let m ← bt.cache.get
  if let some node := m.get? off then
    return node
  let lenBytes ← Posix.pread bt.fd off 4
  let len ← match decodeUInt32LE lenBytes with
    | .ok l => pure l
    | .error err => throw (IO.userError s!"PosixBTree.readPage length error at {off}: {err}")
  let pageBytes ← Posix.pread bt.fd (off + 4) len.toUInt64
  if pageBytes.size < len.toNat then
    throw (IO.userError s!"PosixBTree.readPage truncated page at {off}: expected {len}, got {pageBytes.size}")
  let node ← match decodeBNode pageBytes with
    | .ok n => pure n
    | .error err => throw (IO.userError s!"PosixBTree.readPage decode error at {off}: {err}")
  bt.cache.modify (fun c => c.insert off node)
  return node

private def lookupAt (bt : PosixBTree) : Nat → UInt64 → Int → IO (Option ByteArray)
  | 0, off, k => do
    match ← bt.readPage off with
    | .leaf entries => return entries.lookup k
    | .internal _ _ => return none
  | fuel + 1, off, k => do
    match ← bt.readPage off with
    | .leaf entries => return entries.lookup k
    | .internal keys children =>
      match routeChild k keys children with
      | some childOffNat => lookupAt bt fuel (UInt64.ofNat childOffNat) k
      | none => return none

/-- Point lookup for key `k` starting from `bt.rootOffset`. -/
def PosixBTree.lookup (bt : PosixBTree) (k : Int) : IO (Option ByteArray) := do
  if bt.rootOffset == 0 then
    return none
  lookupAt bt bt.height bt.rootOffset k

/-- Bulk-load `entries` into a fresh balanced multi-level CoW B+Tree appended at `bt.fileEnd`,
    flush via `Posix.pwrite` + `Posix.fsync`, and atomically commit `<basePath>.meta` + `fsyncDir`. -/
def PosixBTree.bulkLoadCommit (bt : PosixBTree) (entries : Array (Int × ByteArray))
    (epoch : Nat) (leafCap : Nat := 64) (intCap : Nat := 64) : IO PosixBTree := do
  let sorted := entries.qsort (fun a b => a.1 < b.1)
  let deduped := dedupSortedEntries sorted
  if deduped.isEmpty then
    let sb : BTreeSuperblock := {
      rootOffset := 0
      height := 0
      fileEnd := bt.fileEnd
      pageCount := bt.pageCount
      epoch
    }
    commitSuperblock bt sb
    return { bt with rootOffset := 0, height := 0, epoch }
  let lc := max 1 leafCap
  let ic := max 2 intCap
  let mut curOff : UInt64 := bt.fileEnd
  let mut chunks : Array ByteArray := #[]
  let mut cacheEntries : Array (UInt64 × BNode) := #[]
  let mut newPages : Nat := 0
  -- Build leaf level bottom-up
  let mut level : Array (UInt64 × Int) := #[]
  let mut idx : Nat := 0
  while idx < deduped.size do
    let endIdx := min deduped.size (idx + lc)
    let mut leafList : List (Int × ByteArray) := []
    let mut j := endIdx
    while j > idx do
      j := j - 1
      leafList := deduped[j]! :: leafList
    let firstKey := deduped[idx]!.1
    let node : BNode := .leaf leafList
    let encoded := encodeBNode node
    let pageOff := curOff
    chunks := chunks.push (encodeUInt32LE encoded.size.toUInt32) |>.push encoded
    curOff := curOff + 4 + encoded.size.toUInt64
    cacheEntries := cacheEntries.push (pageOff, node)
    newPages := newPages + 1
    level := level.push (pageOff, firstKey)
    idx := endIdx
  -- Build internal levels bottom-up until a single root remains
  let mut height : Nat := 0
  while level.size > 1 do
    let mut nextLevel : Array (UInt64 × Int) := #[]
    let mut gIdx : Nat := 0
    while gIdx < level.size do
      let gEnd := min level.size (gIdx + ic)
      let mut children : List Nat := []
      let mut keys : List Int := []
      let mut j := gEnd
      while j > gIdx do
        j := j - 1
        let (childOff, sepKey) := level[j]!
        children := childOff.toNat :: children
        if j > gIdx then
          keys := sepKey :: keys
      let firstKey := level[gIdx]!.2
      let node : BNode := .internal keys children
      let encoded := encodeBNode node
      let pageOff := curOff
      chunks := chunks.push (encodeUInt32LE encoded.size.toUInt32) |>.push encoded
      curOff := curOff + 4 + encoded.size.toUInt64
      cacheEntries := cacheEntries.push (pageOff, node)
      newPages := newPages + 1
      nextLevel := nextLevel.push (pageOff, firstKey)
      gIdx := gEnd
    level := nextLevel
    height := height + 1
  let rootOffset := level[0]!.1
  let bigBuf := concatByteArrays chunks
  Posix.pwrite bt.fd bt.fileEnd bigBuf
  Posix.fsync bt.fd
  bt.cache.modify fun c => Id.run do
    let mut m := c
    for (off, node) in cacheEntries do
      m := m.insert off node
    return m
  let newPageCount := bt.pageCount + newPages
  let sb : BTreeSuperblock := {
    rootOffset
    height
    fileEnd := curOff
    pageCount := newPageCount
    epoch
  }
  commitSuperblock bt sb
  return {
    bt with
    rootOffset
    height
    fileEnd := curOff
    pageCount := newPageCount
    epoch
  }

/-! ### CoW Path-Copying Batch Insert -/

private structure CowBatchState where
  curOff : UInt64
  chunks : Array ByteArray
  staged : Std.HashMap UInt64 BNode
  newPages : Nat

private inductive PosixInsertRes where
  | single (off : UInt64)
  | split (leftOff : UInt64) (sepKey : Int) (rightOff : UInt64)

private def stageNode (st : CowBatchState) (node : BNode) : CowBatchState × UInt64 :=
  let encoded := encodeBNode node
  let pageOff := st.curOff
  let chunks := st.chunks.push (encodeUInt32LE encoded.size.toUInt32) |>.push encoded
  let st' : CowBatchState := {
    curOff := st.curOff + 4 + encoded.size.toUInt64
    chunks
    staged := st.staged.insert pageOff node
    newPages := st.newPages + 1
  }
  (st', pageOff)

private def readNodeStaged (bt : PosixBTree) (st : CowBatchState) (off : UInt64) : IO BNode := do
  if let some node := st.staged.get? off then
    return node
  bt.readPage off

private def insertIntoChildrenIO
    (ins : CowBatchState → UInt64 → IO (CowBatchState × PosixInsertRes))
    (st : CowBatchState) (k : Int) :
    List Int → List Nat → IO (CowBatchState × List Int × List Nat)
  | [], [c] => do
    match ← ins st (UInt64.ofNat c) with
    | (st', .single c') => return (st', [], [c'.toNat])
    | (st', .split l sep r) => return (st', [sep], [l.toNat, r.toNat])
  | sep :: ks, c :: cs => do
    if k < sep then
      match ← ins st (UInt64.ofNat c) with
      | (st', .single c') => return (st', sep :: ks, c'.toNat :: cs)
      | (st', .split l sep' r) => return (st', sep' :: sep :: ks, l.toNat :: r.toNat :: cs)
    else
      let (st', ks', cs') ← insertIntoChildrenIO ins st k ks cs
      return (st', sep :: ks', c :: cs')
  | ks, cs => return (st, ks, cs)

private def insertLeafSplit (st : CowBatchState) (entries : List (Int × ByteArray))
    (k : Int) (v : ByteArray) (maxLeaf : Nat) : CowBatchState × PosixInsertRes :=
  let entries' := leafInsert k v entries
  let cap := max 2 maxLeaf
  if entries'.length > cap then
    let mid := entries'.length / 2
    let left := entries'.take mid
    let right := entries'.drop mid
    match right with
    | (sepKey, _) :: _ =>
      let (st1, lOff) := stageNode st (.leaf left)
      let (st2, rOff) := stageNode st1 (.leaf right)
      (st2, .split lOff sepKey rOff)
    | [] =>
      let (st1, newOff) := stageNode st (.leaf entries')
      (st1, .single newOff)
  else
    let (st1, newOff) := stageNode st (.leaf entries')
    (st1, .single newOff)

private def insertInternalOrSplit (st : CowBatchState) (keys : List Int) (children : List Nat)
    (maxInt : Nat) : CowBatchState × PosixInsertRes :=
  let cap := max 4 maxInt
  if children.length > cap ∧ keys.length ≥ 3 then
    let mid := keys.length / 2
    let leftKeys := keys.take mid
    let promoteKey := keys[mid]!
    let rightKeys := keys.drop (mid + 1)
    let leftChildren := children.take (mid + 1)
    let rightChildren := children.drop (mid + 1)
    let (st1, lOff) := stageNode st (.internal leftKeys leftChildren)
    let (st2, rOff) := stageNode st1 (.internal rightKeys rightChildren)
    (st2, .split lOff promoteKey rOff)
  else
    let (st1, newOff) := stageNode st (.internal keys children)
    (st1, .single newOff)

private def cowInsertAux (bt : PosixBTree) (k : Int) (v : ByteArray) (maxLeaf : Nat) :
    Nat → CowBatchState → UInt64 → IO (CowBatchState × PosixInsertRes)
  | 0, st, off => do
    match ← readNodeStaged bt st off with
    | .leaf entries => return insertLeafSplit st entries k v maxLeaf
    | .internal _ _ => return (st, .single off)
  | fuel + 1, st, off => do
    match ← readNodeStaged bt st off with
    | .leaf entries => return insertLeafSplit st entries k v maxLeaf
    | .internal keys children =>
      let (st1, keys', children') ←
        insertIntoChildrenIO (cowInsertAux bt k v maxLeaf fuel) st k keys children
      return insertInternalOrSplit st1 keys' children' maxLeaf

/-- Perform real Copy-on-Write path-copying inserts for `updates` into `bt`, appending only
    modified/split path pages at `bt.fileEnd`, flushing via `Posix.pwrite` + `Posix.fsync`,
    and atomically committing `<basePath>.meta` + `fsyncDir`. -/
def PosixBTree.insertBatchCommit (bt : PosixBTree) (updates : Array (Int × ByteArray))
    (epoch : Nat) (maxLeaf : Nat := 64) : IO PosixBTree := do
  if updates.isEmpty then
    let sb : BTreeSuperblock := {
      rootOffset := bt.rootOffset
      height := bt.height
      fileEnd := bt.fileEnd
      pageCount := bt.pageCount
      epoch
    }
    commitSuperblock bt sb
    return { bt with epoch }
  if bt.rootOffset == 0 then
    return ← bt.bulkLoadCommit updates epoch maxLeaf maxLeaf
  let mut st : CowBatchState := {
    curOff := bt.fileEnd
    chunks := #[]
    staged := Std.HashMap.emptyWithCapacity 0
    newPages := 0
  }
  let mut curRoot := bt.rootOffset
  let mut curHeight := bt.height
  for (k, v) in updates do
    let (st1, res) ← cowInsertAux bt k v maxLeaf curHeight st curRoot
    match res with
    | .single newRoot =>
      st := st1
      curRoot := newRoot
    | .split lOff sepKey rOff =>
      let (st2, newRoot) := stageNode st1 (.internal [sepKey] [lOff.toNat, rOff.toNat])
      st := st2
      curRoot := newRoot
      curHeight := curHeight + 1
  let bigBuf := concatByteArrays st.chunks
  Posix.pwrite bt.fd bt.fileEnd bigBuf
  Posix.fsync bt.fd
  bt.cache.modify fun c =>
    st.staged.fold (fun acc off node => acc.insert off node) c
  let newPageCount := bt.pageCount + st.newPages
  let sb : BTreeSuperblock := {
    rootOffset := curRoot
    height := curHeight
    fileEnd := st.curOff
    pageCount := newPageCount
    epoch
  }
  commitSuperblock bt sb
  return {
    bt with
    rootOffset := curRoot
    height := curHeight
    fileEnd := st.curOff
    pageCount := newPageCount
    epoch
  }

/-- Close the underlying `.btree` POSIX file descriptor. -/
def PosixBTree.close (bt : PosixBTree) : IO Unit :=
  Posix.close bt.fd

/-! ## 3. Real On-Disk GIN Inverted Index (`PosixGin`) -/

/-- Durable on-disk Generalized Inverted Index (GIN) backed by a `PosixBTree` storing
    delta-encoded zig-zag LEB128 posting lists. -/
structure PosixGin where
  tree : PosixBTree

/-- Open or create an on-disk `PosixGin` index at `<dir>/<name>.{btree,meta}`. -/
def PosixGin.openOrCreate (dir : System.FilePath) (name : String) : IO PosixGin := do
  let tree ← PosixBTree.openOrCreate dir name
  return { tree }

/-- Bulk-load `(token, docId)` pairs into `gin`: groups by `token`, sorts & deduplicates each
    posting list (`StrictlySorted`), encodes with `encodePostingList`, and commits via
    `PosixBTree.bulkLoadCommit`. -/
def PosixGin.bulkLoadCommit (gin : PosixGin) (pairs : Array (Int × Int))
    (epoch : Nat) : IO PosixGin := do
  let mut grouped : Std.HashMap Int (Array Int) := Std.HashMap.emptyWithCapacity 0
  for (tok, docId) in pairs do
    match grouped.get? tok with
    | some arr => grouped := grouped.insert tok (arr.push docId)
    | none => grouped := grouped.insert tok #[docId]
  let mut entries : Array (Int × ByteArray) := Array.emptyWithCapacity grouped.size
  for (tok, docIds) in grouped.toList do
    let sortedIds := dedupSortedInts (docIds.qsort (· < ·))
    entries := entries.push (tok, encodePostingList sortedIds)
  let tree' ← gin.tree.bulkLoadCommit entries epoch
  return { tree := tree' }

/-- Look up and decode the sorted posting list for `token`. -/
def PosixGin.lookup (gin : PosixGin) (token : Int) : IO (List Int) := do
  match ← gin.tree.lookup token with
  | none => return []
  | some bytes =>
    match decodePostingList bytes with
    | .ok ids => return ids
    | .error err => throw (IO.userError s!"PosixGin.lookup decode error for token {token}: {err}")

/-- Conjunctive GIN query (`t1 ∧ t2`) using verified `postIntersect`. -/
def PosixGin.queryAnd (gin : PosixGin) (t1 t2 : Int) : IO (List Int) := do
  let p1 ← gin.lookup t1
  let p2 ← gin.lookup t2
  return postIntersect p1 p2

/-- Difference GIN query (`tPos ∧ ¬tNeg`) using verified `postDiff`. -/
def PosixGin.queryAndNot (gin : PosixGin) (tPos tNeg : Int) : IO (List Int) := do
  let pPos ← gin.lookup tPos
  let pNeg ← gin.lookup tNeg
  return postDiff pPos pNeg

/-- Disjunctive GIN query (`t1 ∨ t2`) using verified `postUnion`. -/
def PosixGin.queryOr (gin : PosixGin) (t1 t2 : Int) : IO (List Int) := do
  let p1 ← gin.lookup t1
  let p2 ← gin.lookup t2
  return postUnion p1 p2

/-- Multi-token disjunctive GIN query using verified `postUnionAll`. -/
def PosixGin.queryUnionAll (gin : PosixGin) (tokens : List Int) : IO (List Int) := do
  let mut lists : List (List Int) := []
  for tok in tokens do
    let p ← gin.lookup tok
    lists := p :: lists
  return postUnionAll lists.reverse

/-- Close the underlying `PosixBTree`. -/
def PosixGin.close (gin : PosixGin) : IO Unit :=
  gin.tree.close

end CypherLean.Distributed
