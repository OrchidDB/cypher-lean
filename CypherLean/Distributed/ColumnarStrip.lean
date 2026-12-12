import CypherLean.Distributed.Storage
import CypherLean.Distributed.PosixFFI

/-!
# Vertically-Partitioned Hot Narrow Columnar Strip (`PosixColumnarStrip`)

Pure Lean 4 (no Mathlib, zero `sorry`) implementation and formal verification of a
vertically-partitioned hot narrow columnar strip stored durably on POSIX disk:

1. `HotProductRow`: compact ~40-byte projection `(nr, pnum1, pnum2, pnum3, label, ptex1)`
   pre-sorted by `label ASC` (with `nr ASC` tie-breaker) so Top-10 queries (`Q1`/`Q3`/`Q4`)
   can early-terminate without sorting and without reading wide `comment`/`propertytex2..6` pages.
2. Verified binary `ByteArray` codec (`encodeHotStrip` / `decodeHotStrip`) with `"CLCS"` magic
   header and FNV-1a 64-bit checksum, plus unconditional round-trip proof
   `decodeHotStrip_encodeHotStrip`.
3. Crash-safe POSIX Copy-on-Write commit (`PosixColumnarStrip.writeCommit` using `Posix.pwrite`
   + `Posix.fsync` + atomic `IO.FS.rename` + `Posix.fsyncDir`) and checksum-verified reader
   (`PosixColumnarStrip.readFromDisk` using `Posix.pread`).
-/

namespace CypherLean.Distributed

/-! ## 1. Hot Narrow Projection Row -/

/-- Vertically-partitioned hot narrow product row (~40 bytes), pre-sorted by `label ASC`
    for zero-sort Top-K early termination without touching wide text columns. -/
structure HotProductRow where
  nr : Int
  pnum1 : Option Int
  pnum2 : Option Int
  pnum3 : Option Int
  label : String
  ptex1 : String
  deriving Repr, DecidableEq, Inhabited

/-- Ordering comparator for pre-sorting `HotProductRow`s by `label ASC` (tie-breaking on `nr ASC`). -/
def HotProductRow.ltByLabel (a b : HotProductRow) : Bool :=
  a.label < b.label || (a.label == b.label && a.nr < b.nr)

/-- Pre-sort hot product rows by `label ASC` (tie-breaking on `nr ASC`). -/
def sortHotProductRows (rows : List HotProductRow) : List HotProductRow :=
  (rows.toArray.qsort HotProductRow.ltByLabel).toList

/-! ## 2. Verified Binary Codec (`"CLCS"` + FNV-1a 64-bit Checksum) -/

/-- 4-byte magic header `"CLCS"` for CypherLean Columnar Strip files. -/
def hotStripMagic : List UInt8 := [0x43, 0x4C, 0x43, 0x53]

/-- Encode `Option Int` as `[0]` (`none`) or `1 :: encodeInt v` (`some v`). -/
def encodeOptionInt : Option Int → List UInt8
  | none => [0]
  | some v => 1 :: encodeInt v

/-- Decode `Option Int` from a byte list. -/
def decodeOptionInt : List UInt8 → Except String (Option Int × List UInt8)
  | [] => .error "unexpected EOF while decoding Option Int"
  | 0 :: rest => .ok (none, rest)
  | 1 :: rest => do
    let (v, tail) ← decodeInt rest
    .ok (some v, tail)
  | tag :: _ => .error s!"invalid Option Int tag: {tag}"

theorem decodeOptionInt_encodeOptionInt (o : Option Int) (rest : List UInt8) :
    decodeOptionInt (encodeOptionInt o ++ rest) = .ok (o, rest) := by
  cases o with
  | none => rfl
  | some v =>
    simp only [encodeOptionInt, List.cons_append, decodeOptionInt]
    rw [decodeInt_encodeInt]
    rfl

/-- Encode a single `HotProductRow` into bytes. -/
def encodeHotProductRow (r : HotProductRow) : List UInt8 :=
  encodeInt r.nr ++
  encodeOptionInt r.pnum1 ++
  encodeOptionInt r.pnum2 ++
  encodeOptionInt r.pnum3 ++
  encodeString r.label ++
  encodeString r.ptex1

/-- Decode a single `HotProductRow` from bytes. -/
def decodeHotProductRow (bs : List UInt8) : Except String (HotProductRow × List UInt8) := do
  let (nr, bs1) ← decodeInt bs
  let (pnum1, bs2) ← decodeOptionInt bs1
  let (pnum2, bs3) ← decodeOptionInt bs2
  let (pnum3, bs4) ← decodeOptionInt bs3
  let (label, bs5) ← decodeString bs4
  let (ptex1, bs6) ← decodeString bs5
  .ok ({ nr, pnum1, pnum2, pnum3, label, ptex1 }, bs6)

theorem decodeHotProductRow_encodeHotProductRow (r : HotProductRow) (rest : List UInt8) :
    decodeHotProductRow (encodeHotProductRow r ++ rest) = .ok (r, rest) := by
  cases r with
  | mk nr pnum1 pnum2 pnum3 label ptex1 =>
    simp only [encodeHotProductRow, List.append_assoc, decodeHotProductRow]
    rw [decodeInt_encodeInt]
    simp only [bind, Except.bind]
    rw [decodeOptionInt_encodeOptionInt]
    simp only [bind, Except.bind]
    rw [decodeOptionInt_encodeOptionInt]
    simp only [bind, Except.bind]
    rw [decodeOptionInt_encodeOptionInt]
    simp only [bind, Except.bind]
    rw [decodeString_encodeString]
    simp only [bind, Except.bind]
    rw [decodeString_encodeString]

/-- Encode a hot narrow columnar strip with `"CLCS"` magic header and FNV-1a 64-bit checksum. -/
def encodeHotStrip (rows : List HotProductRow) : ByteArray :=
  encodeFrame hotStripMagic (encodeList encodeHotProductRow rows)

/-- Decode and verify a `"CLCS"` framed hot narrow columnar strip. -/
def decodeHotStrip (ba : ByteArray) : Except String (List HotProductRow) := do
  let payload ← decodeFrame hotStripMagic ba
  let (rows, trailing) ← decodeList decodeHotProductRow payload
  if trailing.isEmpty then
    .ok rows
  else
    .error "trailing bytes in hot columnar strip"

/-- Exact unconditional round-trip soundness of the on-disk hot columnar strip codec. -/
theorem decodeHotStrip_encodeHotStrip (rows : List HotProductRow) :
    decodeHotStrip (encodeHotStrip rows) = .ok rows := by
  simp only [decodeHotStrip, encodeHotStrip, decodeFrame_encodeFrame, bind, Except.bind]
  have h := decodeList_encodeList encodeHotProductRow decodeHotProductRow
    decodeHotProductRow_encodeHotProductRow rows []
  rw [List.append_nil] at h
  rw [h]
  rfl

/-! ## 3. Crash-Safe POSIX CoW Columnar Strip (`PosixColumnarStrip`) -/

/-- Handle for a durable, crash-safe POSIX Copy-on-Write hot narrow columnar strip
    stored at `<dirPath>/<name>.cstrip`. -/
structure PosixColumnarStrip where
  dirPath : System.FilePath
  name : String
  deriving Repr, DecidableEq

/-- Canonical final path `<dirPath>/<name>.cstrip`. -/
def PosixColumnarStrip.filePath (s : PosixColumnarStrip) : System.FilePath :=
  s.dirPath / s!"{s.name}.cstrip"

/-- Temporary staging path `<dirPath>/<name>.cstrip.tmp` used for atomic CoW rename. -/
def PosixColumnarStrip.tmpPath (s : PosixColumnarStrip) : System.FilePath :=
  s.dirPath / s!"{s.name}.cstrip.tmp"

/-- Crash-safe POSIX CoW commit of a hot narrow columnar strip:
    1. Pre-sorts `rows` by `label ASC` (unless `alreadySorted := true`).
    2. Encodes with `"CLCS"` magic + FNV-1a 64-bit checksum.
    3. Writes to `<name>.cstrip.tmp` via `Posix.pwrite` + `Posix.fsync`.
    4. Atomically installs via `IO.FS.rename` and flushes directory metadata via `Posix.fsyncDir`. -/
def PosixColumnarStrip.writeCommit (s : PosixColumnarStrip) (rows : List HotProductRow)
    (alreadySorted : Bool := false) : IO Unit := do
  IO.FS.createDirAll s.dirPath
  let finalRows := if alreadySorted then rows else sortHotProductRows rows
  let encoded := encodeHotStrip finalRows
  let tmp := s.tmpPath
  if ← tmp.pathExists then
    IO.FS.removeFile tmp
  let fd ← Posix.openRW tmp.toString
  try
    Posix.pwrite fd 0 encoded
    Posix.fsync fd
  finally
    Posix.close fd
  IO.FS.rename tmp s.filePath
  Posix.fsyncDir s.dirPath.toString

/-- Read and checksum-verify a hot narrow columnar strip from POSIX disk using `Posix.pread`. -/
def PosixColumnarStrip.readFromDisk (s : PosixColumnarStrip) : IO (List HotProductRow) := do
  let path := s.filePath
  if !(← path.pathExists) then
    throw (IO.userError s!"PosixColumnarStrip.readFromDisk: file not found ({path})")
  let fd ← Posix.openRW path.toString
  let bytes ←
    try
      let sz ← Posix.fileSize fd
      Posix.pread fd 0 sz
    finally
      Posix.close fd
  match decodeHotStrip bytes with
  | .ok rows => return rows
  | .error err =>
    throw (IO.userError s!"PosixColumnarStrip.readFromDisk decode error ({path}): {err}")

end CypherLean.Distributed
