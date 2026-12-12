/-!
# Verified Distributed Storage: Packed Values, Binary Codec, CoW Object Store & Disk Checkpoint

Pure Lean 4 (no Mathlib, zero `sorry`) implementation and formal verification of:
1. Packed typed values (`PVal`), rows (`PRow`), and segments (`PSegment`).
2. Verified binary `ByteArray` codec with LEB128 varints, zig-zag signed integers,
   Unicode strings, magic headers, and FNV-1a 64-bit checksums, with full round-trip proofs.
3. Verified Copy-on-Write (CoW) object-store commit protocol with immutable shard puts,
   optimistic concurrency control (CAS) on `MANIFEST`, crash atomicity before CAS,
   exact commit/readback, and single-winner OCC proofs.
4. Executable `IO` local-disk CoW checkpoint writer and reader using atomic `rename`.
-/

namespace CypherLean.Distributed

/-! ## 1. Packed Typed Values, Rows, and Segments -/

inductive PVal where
  | null
  | int (v : Int)
  | bool (v : Bool)
  | str (v : String)
  | intArr (vs : List Int)
  | strArr (vs : List String)
  deriving Repr, DecidableEq, Inhabited

abbrev PRow := List PVal
abbrev PSegment := List PRow

/-! ## 2. Verified Binary `ByteArray` Codec -/

/-- Convert a `List UInt8` into a `ByteArray`. -/
def bytesToByteArray (bs : List UInt8) : ByteArray :=
  ByteArray.mk (Array.mk bs)

theorem byteArray_data_toList_bytesToByteArray (bs : List UInt8) :
    (bytesToByteArray bs).data.toList = bs := rfl

/-- FNV-1a 64-bit checksum over a byte list. -/
def fnv1a64 (bytes : List UInt8) : UInt64 :=
  bytes.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- Encode a `UInt64` as 8 little-endian bytes. -/
def encodeUInt64LE (v : UInt64) : List UInt8 :=
  [ (v &&& 0xff).toUInt8
  , ((v >>> 8) &&& 0xff).toUInt8
  , ((v >>> 16) &&& 0xff).toUInt8
  , ((v >>> 24) &&& 0xff).toUInt8
  , ((v >>> 32) &&& 0xff).toUInt8
  , ((v >>> 40) &&& 0xff).toUInt8
  , ((v >>> 48) &&& 0xff).toUInt8
  , ((v >>> 56) &&& 0xff).toUInt8
  ]

theorem encodeUInt64LE_length (v : UInt64) : (encodeUInt64LE v).length = 8 := rfl

/-! ### Unsigned LEB128 for arbitrary `Nat` -/

def encodeNat (n : Nat) : List UInt8 :=
  if h : n < 128 then
    [UInt8.ofNat n]
  else
    UInt8.ofNat ((n % 128) + 128) :: encodeNat (n / 128)
termination_by n
decreasing_by omega

def decodeNat : List UInt8 → Except String (Nat × List UInt8)
  | [] => .error "unexpected EOF while decoding Nat"
  | b :: rest =>
    let v := b.toNat
    if v < 128 then
      .ok (v, rest)
    else do
      let (hi, tail) ← decodeNat rest
      .ok ((v - 128) + 128 * hi, tail)

theorem decodeNat_encodeNat (n : Nat) (rest : List UInt8) :
    decodeNat (encodeNat n ++ rest) = .ok (n, rest) := by
  unfold encodeNat
  split
  · rename_i h
    simp only [List.cons_append, List.nil_append, decodeNat]
    have htoNat : (UInt8.ofNat n).toNat = n := by
      simp [UInt8.toNat_ofNat]
      omega
    simp [htoNat, h]
  · rename_i h
    simp only [List.cons_append, decodeNat]
    have htoNat : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := by
      simp [UInt8.toNat_ofNat]
      omega
    have hge : ¬ (n % 128 + 128 < 128) := by omega
    rw [htoNat]
    simp only [hge, ↓reduceIte]
    have ih := decodeNat_encodeNat (n / 128) rest
    rw [ih]
    simp only [bind, Except.bind, Except.ok.injEq, Prod.mk.injEq, and_true]
    omega
termination_by n
decreasing_by omega

/-! ### Zig-zag encoding for arbitrary `Int` -/

def zigzagEncode : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

def zigzagDecode (n : Nat) : Int :=
  if n % 2 == 0 then .ofNat (n / 2)
  else .negSucc (n / 2)

theorem zigzagDecode_zigzagEncode (i : Int) : zigzagDecode (zigzagEncode i) = i := by
  cases i with
  | ofNat n =>
    simp [zigzagEncode, zigzagDecode]
  | negSucc n =>
    simp [zigzagEncode, zigzagDecode]
    omega

def encodeInt (i : Int) : List UInt8 :=
  encodeNat (zigzagEncode i)

def decodeInt (bs : List UInt8) : Except String (Int × List UInt8) := do
  let (n, rest) ← decodeNat bs
  .ok (zigzagDecode n, rest)

theorem decodeInt_encodeInt (i : Int) (rest : List UInt8) :
    decodeInt (encodeInt i ++ rest) = .ok (i, rest) := by
  simp [encodeInt, decodeInt, decodeNat_encodeNat, zigzagDecode_zigzagEncode, bind, Except.bind]

/-! ### Booleans -/

def encodeBool (b : Bool) : List UInt8 :=
  [if b then 1 else 0]

def decodeBool : List UInt8 → Except String (Bool × List UInt8)
  | [] => .error "unexpected EOF while decoding Bool"
  | 0 :: rest => .ok (false, rest)
  | 1 :: rest => .ok (true, rest)
  | b :: _ => .error s!"invalid Bool tag: {b}"

theorem decodeBool_encodeBool (b : Bool) (rest : List UInt8) :
    decodeBool (encodeBool b ++ rest) = .ok (b, rest) := by
  cases b <;> rfl

/-! ### Generic Length-Prefixed Lists -/

def encodeListElems (enc : α → List UInt8) : List α → List UInt8
  | [] => []
  | x :: xs => enc x ++ encodeListElems enc xs

def decodeListElems (dec : List UInt8 → Except String (α × List UInt8)) :
    Nat → List UInt8 → Except String (List α × List UInt8)
  | 0, bs => .ok ([], bs)
  | n + 1, bs => do
    let (x, bs1) ← dec bs
    let (xs, bs2) ← decodeListElems dec n bs1
    .ok (x :: xs, bs2)

theorem decodeListElems_encodeListElems
    (enc : α → List UInt8)
    (dec : List UInt8 → Except String (α × List UInt8))
    (hdec : ∀ x rest, dec (enc x ++ rest) = .ok (x, rest))
    (xs : List α) (rest : List UInt8) :
    decodeListElems dec xs.length (encodeListElems enc xs ++ rest) = .ok (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, encodeListElems, List.append_assoc, decodeListElems]
    rw [hdec x (encodeListElems enc xs ++ rest)]
    simp only [bind, Except.bind]
    rw [ih]

def encodeList (enc : α → List UInt8) (xs : List α) : List UInt8 :=
  encodeNat xs.length ++ encodeListElems enc xs

def decodeList (dec : List UInt8 → Except String (α × List UInt8))
    (bs : List UInt8) : Except String (List α × List UInt8) := do
  let (len, bs1) ← decodeNat bs
  decodeListElems dec len bs1

theorem decodeList_encodeList
    (enc : α → List UInt8)
    (dec : List UInt8 → Except String (α × List UInt8))
    (hdec : ∀ x rest, dec (enc x ++ rest) = .ok (x, rest))
    (xs : List α) (rest : List UInt8) :
    decodeList dec (encodeList enc xs ++ rest) = .ok (xs, rest) := by
  simp only [encodeList, List.append_assoc, decodeList]
  rw [decodeNat_encodeNat]
  simp only [bind, Except.bind]
  exact decodeListElems_encodeListElems enc dec hdec xs rest

/-! ### Characters and Strings -/

def encodeChar (c : Char) : List UInt8 :=
  encodeNat c.toNat

def decodeChar (bs : List UInt8) : Except String (Char × List UInt8) := do
  let (n, rest) ← decodeNat bs
  if h : n.isValidChar then
    .ok (Char.ofNatAux n h, rest)
  else
    .error s!"invalid Unicode scalar value: {n}"

theorem decodeChar_encodeChar (c : Char) (rest : List UInt8) :
    decodeChar (encodeChar c ++ rest) = .ok (c, rest) := by
  simp only [encodeChar, decodeChar]
  rw [decodeNat_encodeNat]
  simp only [bind, Except.bind]
  have hvalid : c.toNat.isValidChar := c.valid
  simp only [hvalid, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq, and_true]
  cases c with
  | mk val valid =>
    simp only [Char.ofNatAux, Char.toNat, Char.mk.injEq]
    cases val with
    | ofBitVec bv =>
      cases bv with
      | ofFin f =>
        rfl

def encodeString (s : String) : List UInt8 :=
  encodeList encodeChar s.data

def decodeString (bs : List UInt8) : Except String (String × List UInt8) := do
  let (cs, rest) ← decodeList decodeChar bs
  .ok (String.mk cs, rest)

theorem decodeString_encodeString (s : String) (rest : List UInt8) :
    decodeString (encodeString s ++ rest) = .ok (s, rest) := by
  simp only [encodeString, decodeString]
  rw [decodeList_encodeList encodeChar decodeChar decodeChar_encodeChar s.data rest]
  cases s
  rfl

/-! ### Packed Values (`PVal`), Rows (`PRow`), and Segments (`PSegment`) -/

def encodeVal : PVal → List UInt8
  | .null => [0]
  | .int v => 1 :: encodeInt v
  | .bool v => 2 :: encodeBool v
  | .str v => 3 :: encodeString v
  | .intArr vs => 4 :: encodeList encodeInt vs
  | .strArr vs => 5 :: encodeList encodeString vs

def decodeVal : List UInt8 → Except String (PVal × List UInt8)
  | [] => .error "unexpected EOF while decoding PVal"
  | 0 :: rest => .ok (.null, rest)
  | 1 :: rest => do
    let (v, tail) ← decodeInt rest
    .ok (.int v, tail)
  | 2 :: rest => do
    let (v, tail) ← decodeBool rest
    .ok (.bool v, tail)
  | 3 :: rest => do
    let (v, tail) ← decodeString rest
    .ok (.str v, tail)
  | 4 :: rest => do
    let (vs, tail) ← decodeList decodeInt rest
    .ok (.intArr vs, tail)
  | 5 :: rest => do
    let (vs, tail) ← decodeList decodeString rest
    .ok (.strArr vs, tail)
  | tag :: _ => .error s!"unknown PVal tag: {tag}"

theorem decodeVal_encodeVal (v : PVal) (rest : List UInt8) :
    decodeVal (encodeVal v ++ rest) = .ok (v, rest) := by
  cases v with
  | null => rfl
  | int x =>
    simp only [encodeVal, List.cons_append, decodeVal, decodeInt_encodeInt]
    rfl
  | bool x =>
    simp only [encodeVal, List.cons_append, decodeVal, decodeBool_encodeBool]
    rfl
  | str x =>
    simp only [encodeVal, List.cons_append, decodeVal, decodeString_encodeString]
    rfl
  | intArr xs =>
    simp only [encodeVal, List.cons_append, decodeVal,
      decodeList_encodeList encodeInt decodeInt decodeInt_encodeInt]
    rfl
  | strArr xs =>
    simp only [encodeVal, List.cons_append, decodeVal,
      decodeList_encodeList encodeString decodeString decodeString_encodeString]
    rfl

def encodeRow (r : PRow) : List UInt8 :=
  encodeList encodeVal r

def decodeRow (bs : List UInt8) : Except String (PRow × List UInt8) :=
  decodeList decodeVal bs

theorem decodeRow_encodeRow (r : PRow) (rest : List UInt8) :
    decodeRow (encodeRow r ++ rest) = .ok (r, rest) :=
  decodeList_encodeList encodeVal decodeVal decodeVal_encodeVal r rest

def encodeSegmentPayload (seg : PSegment) : List UInt8 :=
  encodeList encodeRow seg

def decodeSegmentPayload (bs : List UInt8) : Except String (PSegment × List UInt8) :=
  decodeList decodeRow bs

theorem decodeSegmentPayload_encodeSegmentPayload (seg : PSegment) (rest : List UInt8) :
    decodeSegmentPayload (encodeSegmentPayload seg ++ rest) = .ok (seg, rest) :=
  decodeList_encodeList encodeRow decodeRow decodeRow_encodeRow seg rest

/-! ### Framed Binary Envelopes (Magic Header + FNV-1a `UInt64` Checksum) -/

/-- 4-byte magic header `"CLSG"` for encoded segments. -/
def segmentMagic : List UInt8 := [0x43, 0x4C, 0x53, 0x47]

/-- 4-byte magic header `"CLMF"` for encoded manifests. -/
def manifestMagic : List UInt8 := [0x43, 0x4C, 0x4D, 0x46]

/-- Frame a payload with a 4-byte magic header and 8-byte little-endian FNV-1a checksum. -/
def encodeFrame (magic : List UInt8) (payload : List UInt8) : ByteArray :=
  bytesToByteArray (magic ++ encodeUInt64LE (fnv1a64 payload) ++ payload)

/-- Verify a framed `ByteArray`'s magic header and FNV-1a checksum, returning the payload. -/
def decodeFrame (magic : List UInt8) (ba : ByteArray) : Except String (List UInt8) :=
  let bs := ba.data.toList
  let magicLen := magic.length
  if bs.take magicLen != magic then
    .error "invalid magic header"
  else
    let afterMagic := bs.drop magicLen
    if afterMagic.length < 8 then
      .error "truncated checksum"
    else
      let chkBytes := afterMagic.take 8
      let payload := afterMagic.drop 8
      if chkBytes != encodeUInt64LE (fnv1a64 payload) then
        .error "FNV-1a checksum mismatch"
      else
        .ok payload

theorem decodeFrame_encodeFrame (magic payload : List UInt8) :
    decodeFrame magic (encodeFrame magic payload) = .ok payload := by
  simp only [decodeFrame, encodeFrame, byteArray_data_toList_bytesToByteArray, List.append_assoc]
  have htakeMagic : (magic ++ (encodeUInt64LE (fnv1a64 payload) ++ payload)).take magic.length = magic := by
    rw [List.take_left]
  have hdropMagic : (magic ++ (encodeUInt64LE (fnv1a64 payload) ++ payload)).drop magic.length =
      encodeUInt64LE (fnv1a64 payload) ++ payload := by
    rw [List.drop_left]
  rw [htakeMagic, hdropMagic]
  have hchkLen : (encodeUInt64LE (fnv1a64 payload)).length = 8 := encodeUInt64LE_length _
  have hlenGe : ¬ ((encodeUInt64LE (fnv1a64 payload) ++ payload).length < 8) := by
    simp [List.length_append, hchkLen]
  have htakeChk : (encodeUInt64LE (fnv1a64 payload) ++ payload).take 8 =
      encodeUInt64LE (fnv1a64 payload) := by
    rw [← hchkLen, List.take_left]
  have hdropChk : (encodeUInt64LE (fnv1a64 payload) ++ payload).drop 8 = payload := by
    rw [← hchkLen, List.drop_left]
  simp [hlenGe, htakeChk, hdropChk, hchkLen]

def encodeSegment (seg : PSegment) : ByteArray :=
  encodeFrame segmentMagic (encodeSegmentPayload seg)

def decodeSegment (ba : ByteArray) : Except String PSegment := do
  let payload ← decodeFrame segmentMagic ba
  let (seg, trailing) ← decodeSegmentPayload payload
  if trailing.isEmpty then
    .ok seg
  else
    .error "trailing bytes in segment"

theorem decodeSegment_encodeSegment (seg : PSegment) :
    decodeSegment (encodeSegment seg) = .ok seg := by
  simp only [decodeSegment, encodeSegment, decodeFrame_encodeFrame, bind, Except.bind]
  have h := decodeSegmentPayload_encodeSegmentPayload seg []
  rw [List.append_nil] at h
  rw [h]
  rfl

/-! ## 3. Verified Copy-on-Write Object Storage & Commit Protocol -/

structure Manifest where
  epoch : Nat
  sourceOffset : Nat
  shardKeys : List String
  deriving Repr, DecidableEq

def encodeManifestPayload (m : Manifest) : List UInt8 :=
  encodeNat m.epoch ++ encodeNat m.sourceOffset ++ encodeList encodeString m.shardKeys

def decodeManifestPayload (bs : List UInt8) : Except String (Manifest × List UInt8) := do
  let (epoch, bs1) ← decodeNat bs
  let (sourceOffset, bs2) ← decodeNat bs1
  let (shardKeys, bs3) ← decodeList decodeString bs2
  .ok ({ epoch, sourceOffset, shardKeys }, bs3)

theorem decodeManifestPayload_encodeManifestPayload (m : Manifest) (rest : List UInt8) :
    decodeManifestPayload (encodeManifestPayload m ++ rest) = .ok (m, rest) := by
  cases m with
  | mk epoch sourceOffset shardKeys =>
    simp only [encodeManifestPayload, List.append_assoc, decodeManifestPayload]
    rw [decodeNat_encodeNat]
    simp only [bind, Except.bind]
    rw [decodeNat_encodeNat]
    simp only [bind, Except.bind]
    rw [decodeList_encodeList encodeString decodeString decodeString_encodeString]

def encodeManifest (m : Manifest) : ByteArray :=
  encodeFrame manifestMagic (encodeManifestPayload m)

def decodeManifest (ba : ByteArray) : Except String Manifest := do
  let payload ← decodeFrame manifestMagic ba
  let (m, trailing) ← decodeManifestPayload payload
  if trailing.isEmpty then
    .ok m
  else
    .error "trailing bytes in manifest"

theorem decodeManifest_encodeManifest (m : Manifest) :
    decodeManifest (encodeManifest m) = .ok m := by
  simp only [decodeManifest, encodeManifest, decodeFrame_encodeFrame, bind, Except.bind]
  have h := decodeManifestPayload_encodeManifestPayload m []
  rw [List.append_nil] at h
  rw [h]
  rfl

/-- Abstract Copy-on-Write object store model. -/
structure ObjStore where
  objects : String → Option ByteArray
  manifestKey : String := "MANIFEST"

def ObjStore.empty (manifestKey : String := "MANIFEST") : ObjStore :=
  { objects := fun _ => none, manifestKey }

def ObjStore.get (s : ObjStore) (k : String) : Option ByteArray :=
  s.objects k

/-- Immutable put: succeeds if `k` is absent or already holds identical bytes;
    never overwrites an existing key with different bytes. -/
def ObjStore.putImmutable (s : ObjStore) (k : String) (b : ByteArray) : Option ObjStore :=
  match s.objects k with
  | none => some { s with objects := fun k' => if k' == k then some b else s.objects k' }
  | some b' => if b'.data == b.data then some s else none

/-- Compare-and-swap on `s.manifestKey`: verifies the current manifest's epoch matches
    `expectedEpoch` (`none` if no manifest exists yet, `some e` if current epoch is `e`)
    and atomically installs `encodeManifest m`. -/
def ObjStore.casManifest (s : ObjStore) (expectedEpoch : Option Nat) (m : Manifest) : Option ObjStore :=
  let curEpoch : Option (Option Nat) :=
    match s.objects s.manifestKey with
    | none => some none
    | some bytes =>
      match decodeManifest bytes with
      | .ok cur => some (some cur.epoch)
      | .error _ => none
  match curEpoch with
  | some actual =>
    if actual == expectedEpoch then
      some { s with objects := fun k' => if k' == s.manifestKey then some (encodeManifest m) else s.objects k' }
    else
      none
  | none => none

/-- Read and decode a list of shard keys from an `ObjStore`. -/
def readShards (s : ObjStore) : List String → Except String (List PSegment)
  | [] => .ok []
  | k :: ks => do
    let bytes ← match s.objects k with
      | some b => .ok b
      | none => .error s!"missing shard: {k}"
    let seg ← decodeSegment bytes
    let rest ← readShards s ks
    .ok (seg :: rest)

/-- Read the currently committed manifest and all of its referenced shard segments. -/
def readCommitted (s : ObjStore) : Except String (Option (Manifest × List PSegment)) :=
  match s.objects s.manifestKey with
  | none => .ok none
  | some mBytes => do
    let m ← decodeManifest mBytes
    let segs ← readShards s m.shardKeys
    .ok (some (m, segs))

/-- Multi-step commit protocol operations. -/
inductive CommitOp where
  | putShard (key : String) (seg : PSegment)
  | casRoot (expectedEpoch : Option Nat) (m : Manifest)
  deriving Repr, DecidableEq

def runCommitOp (s : ObjStore) : CommitOp → Option ObjStore
  | .putShard key seg => s.putImmutable key (encodeSegment seg)
  | .casRoot expectedEpoch m => s.casManifest expectedEpoch m

def runCommitOps (s : ObjStore) : List CommitOp → Option ObjStore
  | [] => some s
  | op :: ops =>
    match runCommitOp s op with
    | some s' => runCommitOps s' ops
    | none => none

/-! ### Helper Lemmas & Main Protocol Theorems -/

private theorem readShards_congr (s1 s2 : ObjStore) (ks : List String)
    (h : ∀ k ∈ ks, s1.objects k = s2.objects k) :
    readShards s1 ks = readShards s2 ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [readShards]
    rw [h k (by simp)]
    have hrest : readShards s1 ks = readShards s2 ks :=
      ih (fun k' hk' => h k' (by simp [hk']))
    cases s2.objects k with
    | none => rfl
    | some b =>
      simp only [bind, Except.bind]
      cases decodeSegment b with
      | error e => rfl
      | ok seg => rw [hrest]

/-- Writing an immutable object to a key that is neither the manifest key nor
    referenced by the current committed manifest leaves `readCommitted` identical. -/
theorem putImmutable_preserves_readCommitted
    (s s' : ObjStore) (k : String) (b : ByteArray)
    (hput : s.putImmutable k b = some s')
    (hne : k ≠ s.manifestKey)
    (hfresh : ∀ mb m, s.objects s.manifestKey = some mb → decodeManifest mb = .ok m → k ∉ m.shardKeys) :
    readCommitted s' = readCommitted s := by
  unfold ObjStore.putImmutable at hput
  cases hobj : s.objects k with
  | some b' =>
    simp only [hobj] at hput
    split at hput
    · cases hput; rfl
    · cases hput
  | none =>
    simp only [hobj] at hput
    cases hput
    unfold readCommitted
    have hmk : (s.manifestKey == k) = false := by
      simp [beq_eq_false_iff_ne, Ne.symm hne]
    simp only [hmk, Bool.false_eq_true, ↓reduceIte]
    cases hmb : s.objects s.manifestKey with
    | none => rfl
    | some mb =>
      simp only [bind, Except.bind]
      cases hdec : decodeManifest mb with
      | error e => rfl
      | ok m =>
        dsimp only
        have hnotIn : k ∉ m.shardKeys := hfresh mb m hmb hdec
        have hcongr : readShards
            { objects := fun k' => if k' == k then some b else s.objects k', manifestKey := s.manifestKey }
            m.shardKeys = readShards s m.shardKeys := by
          apply readShards_congr
          intro k' hk'
          have hne' : k' ≠ k := fun heq => hnotIn (heq ▸ hk')
          simp [beq_eq_false_iff_ne.mpr hne']
        rw [hcongr]

/-- Crash atomicity: any prefix of `putShard` operations before `casRoot`
    leaves `readCommitted` identical to the pre-crash committed state. -/
theorem crash_before_cas_atomic
    (s s' : ObjStore) (ops : List CommitOp)
    (hrun : runCommitOps s ops = some s')
    (hnoCas : ∀ op ∈ ops, ∃ k seg, op = .putShard k seg ∧ k ≠ s.manifestKey ∧
      (∀ mb m, s.objects s.manifestKey = some mb → decodeManifest mb = .ok m → k ∉ m.shardKeys)) :
    readCommitted s' = readCommitted s := by
  induction ops generalizing s with
  | nil =>
    simp [runCommitOps] at hrun
    rw [hrun]
  | cons op ops ih =>
    rcases hnoCas op (by simp) with ⟨k, seg, rfl, hne, hfresh⟩
    simp only [runCommitOps, runCommitOp] at hrun
    cases hput : s.putImmutable k (encodeSegment seg) with
    | none => rw [hput] at hrun; cases hrun
    | some s1 =>
      rw [hput] at hrun
      have hrc1 : readCommitted s1 = readCommitted s :=
        putImmutable_preserves_readCommitted s s1 k (encodeSegment seg) hput hne hfresh
      have hmkEq : s1.manifestKey = s.manifestKey := by
        unfold ObjStore.putImmutable at hput
        cases hobj : s.objects k with
        | none => simp only [hobj] at hput; cases hput; rfl
        | some b' =>
          simp only [hobj] at hput
          split at hput
          · cases hput; rfl
          · cases hput
      have hmanifestObjEq : s1.objects s1.manifestKey = s.objects s.manifestKey := by
        rw [hmkEq]
        unfold ObjStore.putImmutable at hput
        cases hobj : s.objects k with
        | none =>
          simp only [hobj] at hput
          cases hput
          simp [beq_eq_false_iff_ne.mpr (Ne.symm hne)]
        | some b' =>
          simp only [hobj] at hput
          split at hput
          · cases hput; rfl
          · cases hput
      have hnoCas1 : ∀ op' ∈ ops, ∃ k' seg', op' = .putShard k' seg' ∧ k' ≠ s1.manifestKey ∧
          (∀ mb m, s1.objects s1.manifestKey = some mb → decodeManifest mb = .ok m → k' ∉ m.shardKeys) := by
        intro op' hop'
        rcases hnoCas op' (by simp [hop']) with ⟨k', seg', heq, hne', hfresh'⟩
        refine ⟨k', seg', heq, ?_, ?_⟩
        · rw [hmkEq]; exact hne'
        · intro mb m hmb hdec
          rw [hmanifestObjEq] at hmb
          exact hfresh' mb m hmb hdec
      have hrc2 := ih s1 hrun hnoCas1
      rw [hrc2, hrc1]

private theorem runCommitOps_append (s : ObjStore) (ops1 ops2 : List CommitOp) :
    runCommitOps s (ops1 ++ ops2) =
      match runCommitOps s ops1 with
      | some s1 => runCommitOps s1 ops2
      | none => none := by
  induction ops1 generalizing s with
  | nil => rfl
  | cons op ops1 ih =>
    simp only [List.cons_append, runCommitOps]
    cases runCommitOp s op with
    | none => rfl
    | some s' => exact ih s'

private theorem putShards_succeeds
    (s : ObjStore) (shards : List (String × PSegment))
    (hfresh : ∀ p ∈ shards, s.objects p.1 = none)
    (hnodup : List.Pairwise (· ≠ ·) (shards.map Prod.fst)) :
    ∃ s1,
      runCommitOps s (shards.map (fun p => CommitOp.putShard p.1 p.2)) = some s1 ∧
      s1.manifestKey = s.manifestKey ∧
      (∀ p ∈ shards, s1.objects p.1 = some (encodeSegment p.2)) ∧
      (∀ k, k ∉ shards.map Prod.fst → s1.objects k = s.objects k) := by
  induction shards generalizing s with
  | nil =>
    exact ⟨s, rfl, rfl, (fun _ h => nomatch h), (fun _ _ => rfl)⟩
  | cons p ps ih =>
    rcases p with ⟨k, seg⟩
    simp only [List.map_cons, List.pairwise_cons] at hnodup
    rcases hnodup with ⟨hkNotIn, hnodupPs⟩
    have hkFresh : s.objects k = none := hfresh (k, seg) (by simp)
    let s1 : ObjStore :=
      { s with objects := fun k' => if k' == k then some (encodeSegment seg) else s.objects k' }
    have hput : s.putImmutable k (encodeSegment seg) = some s1 := by
      simp [ObjStore.putImmutable, hkFresh, s1]
    have hfreshPs : ∀ q ∈ ps, s1.objects q.1 = none := by
      intro q hq
      have hne : q.1 ≠ k := by
        intro heq
        have hmem : q.1 ∈ ps.map Prod.fst := List.mem_map.mpr ⟨q, hq, rfl⟩
        exact hkNotIn q.1 hmem heq.symm
      have hqFresh : s.objects q.1 = none := hfresh q (by simp [hq])
      simp [s1, beq_eq_false_iff_ne.mpr hne, hqFresh]
    rcases ih s1 hfreshPs hnodupPs with ⟨s2, hrun2, hmk2, hshards2, hother2⟩
    refine ⟨s2, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, runCommitOps, runCommitOp, hput]
      exact hrun2
    · exact hmk2
    · intro q hq
      cases hq with
      | head =>
        have hkNotInPs : k ∉ ps.map Prod.fst := fun hmem => hkNotIn k hmem rfl
        rw [hother2 k hkNotInPs]
        simp [s1]
      | tail _ hqPs =>
        exact hshards2 q hqPs
    · intro k' hk'
      simp only [List.map_cons, List.mem_cons, not_or] at hk'
      rw [hother2 k' hk'.2]
      simp [s1, beq_eq_false_iff_ne.mpr hk'.1]

private theorem readShards_of_shards
    (s : ObjStore) (shards : List (String × PSegment))
    (h : ∀ p ∈ shards, s.objects p.1 = some (encodeSegment p.2)) :
    readShards s (shards.map Prod.fst) = .ok (shards.map Prod.snd) := by
  induction shards with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, seg⟩
    simp only [List.map_cons, readShards]
    rw [h (k, seg) (by simp)]
    simp only [bind, Except.bind, decodeSegment_encodeSegment]
    rw [ih (fun q hq => h q (by simp [hq]))]

/-- Exact commit and readback: putting fresh shards (distinct keys, none equal to `manifestKey`)
    followed by `casRoot` with the matching `expectedEpoch` succeeds and yields a store where
    `readCommitted` returns `.ok (some (m, shards.map Prod.snd))`. -/
theorem commit_read_exact
    (s : ObjStore) (shards : List (String × PSegment))
    (expectedEpoch : Option Nat) (m : Manifest)
    (hkeys : m.shardKeys = shards.map Prod.fst)
    (hfresh : ∀ p ∈ shards, s.objects p.1 = none)
    (hnodup : List.Pairwise (· ≠ ·) (shards.map Prod.fst))
    (hneManifest : ∀ p ∈ shards, p.1 ≠ s.manifestKey)
    (hepoch : (s.objects s.manifestKey = none ∧ expectedEpoch = none) ∨
              (∃ mb cur, s.objects s.manifestKey = some mb ∧
                decodeManifest mb = .ok cur ∧ expectedEpoch = some cur.epoch)) :
    ∃ s',
      runCommitOps s (shards.map (fun p => CommitOp.putShard p.1 p.2) ++ [.casRoot expectedEpoch m]) = some s' ∧
      readCommitted s' = .ok (some (m, shards.map Prod.snd)) := by
  rcases putShards_succeeds s shards hfresh hnodup with ⟨s1, hrun1, hmk1, hshards1, hother1⟩
  have hmkNotIn : s.manifestKey ∉ shards.map Prod.fst := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨p, hp, heq⟩
    exact hneManifest p hp heq
  have hmkObj1 : s1.objects s1.manifestKey = s.objects s.manifestKey := by
    rw [hmk1]
    exact hother1 s.manifestKey hmkNotIn
  let s2 : ObjStore :=
    { s1 with objects := fun k' => if k' == s1.manifestKey then some (encodeManifest m) else s1.objects k' }
  have hcas : s1.casManifest expectedEpoch m = some s2 := by
    unfold ObjStore.casManifest
    rw [hmkObj1]
    rcases hepoch with ⟨hnone, rfl⟩ | ⟨mb, cur, hsome, hdec, rfl⟩
    · simp [hnone, s2]
    · simp [hsome, hdec, s2]
  refine ⟨s2, ?_, ?_⟩
  · rw [runCommitOps_append, hrun1]
    simp only [runCommitOps, runCommitOp, hcas]
  · unfold readCommitted
    have hmkRead : s2.objects s2.manifestKey = some (encodeManifest m) := by
      simp [s2]
    rw [hmkRead]
    simp only [bind, Except.bind, decodeManifest_encodeManifest]
    rw [hkeys]
    have hshards2 : ∀ p ∈ shards, s2.objects p.1 = some (encodeSegment p.2) := by
      intro p hp
      have hne : p.1 ≠ s1.manifestKey := by rw [hmk1]; exact hneManifest p hp
      simp [s2, beq_eq_false_iff_ne.mpr hne, hshards1 p hp]
    rw [readShards_of_shards s2 shards hshards2]

/-- Optimistic Concurrency Control (OCC) single-winner theorem:
    if two writers both attempt `casManifest` with the same `expectedEpoch` to manifests
    whose new epoch advances past `expectedEpoch`, then after the first writer succeeds,
    the second writer's CAS MUST fail (`none`) and the winner's manifest remains intact. -/
theorem occ_single_winner
    (s s1 : ObjStore) (expectedEpoch : Option Nat) (m1 m2 : Manifest)
    (hwinner : s.casManifest expectedEpoch m1 = some s1)
    (hadv : ∀ e, expectedEpoch = some e → e < m1.epoch) :
    s1.casManifest expectedEpoch m2 = none ∧
    (∃ b, s1.objects s1.manifestKey = some b ∧ decodeManifest b = .ok m1) := by
  have hs1 : s1.objects s1.manifestKey = some (encodeManifest m1) := by
    unfold ObjStore.casManifest at hwinner
    dsimp only at hwinner
    cases hobj : s.objects s.manifestKey with
    | none =>
      simp only [hobj] at hwinner
      split at hwinner
      · cases hwinner; simp
      · cases hwinner
    | some bytes =>
      simp only [hobj] at hwinner
      cases hdec : decodeManifest bytes with
      | error e => simp only [hdec] at hwinner; cases hwinner
      | ok cur =>
        simp only [hdec] at hwinner
        split at hwinner
        · cases hwinner; simp
        · cases hwinner
  have hne : (some m1.epoch == expectedEpoch) = false := by
    cases expectedEpoch with
    | none => rfl
    | some e =>
      have hlt : e < m1.epoch := hadv e rfl
      have hne' : m1.epoch ≠ e := by omega
      simp [beq_eq_false_iff_ne, hne']
  constructor
  · unfold ObjStore.casManifest
    dsimp only
    simp [hs1, decodeManifest_encodeManifest, hne]
  · exact ⟨encodeManifest m1, hs1, decodeManifest_encodeManifest m1⟩

/-! ## 4. Executable `IO` Local-Disk CoW Storage Interpreter -/

/-- Write a CoW checkpoint to `dir`:
    1. Ensures `dir` exists.
    2. Writes every shard `ByteArray` to `dir / key`.
    3. Writes the encoded `Manifest` to `dir / "MANIFEST.tmp"` and atomically commits
       via `IO.FS.rename` to `dir / "MANIFEST"`. -/
def writeCheckpointDisk
    (dir : System.FilePath) (m : Manifest) (shards : List (String × PSegment)) : IO Unit := do
  IO.FS.createDirAll dir
  for (key, seg) in shards do
    let shardPath := dir / key
    if let some parent := shardPath.parent then
      IO.FS.createDirAll parent
    IO.FS.writeBinFile shardPath (encodeSegment seg)
  let tmpPath := dir / "MANIFEST.tmp"
  let manifestPath := dir / "MANIFEST"
  IO.FS.writeBinFile tmpPath (encodeManifest m)
  IO.FS.rename tmpPath manifestPath

/-- Read and verify a CoW checkpoint from `dir`:
    reads `dir / "MANIFEST"`, decodes and verifies its checksum via `decodeManifest`,
    and reads + decodes every referenced shard via `decodeSegment`. -/
def readCheckpointDisk (dir : System.FilePath) : IO (Except String (Manifest × List PSegment)) := do
  let manifestPath := dir / "MANIFEST"
  let mBytes ← IO.FS.readBinFile manifestPath
  match decodeManifest mBytes with
  | .error err => return .error s!"manifest decode error: {err}"
  | .ok m =>
    let mut segs : List PSegment := []
    for key in m.shardKeys do
      let shardBytes ← IO.FS.readBinFile (dir / key)
      match decodeSegment shardBytes with
      | .error err => return .error s!"shard '{key}' decode error: {err}"
      | .ok seg => segs := segs ++ [seg]
    return .ok (m, segs)

end CypherLean.Distributed
