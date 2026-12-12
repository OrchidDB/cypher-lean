import CypherLean.Distributed.Storage
import CypherLean.Distributed.Engine

/-!
# Fast Binary TCP RPC Protocol & On-Disk Row Codecs

Pure Lean 4 (zero `sorry`) compact binary serialization for:
1. On-disk B+Tree row values and broadcast dimension rows (`Producer`, `Vendor`, `Person`,
   `ProductMV`, `OfferMV`, `ReviewMV`, and array batches thereof).
2. Coordinator ↔ Worker TCP RPC messages (`WorkerReq`, `WorkerResp`).

Uses a direct `ByteArray`-backed `ByteWriter` / `ByteReader` with LEB128 varints,
zig-zag signed integers, and raw UTF-8 byte slices (zero intermediate `List UInt8` or
`List Char` allocations).
-/

namespace CypherLean.Distributed.Proto

open CypherLean.Distributed

/-! ## 1. Fast `ByteWriter` & `ByteReader` Primitives -/

/-- Direct `ByteArray` buffer writer. Passing linearly allows in-place `ByteArray.push`. -/
structure ByteWriter where
  buf : ByteArray
  deriving Inhabited

/-- Zero-copy cursor over a `ByteArray` for decoding. -/
structure ByteReader where
  buf : ByteArray
  pos : Nat
  deriving Inhabited

namespace ByteWriter

@[inline] def withCapacity (cap : Nat := 128) : ByteWriter :=
  ⟨ByteArray.emptyWithCapacity cap⟩

@[inline] def finish (w : ByteWriter) : ByteArray :=
  w.buf

@[inline] def writeUInt8 (w : ByteWriter) (b : UInt8) : ByteWriter :=
  ⟨w.buf.push b⟩

@[inline] def writeBool (w : ByteWriter) (b : Bool) : ByteWriter :=
  ⟨w.buf.push (if b then 1 else 0)⟩

/-- Unsigned LEB128 varint encoding directly into the `ByteArray`. -/
@[inline] def writeNat (w : ByteWriter) (n : Nat) : ByteWriter := Id.run do
  let mut buf := w.buf
  let mut v := n
  while v >= 128 do
    buf := buf.push (UInt8.ofNat ((v &&& 0x7f) ||| 0x80))
    v := v >>> 7
  buf := buf.push (UInt8.ofNat v)
  return ⟨buf⟩

/-- Zig-zag + LEB128 signed integer encoding. -/
@[inline] def writeInt (w : ByteWriter) (i : Int) : ByteWriter :=
  w.writeNat (zigzagEncode i)

/-- Compact `Option Int` encoding: `0` for `none`, `1` + zig-zag varint for `some`. -/
@[inline] def writeOptionInt (w : ByteWriter) : Option Int → ByteWriter
  | none => w.writeUInt8 0
  | some v => (w.writeUInt8 1).writeInt v

/-- Length-prefixed raw UTF-8 string encoding. -/
@[inline] def writeString (w : ByteWriter) (s : String) : ByteWriter :=
  let utf8 := s.toUTF8
  let w := w.writeNat utf8.size
  ⟨w.buf ++ utf8⟩

/-- Length-prefixed array encoding. -/
@[inline] def writeArray (w : ByteWriter) (arr : Array α) (enc : ByteWriter → α → ByteWriter) :
    ByteWriter := Id.run do
  let mut w := w.writeNat arr.size
  for x in arr do
    w := enc w x
  return w

@[inline] def writeIntArray (w : ByteWriter) (arr : Array Int) : ByteWriter :=
  w.writeArray arr writeInt

@[inline] def writeIntPair (w : ByteWriter) (p : Int × Int) : ByteWriter :=
  (w.writeInt p.1).writeInt p.2

@[inline] def writeIntStringPair (w : ByteWriter) (p : Int × String) : ByteWriter :=
  (w.writeInt p.1).writeString p.2

end ByteWriter

namespace ByteReader

@[inline] def ofByteArray (buf : ByteArray) : ByteReader :=
  { buf, pos := 0 }

@[inline] def readUInt8 (r : ByteReader) : Except String (UInt8 × ByteReader) :=
  if r.pos < r.buf.size then
    .ok (r.buf.get! r.pos, { r with pos := r.pos + 1 })
  else
    .error "unexpected EOF while decoding UInt8"

@[inline] def readBool (r : ByteReader) : Except String (Bool × ByteReader) := do
  let (b, r) ← r.readUInt8
  match b with
  | 0 => .ok (false, r)
  | 1 => .ok (true, r)
  | _ => .error s!"invalid Bool tag: {b}"

/-- Unsigned LEB128 varint decoding directly from `ByteArray`. -/
@[inline] def readNat (r : ByteReader) : Except String (Nat × ByteReader) := do
  let sz := r.buf.size
  let mut pos := r.pos
  let mut acc : Nat := 0
  let mut shift : Nat := 0
  while pos < sz do
    let b := r.buf.get! pos
    pos := pos + 1
    let v := b.toNat
    if v < 128 then
      acc := acc + (v <<< shift)
      return (acc, { r with pos })
    else
      acc := acc + ((v - 128) <<< shift)
      shift := shift + 7
  .error "unexpected EOF while decoding Nat"

/-- Zig-zag + LEB128 signed integer decoding. -/
@[inline] def readInt (r : ByteReader) : Except String (Int × ByteReader) := do
  let (n, r) ← r.readNat
  .ok (zigzagDecode n, r)

@[inline] def readOptionInt (r : ByteReader) : Except String (Option Int × ByteReader) := do
  let (tag, r) ← r.readUInt8
  match tag with
  | 0 => .ok (none, r)
  | 1 =>
    let (v, r) ← r.readInt
    .ok (some v, r)
  | _ => .error s!"invalid Option Int tag: {tag}"

/-- Length-prefixed UTF-8 string decoding. -/
@[inline] def readString (r : ByteReader) : Except String (String × ByteReader) := do
  let (len, r) ← r.readNat
  if r.pos + len > r.buf.size then
    .error "unexpected EOF while decoding String"
  else
    let slice := r.buf.extract r.pos (r.pos + len)
    match String.fromUTF8? slice with
    | some s => .ok (s, { r with pos := r.pos + len })
    | none => .error "invalid UTF-8 while decoding String"

/-- Length-prefixed array decoding. -/
@[inline] def readArray (r : ByteReader) (dec : ByteReader → Except String (α × ByteReader)) :
    Except String (Array α × ByteReader) := do
  let (len, r0) ← r.readNat
  let mut r := r0
  let mut arr : Array α := Array.mkEmpty (min len 65536)
  for _ in [0:len] do
    let (x, r') ← dec r
    arr := arr.push x
    r := r'
  return (arr, r)

@[inline] def readIntArray (r : ByteReader) : Except String (Array Int × ByteReader) :=
  r.readArray readInt

@[inline] def readIntPair (r : ByteReader) : Except String ((Int × Int) × ByteReader) := do
  let (a, r) ← r.readInt
  let (b, r) ← r.readInt
  .ok ((a, b), r)

@[inline] def readIntStringPair (r : ByteReader) : Except String ((Int × String) × ByteReader) := do
  let (a, r) ← r.readInt
  let (s, r) ← r.readString
  .ok ((a, s), r)

end ByteReader

@[inline] private def runDecoder (bs : ByteArray)
    (dec : ByteReader → Except String (α × ByteReader)) : Except String α := do
  let (v, _) ← dec (ByteReader.ofByteArray bs)
  .ok v

/-! ## 2. Row Binary Codecs (TCP Wire & On-Disk B+Tree Values) -/

@[inline] def writeProducer (w : ByteWriter) (p : Producer) : ByteWriter :=
  (w.writeInt p.nr).writeString p.label

@[inline] def readProducer (r : ByteReader) : Except String (Producer × ByteReader) := do
  let (nr, r) ← r.readInt
  let (label, r) ← r.readString
  .ok ({ nr, label }, r)

def encodeProducer (p : Producer) : ByteArray :=
  (writeProducer (ByteWriter.withCapacity 64) p).finish

def decodeProducer (bs : ByteArray) : Except String Producer :=
  runDecoder bs readProducer

@[inline] def writeVendor (w : ByteWriter) (v : Vendor) : ByteWriter :=
  let w := w.writeInt v.nr
  let w := w.writeString v.label
  let w := w.writeString v.homepage
  w.writeString v.country

@[inline] def readVendor (r : ByteReader) : Except String (Vendor × ByteReader) := do
  let (nr, r) ← r.readInt
  let (label, r) ← r.readString
  let (homepage, r) ← r.readString
  let (country, r) ← r.readString
  .ok ({ nr, label, homepage, country }, r)

def encodeVendor (v : Vendor) : ByteArray :=
  (writeVendor (ByteWriter.withCapacity 128) v).finish

def decodeVendor (bs : ByteArray) : Except String Vendor :=
  runDecoder bs readVendor

@[inline] def writePerson (w : ByteWriter) (p : Person) : ByteWriter :=
  let w := w.writeInt p.nr
  let w := w.writeString p.name
  let w := w.writeString p.mboxSha1sum
  w.writeString p.country

@[inline] def readPerson (r : ByteReader) : Except String (Person × ByteReader) := do
  let (nr, r) ← r.readInt
  let (name, r) ← r.readString
  let (mboxSha1sum, r) ← r.readString
  let (country, r) ← r.readString
  .ok ({ nr, name, mboxSha1sum, country }, r)

def encodePerson (p : Person) : ByteArray :=
  (writePerson (ByteWriter.withCapacity 128) p).finish

def decodePerson (bs : ByteArray) : Except String Person :=
  runDecoder bs readPerson

@[inline] def writeProductMV (w : ByteWriter) (p : ProductMV) : ByteWriter :=
  let w := w.writeInt p.nr
  let w := w.writeString p.label
  let w := w.writeString p.comment
  let w := w.writeInt p.producer
  let w := w.writeOptionInt p.propertyNum1
  let w := w.writeOptionInt p.propertyNum2
  let w := w.writeOptionInt p.propertyNum3
  let w := w.writeOptionInt p.propertyNum4
  let w := w.writeString p.propertyTex1
  let w := w.writeString p.propertyTex2
  let w := w.writeString p.propertyTex3
  let w := w.writeString p.propertyTex4
  let w := w.writeString p.propertyTex5
  let w := w.writeIntArray p.features
  w.writeIntArray p.types

@[inline] def readProductMV (r : ByteReader) : Except String (ProductMV × ByteReader) := do
  let (nr, r) ← r.readInt
  let (label, r) ← r.readString
  let (comment, r) ← r.readString
  let (producer, r) ← r.readInt
  let (propertyNum1, r) ← r.readOptionInt
  let (propertyNum2, r) ← r.readOptionInt
  let (propertyNum3, r) ← r.readOptionInt
  let (propertyNum4, r) ← r.readOptionInt
  let (propertyTex1, r) ← r.readString
  let (propertyTex2, r) ← r.readString
  let (propertyTex3, r) ← r.readString
  let (propertyTex4, r) ← r.readString
  let (propertyTex5, r) ← r.readString
  let (features, r) ← r.readIntArray
  let (types, r) ← r.readIntArray
  .ok ({
    nr, label, comment, producer,
    propertyNum1, propertyNum2, propertyNum3, propertyNum4,
    propertyTex1, propertyTex2, propertyTex3, propertyTex4, propertyTex5,
    features, types
  }, r)

def encodeProductMV (p : ProductMV) : ByteArray :=
  (writeProductMV (ByteWriter.withCapacity 256) p).finish

def decodeProductMV (bs : ByteArray) : Except String ProductMV :=
  runDecoder bs readProductMV

@[inline] def writeOfferMV (w : ByteWriter) (o : OfferMV) : ByteWriter :=
  let w := w.writeInt o.nr
  let w := w.writeInt o.product
  let w := w.writeString o.productLabel
  let w := w.writeBool o.hasProduct
  let w := w.writeInt o.vendor
  let w := w.writeString o.vendorLabel
  let w := w.writeString o.vendorHomepage
  let w := w.writeString o.vendorCountry
  let w := w.writeBool o.hasVendor
  let w := w.writeInt o.priceCents
  let w := w.writeInt o.validFromMs
  let w := w.writeInt o.validToMs
  let w := w.writeInt o.deliveryDays
  w.writeString o.offerWebpage

@[inline] def readOfferMV (r : ByteReader) : Except String (OfferMV × ByteReader) := do
  let (nr, r) ← r.readInt
  let (product, r) ← r.readInt
  let (productLabel, r) ← r.readString
  let (hasProduct, r) ← r.readBool
  let (vendor, r) ← r.readInt
  let (vendorLabel, r) ← r.readString
  let (vendorHomepage, r) ← r.readString
  let (vendorCountry, r) ← r.readString
  let (hasVendor, r) ← r.readBool
  let (priceCents, r) ← r.readInt
  let (validFromMs, r) ← r.readInt
  let (validToMs, r) ← r.readInt
  let (deliveryDays, r) ← r.readInt
  let (offerWebpage, r) ← r.readString
  .ok ({
    nr, product, productLabel, hasProduct,
    vendor, vendorLabel, vendorHomepage, vendorCountry, hasVendor,
    priceCents, validFromMs, validToMs, deliveryDays, offerWebpage
  }, r)

def encodeOfferMV (o : OfferMV) : ByteArray :=
  (writeOfferMV (ByteWriter.withCapacity 256) o).finish

def decodeOfferMV (bs : ByteArray) : Except String OfferMV :=
  runDecoder bs readOfferMV

def encodeOfferList (xs : Array OfferMV) : ByteArray :=
  (ByteWriter.writeArray (ByteWriter.withCapacity (16 + xs.size * 128)) xs writeOfferMV).finish

def decodeOfferList (bs : ByteArray) : Except String (Array OfferMV) :=
  runDecoder bs (fun r => r.readArray readOfferMV)

@[inline] def writeReviewMV (w : ByteWriter) (rv : ReviewMV) : ByteWriter :=
  let w := w.writeInt rv.nr
  let w := w.writeInt rv.product
  let w := w.writeInt rv.person
  let w := w.writeString rv.personName
  let w := w.writeString rv.personMbox
  let w := w.writeString rv.personCountry
  let w := w.writeBool rv.hasPerson
  let w := w.writeInt rv.reviewDateMs
  let w := w.writeString rv.title
  let w := w.writeString rv.text
  let w := w.writeString rv.language
  let w := w.writeOptionInt rv.rating1
  let w := w.writeOptionInt rv.rating2
  let w := w.writeOptionInt rv.rating3
  w.writeOptionInt rv.rating4

@[inline] def readReviewMV (r : ByteReader) : Except String (ReviewMV × ByteReader) := do
  let (nr, r) ← r.readInt
  let (product, r) ← r.readInt
  let (person, r) ← r.readInt
  let (personName, r) ← r.readString
  let (personMbox, r) ← r.readString
  let (personCountry, r) ← r.readString
  let (hasPerson, r) ← r.readBool
  let (reviewDateMs, r) ← r.readInt
  let (title, r) ← r.readString
  let (text, r) ← r.readString
  let (language, r) ← r.readString
  let (rating1, r) ← r.readOptionInt
  let (rating2, r) ← r.readOptionInt
  let (rating3, r) ← r.readOptionInt
  let (rating4, r) ← r.readOptionInt
  .ok ({
    nr, product, person, personName, personMbox, personCountry, hasPerson,
    reviewDateMs, title, text, language,
    rating1, rating2, rating3, rating4
  }, r)

def encodeReviewMV (rv : ReviewMV) : ByteArray :=
  (writeReviewMV (ByteWriter.withCapacity 256) rv).finish

def decodeReviewMV (bs : ByteArray) : Except String ReviewMV :=
  runDecoder bs readReviewMV

def encodeReviewList (xs : Array ReviewMV) : ByteArray :=
  (ByteWriter.writeArray (ByteWriter.withCapacity (16 + xs.size * 128)) xs writeReviewMV).finish

def decodeReviewList (bs : ByteArray) : Except String (Array ReviewMV) :=
  runDecoder bs (fun r => r.readArray readReviewMV)

def encodeIntArray (xs : Array Int) : ByteArray :=
  (ByteWriter.writeIntArray (ByteWriter.withCapacity (8 + xs.size * 4)) xs).finish

def decodeIntArray (bs : ByteArray) : Except String (Array Int) :=
  runDecoder bs ByteReader.readIntArray

@[inline] def writeBsbmParams (w : ByteWriter) (p : BsbmParams) : ByteWriter :=
  let w := w.writeInt p.pt
  let w := w.writeInt p.pf1
  let w := w.writeInt p.pf2
  let w := w.writeInt p.pf3
  let w := w.writeInt p.prod
  let w := w.writeInt p.offerProd
  let w := w.writeInt p.review
  let w := w.writeInt p.offer
  w.writeInt p.cutoffMs

@[inline] def readBsbmParams (r : ByteReader) : Except String (BsbmParams × ByteReader) := do
  let (pt, r) ← r.readInt
  let (pf1, r) ← r.readInt
  let (pf2, r) ← r.readInt
  let (pf3, r) ← r.readInt
  let (prod, r) ← r.readInt
  let (offerProd, r) ← r.readInt
  let (review, r) ← r.readInt
  let (offer, r) ← r.readInt
  let (cutoffMs, r) ← r.readInt
  .ok ({ pt, pf1, pf2, pf3, prod, offerProd, review, offer, cutoffMs }, r)

/-! ## 3. RPC Request & Response Messages -/

/-- Coordinator → Worker RPC request message. -/
inductive WorkerReq where
  | ping
  | stats
  | ingestBatch
      (epoch : Nat)
      (watermark : Int)
      (producers : Array Producer)
      (vendors : Array Vendor)
      (persons : Array Person)
      (products : Array ProductMV)
      (typePairs : Array (Int × Int))
      (featPairs : Array (Int × Int))
      (offersByNr : Array OfferMV)
      (offersByProd : Array (Int × Array OfferMV))
      (reviewsByNr : Array ReviewMV)
      (reviewsByPerson : Array (Int × Array ReviewMV))
      (reviewsByProd : Array (Int × Array ReviewMV))
  | cdcOffers (epoch : Nat) (watermark : Int) (offers : Array OfferMV)
  | query (qid : Nat) (params : BsbmParams)
  | queryQ5Probe (prod : Int)
  | queryQ5Shard (prod : Int) (pnum1 pnum2 : Int) (features : Array Int)
  | queryQ9Person (reviewNr : Int)
  | queryQ9ByPerson (personNr : Int)
  | shutdown
  deriving Inhabited

/-- Worker → Coordinator RPC response message. -/
inductive WorkerResp where
  | pong (pid : Nat) (shardId : Nat)
  | statsResp (pid : Nat) (epoch : Nat) (watermark : Int) (diskBytes : Nat) (btreePages : Nat)
  | ack (epoch : Nat) (watermark : Int) (rowsApplied : Nat) (diskBytes : Nat)
  | queryCount (rows : Nat)
  | queryLabeledRows (rows : Array (Int × String))
  | q5ProbeResp (found : Bool) (pnum1 pnum2 : Int) (features : Array Int)
  | q9PersonResp (found : Bool) (personNr : Int)
  | err (msg : String)
  deriving Inhabited

@[inline] private def writeKeyedOffers (w : ByteWriter) (p : Int × Array OfferMV) : ByteWriter :=
  (w.writeInt p.1).writeArray p.2 writeOfferMV

@[inline] private def readKeyedOffers (r : ByteReader) :
    Except String ((Int × Array OfferMV) × ByteReader) := do
  let (k, r) ← r.readInt
  let (vs, r) ← r.readArray readOfferMV
  .ok ((k, vs), r)

@[inline] private def writeKeyedReviews (w : ByteWriter) (p : Int × Array ReviewMV) : ByteWriter :=
  (w.writeInt p.1).writeArray p.2 writeReviewMV

@[inline] private def readKeyedReviews (r : ByteReader) :
    Except String ((Int × Array ReviewMV) × ByteReader) := do
  let (k, r) ← r.readInt
  let (vs, r) ← r.readArray readReviewMV
  .ok ((k, vs), r)

/-- Encode a `WorkerReq` into a compact binary payload. -/
def encodeReq (req : WorkerReq) : ByteArray :=
  match req with
  | .ping =>
    (ByteWriter.withCapacity 4).writeUInt8 1 |>.finish
  | .stats =>
    (ByteWriter.withCapacity 4).writeUInt8 2 |>.finish
  | .ingestBatch epoch watermark producers vendors persons products typePairs featPairs
      offersByNr offersByProd reviewsByNr reviewsByPerson reviewsByProd =>
    let estCap :=
      256 + producers.size * 32 + vendors.size * 64 + persons.size * 64 +
      products.size * 192 + typePairs.size * 8 + featPairs.size * 8 +
      offersByNr.size * 128 + offersByProd.size * 128 +
      reviewsByNr.size * 128 + reviewsByPerson.size * 128 + reviewsByProd.size * 128
    let w := ByteWriter.withCapacity estCap
    let w := w.writeUInt8 3
    let w := w.writeNat epoch
    let w := w.writeInt watermark
    let w := w.writeArray producers writeProducer
    let w := w.writeArray vendors writeVendor
    let w := w.writeArray persons writePerson
    let w := w.writeArray products writeProductMV
    let w := w.writeArray typePairs ByteWriter.writeIntPair
    let w := w.writeArray featPairs ByteWriter.writeIntPair
    let w := w.writeArray offersByNr writeOfferMV
    let w := w.writeArray offersByProd writeKeyedOffers
    let w := w.writeArray reviewsByNr writeReviewMV
    let w := w.writeArray reviewsByPerson writeKeyedReviews
    let w := w.writeArray reviewsByProd writeKeyedReviews
    w.finish
  | .cdcOffers epoch watermark offers =>
    let w := ByteWriter.withCapacity (32 + offers.size * 128)
    let w := w.writeUInt8 4
    let w := w.writeNat epoch
    let w := w.writeInt watermark
    let w := w.writeArray offers writeOfferMV
    w.finish
  | .query qid params =>
    let w := ByteWriter.withCapacity 64
    let w := w.writeUInt8 5
    let w := w.writeNat qid
    let w := writeBsbmParams w params
    w.finish
  | .queryQ5Probe prod =>
    let w := ByteWriter.withCapacity 16
    let w := w.writeUInt8 6
    let w := w.writeInt prod
    w.finish
  | .queryQ5Shard prod pnum1 pnum2 features =>
    let w := ByteWriter.withCapacity (32 + features.size * 4)
    let w := w.writeUInt8 7
    let w := w.writeInt prod
    let w := w.writeInt pnum1
    let w := w.writeInt pnum2
    let w := w.writeIntArray features
    w.finish
  | .queryQ9Person reviewNr =>
    let w := ByteWriter.withCapacity 16
    let w := w.writeUInt8 8
    let w := w.writeInt reviewNr
    w.finish
  | .queryQ9ByPerson personNr =>
    let w := ByteWriter.withCapacity 16
    let w := w.writeUInt8 9
    let w := w.writeInt personNr
    w.finish
  | .shutdown =>
    (ByteWriter.withCapacity 4).writeUInt8 10 |>.finish

/-- Decode a binary payload into a `WorkerReq`. -/
def decodeReq (bs : ByteArray) : Except String WorkerReq := do
  let r := ByteReader.ofByteArray bs
  let (tag, r) ← r.readUInt8
  match tag with
  | 1 => .ok .ping
  | 2 => .ok .stats
  | 3 =>
    let (epoch, r) ← r.readNat
    let (watermark, r) ← r.readInt
    let (producers, r) ← r.readArray readProducer
    let (vendors, r) ← r.readArray readVendor
    let (persons, r) ← r.readArray readPerson
    let (products, r) ← r.readArray readProductMV
    let (typePairs, r) ← r.readArray ByteReader.readIntPair
    let (featPairs, r) ← r.readArray ByteReader.readIntPair
    let (offersByNr, r) ← r.readArray readOfferMV
    let (offersByProd, r) ← r.readArray readKeyedOffers
    let (reviewsByNr, r) ← r.readArray readReviewMV
    let (reviewsByPerson, r) ← r.readArray readKeyedReviews
    let (reviewsByProd, _) ← r.readArray readKeyedReviews
    .ok (.ingestBatch epoch watermark producers vendors persons products typePairs featPairs
      offersByNr offersByProd reviewsByNr reviewsByPerson reviewsByProd)
  | 4 =>
    let (epoch, r) ← r.readNat
    let (watermark, r) ← r.readInt
    let (offers, _) ← r.readArray readOfferMV
    .ok (.cdcOffers epoch watermark offers)
  | 5 =>
    let (qid, r) ← r.readNat
    let (params, _) ← readBsbmParams r
    .ok (.query qid params)
  | 6 =>
    let (prod, _) ← r.readInt
    .ok (.queryQ5Probe prod)
  | 7 =>
    let (prod, r) ← r.readInt
    let (pnum1, r) ← r.readInt
    let (pnum2, r) ← r.readInt
    let (features, _) ← r.readIntArray
    .ok (.queryQ5Shard prod pnum1 pnum2 features)
  | 8 =>
    let (reviewNr, _) ← r.readInt
    .ok (.queryQ9Person reviewNr)
  | 9 =>
    let (personNr, _) ← r.readInt
    .ok (.queryQ9ByPerson personNr)
  | 10 => .ok .shutdown
  | _ => .error s!"unknown WorkerReq tag: {tag}"

/-- Encode a `WorkerResp` into a compact binary payload. -/
def encodeResp (resp : WorkerResp) : ByteArray :=
  match resp with
  | .pong pid shardId =>
    let w := ByteWriter.withCapacity 24
    let w := w.writeUInt8 1
    let w := w.writeNat pid
    let w := w.writeNat shardId
    w.finish
  | .statsResp pid epoch watermark diskBytes btreePages =>
    let w := ByteWriter.withCapacity 48
    let w := w.writeUInt8 2
    let w := w.writeNat pid
    let w := w.writeNat epoch
    let w := w.writeInt watermark
    let w := w.writeNat diskBytes
    let w := w.writeNat btreePages
    w.finish
  | .ack epoch watermark rowsApplied diskBytes =>
    let w := ByteWriter.withCapacity 40
    let w := w.writeUInt8 3
    let w := w.writeNat epoch
    let w := w.writeInt watermark
    let w := w.writeNat rowsApplied
    let w := w.writeNat diskBytes
    w.finish
  | .queryCount rows =>
    let w := ByteWriter.withCapacity 16
    let w := w.writeUInt8 4
    let w := w.writeNat rows
    w.finish
  | .queryLabeledRows rows =>
    let w := ByteWriter.withCapacity (16 + rows.size * 32)
    let w := w.writeUInt8 5
    let w := w.writeArray rows ByteWriter.writeIntStringPair
    w.finish
  | .q5ProbeResp found pnum1 pnum2 features =>
    let w := ByteWriter.withCapacity (32 + features.size * 4)
    let w := w.writeUInt8 6
    let w := w.writeBool found
    let w := w.writeInt pnum1
    let w := w.writeInt pnum2
    let w := w.writeIntArray features
    w.finish
  | .q9PersonResp found personNr =>
    let w := ByteWriter.withCapacity 16
    let w := w.writeUInt8 7
    let w := w.writeBool found
    let w := w.writeInt personNr
    w.finish
  | .err msg =>
    let w := ByteWriter.withCapacity (16 + msg.utf8ByteSize)
    let w := w.writeUInt8 255
    let w := w.writeString msg
    w.finish

/-- Decode a binary payload into a `WorkerResp`. -/
def decodeResp (bs : ByteArray) : Except String WorkerResp := do
  let r := ByteReader.ofByteArray bs
  let (tag, r) ← r.readUInt8
  match tag with
  | 1 =>
    let (pid, r) ← r.readNat
    let (shardId, _) ← r.readNat
    .ok (.pong pid shardId)
  | 2 =>
    let (pid, r) ← r.readNat
    let (epoch, r) ← r.readNat
    let (watermark, r) ← r.readInt
    let (diskBytes, r) ← r.readNat
    let (btreePages, _) ← r.readNat
    .ok (.statsResp pid epoch watermark diskBytes btreePages)
  | 3 =>
    let (epoch, r) ← r.readNat
    let (watermark, r) ← r.readInt
    let (rowsApplied, r) ← r.readNat
    let (diskBytes, _) ← r.readNat
    .ok (.ack epoch watermark rowsApplied diskBytes)
  | 4 =>
    let (rows, _) ← r.readNat
    .ok (.queryCount rows)
  | 5 =>
    let (rows, _) ← r.readArray ByteReader.readIntStringPair
    .ok (.queryLabeledRows rows)
  | 6 =>
    let (found, r) ← r.readBool
    let (pnum1, r) ← r.readInt
    let (pnum2, r) ← r.readInt
    let (features, _) ← r.readIntArray
    .ok (.q5ProbeResp found pnum1 pnum2 features)
  | 7 =>
    let (found, r) ← r.readBool
    let (personNr, _) ← r.readInt
    .ok (.q9PersonResp found personNr)
  | 255 =>
    let (msg, _) ← r.readString
    .ok (.err msg)
  | _ => .error s!"unknown WorkerResp tag: {tag}"

end CypherLean.Distributed.Proto
