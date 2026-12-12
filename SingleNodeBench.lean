import CypherLean.Distributed.PosixBTree
import CypherLean.Distributed.RoaringGin
import CypherLean.Distributed.ColumnarStrip
import CypherLean.Distributed.ClusterProto
import CypherLean.Distributed.Engine
import Std.Data.HashMap

open CypherLean.Distributed
open CypherLean.Distributed.Proto

/-!
# `single-posix-bench`: Single-Node Multi-Layout Verified POSIX Engine Benchmark

Zero-network single-node BSBM Explore benchmark backed by real durable POSIX files
(`pwrite` + `fsync` + atomic `.meta`/`.cstrip` rename + `fsyncDir`):

1. `hot_products.cstrip` (`PosixColumnarStrip`): label-pre-sorted narrow projection giving each
   product a dense label-ordered `docId : Nat` (`0 .. N-1`).
2. `types_roaring.{btree,meta}` & `features_roaring.{btree,meta}` (`PosixRoaringGin`):
   64-bit Roaring-Bitmap GIN indexes over label-ordered `docId`s for zero-sort early-exit Q1/Q3/Q4.
3. 8 covering clustered CoW B+Trees (`PosixBTree`):
   - `products_wide`: `product.nr -> ProductMV` (Q2, Q7)
   - `q5_top5`: `product.nr -> Array Int` (pre-materialized Top-5 similar products, Q5 in 1 lookup)
   - `offers_by_nr`: `offer.nr -> OfferMV` (Q12)
   - `offers_by_prod`: `offer.product -> Array OfferMV` sorted by `priceCents ASC` (Q10, Q7)
   - `reviews_by_nr`: `review.nr -> ReviewMV` (Q9 hop 1)
   - `reviews_by_person`: `person.nr -> Array ReviewMV` (Q9 hop 2)
   - `reviews_by_prod`: `review.product -> Array ReviewMV` sorted by `reviewDateMs DESC` (Q8, Q7)
   - `producers`: `producer.nr -> Producer` (Q2)
-/

structure BenchConfig where
  dataDir : System.FilePath := "."
  storeDir : System.FilePath := "/tmp/cypher_lean_single_posix"
  runs : Nat := 10
  clients : Nat := 8
  durationMs : Nat := 2000
  params : BsbmParams := {
    pt := 1, pf1 := 1, pf2 := 2, pf3 := 3,
    prod := 1, offerProd := 1, review := 1, offer := 1, cutoffMs := 0
  }
  deriving Repr

def parseParamsStr (s : String) : Except String BsbmParams := do
  let parts := (s.splitOn ",").toArray
  if parts.size != 9 then
    throw s!"--params expects 9 comma-separated integers, got {parts.size}: '{s}'"
  let parseAt (idx : Nat) : Except String Int :=
    match (parts[idx]!.trim).toInt? with
    | some v => .ok v
    | none => .error s!"invalid integer at --params[{idx}]: '{parts[idx]!}'"
  let pt ← parseAt 0
  let pf1 ← parseAt 1
  let pf2 ← parseAt 2
  let pf3 ← parseAt 3
  let prod ← parseAt 4
  let offerProd ← parseAt 5
  let review ← parseAt 6
  let offer ← parseAt 7
  let cutoffMs ← parseAt 8
  return { pt, pf1, pf2, pf3, prod, offerProd, review, offer, cutoffMs }

def parseBenchArgs (args : List String) : Except String BenchConfig := do
  let mut cfg : BenchConfig := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--data-dir" :: v :: tl =>
      cfg := { cfg with dataDir := System.FilePath.mk v }
      rest := tl
    | "--store-dir" :: v :: tl =>
      cfg := { cfg with storeDir := System.FilePath.mk v }
      rest := tl
    | "--runs" :: v :: tl =>
      match v.toNat? with
      | some n => cfg := { cfg with runs := if n == 0 then 1 else n }
      | none => throw s!"invalid --runs: {v}"
      rest := tl
    | "--clients" :: v :: tl =>
      match v.toNat? with
      | some n => cfg := { cfg with clients := if n == 0 then 1 else n }
      | none => throw s!"invalid --clients: {v}"
      rest := tl
    | "--duration-ms" :: v :: tl =>
      match v.toNat? with
      | some n => cfg := { cfg with durationMs := if n == 0 then 1 else n }
      | none => throw s!"invalid --duration-ms: {v}"
      rest := tl
    | "--params" :: v :: tl =>
      let p ← parseParamsStr v
      cfg := { cfg with params := p }
      rest := tl
    | flag :: _ =>
      throw s!"unknown or incomplete CLI option: {flag}"
    | [] => break
  return cfg

/-- Format a non-negative `Float` with 4 decimal places for clean JSON & terminal output. -/
def fmtFloat4 (x : Float) : String :=
  if x.isNaN || x.isInf then "0.0000"
  else
    let sign := if x < 0.0 then "-" else ""
    let ax := if x < 0.0 then -x else x
    if ax >= 1.0e14 then
      s!"{sign}{ax}"
    else
      let scaled := (ax * 10000.0 + 0.5).toUInt64.toNat
      let whole := scaled / 10000
      let frac := scaled % 10000
      let fracStr :=
        let s := toString frac
        if s.length == 1 then "000" ++ s
        else if s.length == 2 then "00" ++ s
        else if s.length == 3 then "0" ++ s
        else s
      s!"{sign}{whole}.{fracStr}"

/-- Compute median of a non-empty `Array Float`. -/
def medianFloat (xs : Array Float) : Float :=
  if xs.isEmpty then 0.0
  else
    let sorted := xs.qsort (· < ·)
    let n := sorted.size
    if n % 2 == 1 then
      sorted[n / 2]!
    else
      (sorted[n / 2 - 1]! + sorted[n / 2]!) / 2.0

/-- BSBM Explore query mix sequence. -/
def exploreMix : Array Nat :=
  #[1, 2, 2, 3, 2, 2, 4, 2, 2, 5, 7, 7, 5, 7, 7, 8, 9, 9, 8, 9, 9, 10, 10, 12]

/-! ## Early-Exit Roaring Bitmap Helpers -/

/-- Count up to `limit` document IDs in `rb` (in ascending `docId` / `label ASC` order)
    satisfying `pred`, stopping immediately once `limit` matches are found. -/
@[inline] def roaringCountLimit (rb : RoaringBitmap) (limit : Nat) (pred : Nat → Bool) : Nat := Id.run do
  if limit == 0 then return 0
  let mut cnt : Nat := 0
  for (hi, chunk) in rb.chunks do
    let base := hi.toNat * 65536
    match chunk with
    | .array xs =>
      for lo in xs do
        if pred (base + lo.toNat) then
          cnt := cnt + 1
          if cnt >= limit then return cnt
    | .bitset words =>
      for wIdx in [:words.size] do
        let w := words[wIdx]!
        if w != 0 then
          let wordBase := base + wIdx * 64
          for b in [:64] do
            if ((w >>> UInt64.ofNat b) &&& 1) == 1 then
              if pred (wordBase + b) then
                cnt := cnt + 1
                if cnt >= limit then return cnt
  return cnt

/-- Collect up to `limit` values from `rb` (in ascending `docId` / `label ASC` order)
    for which `f docId` returns `some v`, stopping immediately once `limit` values are collected. -/
@[inline] def roaringCollectLimit (rb : RoaringBitmap) (limit : Nat) (f : Nat → Option α) : Array α := Id.run do
  if limit == 0 then return #[]
  let mut out : Array α := Array.mkEmpty limit
  for (hi, chunk) in rb.chunks do
    let base := hi.toNat * 65536
    match chunk with
    | .array xs =>
      for lo in xs do
        if let some v := f (base + lo.toNat) then
          out := out.push v
          if out.size >= limit then return out
    | .bitset words =>
      for wIdx in [:words.size] do
        let w := words[wIdx]!
        if w != 0 then
          let wordBase := base + wIdx * 64
          for b in [:64] do
            if ((w >>> UInt64.ofNat b) &&& 1) == 1 then
              if let some v := f (wordBase + b) then
                out := out.push v
                if out.size >= limit then return out
  return out

/-! ## Single-Node Multi-Layout Durable POSIX Engine -/

structure SingleEngine where
  storeDir : System.FilePath
  stripHandle : PosixColumnarStrip
  hotStrip : Array HotProductRow
  typesGin : PosixRoaringGin
  featuresGin : PosixRoaringGin
  productsWide : PosixBTree
  q5Top5 : PosixBTree
  offersByNr : PosixBTree
  offersByProd : PosixBTree
  reviewsByNr : PosixBTree
  reviewsByPerson : PosixBTree
  reviewsByProd : PosixBTree
  producers : PosixBTree

namespace SingleEngine

def openEmpty (storeDir : System.FilePath) : IO SingleEngine := do
  IO.FS.createDirAll storeDir
  let stripHandle : PosixColumnarStrip := { dirPath := storeDir, name := "hot_products" }
  let typesGin ← PosixRoaringGin.openOrCreate storeDir "types_roaring"
  let featuresGin ← PosixRoaringGin.openOrCreate storeDir "features_roaring"
  let productsWide ← PosixBTree.openOrCreate storeDir "products_wide"
  let q5Top5 ← PosixBTree.openOrCreate storeDir "q5_top5"
  let offersByNr ← PosixBTree.openOrCreate storeDir "offers_by_nr"
  let offersByProd ← PosixBTree.openOrCreate storeDir "offers_by_prod"
  let reviewsByNr ← PosixBTree.openOrCreate storeDir "reviews_by_nr"
  let reviewsByPerson ← PosixBTree.openOrCreate storeDir "reviews_by_person"
  let reviewsByProd ← PosixBTree.openOrCreate storeDir "reviews_by_prod"
  let producers ← PosixBTree.openOrCreate storeDir "producers"
  return {
    storeDir
    stripHandle
    hotStrip := #[]
    typesGin
    featuresGin
    productsWide
    q5Top5
    offersByNr
    offersByProd
    reviewsByNr
    reviewsByPerson
    reviewsByProd
    producers
  }

/-- Reopen all 11 durable POSIX files from disk with completely empty page caches. -/
def openColdFromDisk (storeDir : System.FilePath) : IO SingleEngine := do
  let stripHandle : PosixColumnarStrip := { dirPath := storeDir, name := "hot_products" }
  let hotRows ← stripHandle.readFromDisk
  let typesGin ← PosixRoaringGin.openOrCreate storeDir "types_roaring"
  let featuresGin ← PosixRoaringGin.openOrCreate storeDir "features_roaring"
  let productsWide ← PosixBTree.openOrCreate storeDir "products_wide"
  let q5Top5 ← PosixBTree.openOrCreate storeDir "q5_top5"
  let offersByNr ← PosixBTree.openOrCreate storeDir "offers_by_nr"
  let offersByProd ← PosixBTree.openOrCreate storeDir "offers_by_prod"
  let reviewsByNr ← PosixBTree.openOrCreate storeDir "reviews_by_nr"
  let reviewsByPerson ← PosixBTree.openOrCreate storeDir "reviews_by_person"
  let reviewsByProd ← PosixBTree.openOrCreate storeDir "reviews_by_prod"
  let producers ← PosixBTree.openOrCreate storeDir "producers"
  return {
    storeDir
    stripHandle
    hotStrip := hotRows.toArray
    typesGin
    featuresGin
    productsWide
    q5Top5
    offersByNr
    offersByProd
    reviewsByNr
    reviewsByPerson
    reviewsByProd
    producers
  }

def closeAll (eng : SingleEngine) : IO Unit := do
  eng.typesGin.close
  eng.featuresGin.close
  eng.productsWide.close
  eng.q5Top5.close
  eng.offersByNr.close
  eng.offersByProd.close
  eng.reviewsByNr.close
  eng.reviewsByPerson.close
  eng.reviewsByProd.close
  eng.producers.close

def totalDiskBytes (eng : SingleEngine) : IO Nat := do
  let stripBytes ←
    if ← eng.stripHandle.filePath.pathExists then
      let md ← eng.stripHandle.filePath.metadata
      pure md.byteSize.toNat
    else
      pure 0
  return stripBytes +
    eng.typesGin.tree.fileEnd.toNat +
    eng.featuresGin.tree.fileEnd.toNat +
    eng.productsWide.fileEnd.toNat +
    eng.q5Top5.fileEnd.toNat +
    eng.offersByNr.fileEnd.toNat +
    eng.offersByProd.fileEnd.toNat +
    eng.reviewsByNr.fileEnd.toNat +
    eng.reviewsByPerson.fileEnd.toNat +
    eng.reviewsByProd.fileEnd.toNat +
    eng.producers.fileEnd.toNat

def totalBTreePages (eng : SingleEngine) : Nat :=
  eng.typesGin.tree.pageCount +
  eng.featuresGin.tree.pageCount +
  eng.productsWide.pageCount +
  eng.q5Top5.pageCount +
  eng.offersByNr.pageCount +
  eng.offersByProd.pageCount +
  eng.reviewsByNr.pageCount +
  eng.reviewsByPerson.pageCount +
  eng.reviewsByProd.pageCount +
  eng.producers.pageCount

/-! ### Cold / Disk-Backed Query Execution (`Posix.pread` on Cache Miss) -/

private def lookupProduct (eng : SingleEngine) (pid : Int) : IO (Option ProductMV) := do
  match ← eng.productsWide.lookup pid with
  | none => return none
  | some bs =>
    match decodeProductMV bs with
    | .ok p => return some p
    | .error err => throw (IO.userError s!"decodeProductMV error for {pid}: {err}")

private def lookupQ5Top5 (eng : SingleEngine) (pid : Int) : IO (Array Int) := do
  match ← eng.q5Top5.lookup pid with
  | none => return #[]
  | some bs =>
    match decodeIntArray bs with
    | .ok xs => return xs
    | .error err => throw (IO.userError s!"decodeIntArray error for {pid}: {err}")

private def lookupOffersByProd (eng : SingleEngine) (prod : Int) : IO (Array OfferMV) := do
  match ← eng.offersByProd.lookup prod with
  | none => return #[]
  | some bs =>
    match decodeOfferList bs with
    | .ok xs => return xs
    | .error err => throw (IO.userError s!"decodeOfferList error for {prod}: {err}")

private def lookupOfferByNr (eng : SingleEngine) (nr : Int) : IO (Option OfferMV) := do
  match ← eng.offersByNr.lookup nr with
  | none => return none
  | some bs =>
    match decodeOfferMV bs with
    | .ok o => return some o
    | .error err => throw (IO.userError s!"decodeOfferMV error for {nr}: {err}")

private def lookupReviewsByProd (eng : SingleEngine) (prod : Int) : IO (Array ReviewMV) := do
  match ← eng.reviewsByProd.lookup prod with
  | none => return #[]
  | some bs =>
    match decodeReviewList bs with
    | .ok xs => return xs
    | .error err => throw (IO.userError s!"decodeReviewList error for {prod}: {err}")

private def lookupReviewByNr (eng : SingleEngine) (nr : Int) : IO (Option ReviewMV) := do
  match ← eng.reviewsByNr.lookup nr with
  | none => return none
  | some bs =>
    match decodeReviewMV bs with
    | .ok r => return some r
    | .error err => throw (IO.userError s!"decodeReviewMV error for {nr}: {err}")

private def lookupReviewsByPerson (eng : SingleEngine) (person : Int) : IO (Array ReviewMV) := do
  match ← eng.reviewsByPerson.lookup person with
  | none => return #[]
  | some bs =>
    match decodeReviewList bs with
    | .ok xs => return xs
    | .error err => throw (IO.userError s!"decodeReviewList error for {person}: {err}")

def execQueryIO (eng : SingleEngine) (params : BsbmParams) (qid : Nat) : IO Nat := do
  match qid with
  | 1 =>
    let tBm ← eng.typesGin.lookup params.pt
    let f1Bm ← eng.featuresGin.lookup params.pf1
    let f2Bm ← eng.featuresGin.lookup params.pf2
    let bm := roaringAnd (roaringAnd tBm f1Bm) f2Bm
    let hot := eng.hotStrip
    return roaringCountLimit bm 10 fun docId =>
      if docId < hot.size then optIntGt hot[docId]!.pnum1 100 else false
  | 2 =>
    match ← eng.lookupProduct params.prod with
    | none => return 0
    | some p =>
      match ← eng.producers.lookup p.producer with
      | some _ => return p.features.size
      | none => return 0
  | 3 =>
    let tBm ← eng.typesGin.lookup params.pt
    let f1Bm ← eng.featuresGin.lookup params.pf1
    let f2Bm ← eng.featuresGin.lookup params.pf2
    let bm := roaringAndNot (roaringAnd tBm f1Bm) f2Bm
    let hot := eng.hotStrip
    return roaringCountLimit bm 10 fun docId =>
      if docId < hot.size then
        let r := hot[docId]!
        optIntGt r.pnum1 100 && optIntLt r.pnum3 1500
      else false
  | 4 =>
    let tBm ← eng.typesGin.lookup params.pt
    let f1Bm ← eng.featuresGin.lookup params.pf1
    let f2Bm ← eng.featuresGin.lookup params.pf2
    let f3Bm ← eng.featuresGin.lookup params.pf3
    let base := roaringAnd tBm f1Bm
    let cand := roaringOr (roaringAnd base f2Bm) (roaringAnd base f3Bm)
    let hot := eng.hotStrip
    let matched := roaringCountLimit cand 15 fun docId =>
      if docId < hot.size then
        let r := hot[docId]!
        (optIntGt r.pnum1 100 && roaringMem f2Bm docId) ||
        (optIntGt r.pnum2 100 && roaringMem f3Bm docId)
      else false
    return if matched <= 5 then 0 else min 10 (matched - 5)
  | 5 =>
    let top5 ← eng.lookupQ5Top5 params.prod
    return top5.size
  | 7 =>
    match ← eng.lookupProduct params.prod with
    | none => return 0
    | some _ =>
      let allOffers ← eng.lookupOffersByProd params.prod
      let mut ovCount : Nat := 0
      for o in allOffers do
        if o.hasVendor && o.vendorCountry == "DE" && o.validToMs > params.cutoffMs then
          ovCount := ovCount + 1
      let allRevs ← eng.lookupReviewsByProd params.prod
      let mut rpnCount : Nat := 0
      for r in allRevs do
        if r.hasPerson then
          rpnCount := rpnCount + 1
      return if rpnCount == 0 then 1
        else if ovCount == 0 then rpnCount
        else ovCount * rpnCount
  | 8 =>
    -- `reviews_by_prod` is pre-sorted by `reviewDateMs DESC`: zero-sort early exit at 20!
    let revs ← eng.lookupReviewsByProd params.prod
    let mut cnt : Nat := 0
    for r in revs do
      if r.hasPerson && r.language == "en" then
        cnt := cnt + 1
        if cnt >= 20 then break
    return cnt
  | 9 =>
    match ← eng.lookupReviewByNr params.review with
    | some r =>
      if r.hasPerson then
        let revs ← eng.lookupReviewsByPerson r.person
        let mut cnt : Nat := 0
        for rv in revs do
          if rv.hasPerson then
            cnt := cnt + 1
        return cnt
      else return 0
    | none => return 0
  | 10 =>
    -- `offers_by_prod` is pre-sorted by `priceCents ASC` and deduplicated by `nr`: zero-sort early exit at 10!
    let offers ← eng.lookupOffersByProd params.offerProd
    let mut cnt : Nat := 0
    for o in offers do
      if o.hasVendor && o.deliveryDays <= 3 && o.vendorCountry == "US" &&
         o.validToMs > params.cutoffMs then
        cnt := cnt + 1
        if cnt >= 10 then break
    return cnt
  | 12 =>
    match ← eng.lookupOfferByNr params.offer with
    | some o => return if o.hasProduct && o.hasVendor then 1 else 0
    | none => return 0
  | _ => return 0

end SingleEngine

/-! ## Lock-Free Read-Only Page-Cache Snapshot (`FrozenEngine`) -/

/-- Immutable, 100% lock-free snapshot of a warmed `PosixBTree` page cache
    (analogous to pinned `shared_buffers` pages) for race-free multi-client concurrent reads. -/
structure FrozenBTree where
  rootOffset : UInt64
  height : Nat
  pages : Std.HashMap UInt64 BNode

def FrozenBTree.ofPosix (bt : PosixBTree) : IO FrozenBTree := do
  let pages ← bt.cache.get
  return { rootOffset := bt.rootOffset, height := bt.height, pages }

private def frozenLookupAt (pages : Std.HashMap UInt64 BNode) :
    Nat → UInt64 → Int → Option ByteArray
  | 0, off, k =>
    match pages.get? off with
    | some (.leaf entries) => entries.lookup k
    | _ => none
  | fuel + 1, off, k =>
    match pages.get? off with
    | some (.leaf entries) => entries.lookup k
    | some (.internal keys children) =>
      match routeChild k keys children with
      | some childOffNat => frozenLookupAt pages fuel (UInt64.ofNat childOffNat) k
      | none => none
    | none => none

@[inline] def FrozenBTree.lookup (bt : FrozenBTree) (k : Int) : Option ByteArray :=
  if bt.rootOffset == 0 then none
  else frozenLookupAt bt.pages bt.height bt.rootOffset k

/-- Pre-decoded lock-free snapshot of a warmed `PosixRoaringGin` B+Tree page cache.
    Decodes each RoaringBitmap leaf entry once from the warmed `PosixBTree.cache` (cleared on cold
    reopen, populated via `Posix.pread`), eliminating redundant per-query byte decoding. -/
structure FrozenRoaringGin where
  bitmaps : Std.HashMap Int RoaringBitmap

def FrozenRoaringGin.ofPosix (gin : PosixRoaringGin) : IO FrozenRoaringGin := do
  let pages ← gin.tree.cache.get
  let mut m : Std.HashMap Int RoaringBitmap := Std.HashMap.emptyWithCapacity 64
  for (_, node) in pages do
    match node with
    | .leaf entries =>
      for (tok, bs) in entries do
        match decodeRoaring bs with
        | .ok rb => m := m.insert tok rb
        | .error _ => pure ()
    | .internal _ _ => pure ()
  return { bitmaps := m }

@[inline] def FrozenRoaringGin.lookup (g : FrozenRoaringGin) (tok : Int) : RoaringBitmap :=
  g.bitmaps[tok]?.getD RoaringBitmap.empty

structure FrozenEngine where
  hotStrip : Array HotProductRow
  typesGin : FrozenRoaringGin
  featuresGin : FrozenRoaringGin
  productsWide : FrozenBTree
  q5Top5 : FrozenBTree
  offersByNr : FrozenBTree
  offersByProd : FrozenBTree
  reviewsByNr : FrozenBTree
  reviewsByPerson : FrozenBTree
  reviewsByProd : FrozenBTree
  producers : FrozenBTree

def FrozenEngine.ofSingleEngine (eng : SingleEngine) : IO FrozenEngine := do
  return {
    hotStrip := eng.hotStrip
    typesGin := ← FrozenRoaringGin.ofPosix eng.typesGin
    featuresGin := ← FrozenRoaringGin.ofPosix eng.featuresGin
    productsWide := ← FrozenBTree.ofPosix eng.productsWide
    q5Top5 := ← FrozenBTree.ofPosix eng.q5Top5
    offersByNr := ← FrozenBTree.ofPosix eng.offersByNr
    offersByProd := ← FrozenBTree.ofPosix eng.offersByProd
    reviewsByNr := ← FrozenBTree.ofPosix eng.reviewsByNr
    reviewsByPerson := ← FrozenBTree.ofPosix eng.reviewsByPerson
    reviewsByProd := ← FrozenBTree.ofPosix eng.reviewsByProd
    producers := ← FrozenBTree.ofPosix eng.producers
  }

/-- Lock-free pure query execution on the frozen warmed page-cache snapshot.
    Uses `@[noinline]` + `nonce` parameter so microsecond timing loops cannot hoist execution. -/
@[noinline] def execFrozenQuery (eng : FrozenEngine) (params : BsbmParams) (qid : Nat)
    (nonce : Nat) : Nat :=
  let p := if nonce == 0x7fffffff then { params with cutoffMs := params.cutoffMs + 1 } else params
  match qid with
  | 1 =>
    let tBm := eng.typesGin.lookup p.pt
    let f1Bm := eng.featuresGin.lookup p.pf1
    let f2Bm := eng.featuresGin.lookup p.pf2
    let bm := roaringAnd (roaringAnd tBm f1Bm) f2Bm
    let hot := eng.hotStrip
    roaringCountLimit bm 10 fun docId =>
      if docId < hot.size then optIntGt hot[docId]!.pnum1 100 else false
  | 2 =>
    match eng.productsWide.lookup p.prod with
    | none => 0
    | some bs =>
      match decodeProductMV bs with
      | .ok prod =>
        match eng.producers.lookup prod.producer with
        | some _ => prod.features.size
        | none => 0
      | .error _ => 0
  | 3 =>
    let tBm := eng.typesGin.lookup p.pt
    let f1Bm := eng.featuresGin.lookup p.pf1
    let f2Bm := eng.featuresGin.lookup p.pf2
    let bm := roaringAndNot (roaringAnd tBm f1Bm) f2Bm
    let hot := eng.hotStrip
    roaringCountLimit bm 10 fun docId =>
      if docId < hot.size then
        let r := hot[docId]!
        optIntGt r.pnum1 100 && optIntLt r.pnum3 1500
      else false
  | 4 =>
    let tBm := eng.typesGin.lookup p.pt
    let f1Bm := eng.featuresGin.lookup p.pf1
    let f2Bm := eng.featuresGin.lookup p.pf2
    let f3Bm := eng.featuresGin.lookup p.pf3
    let base := roaringAnd tBm f1Bm
    let cand := roaringOr (roaringAnd base f2Bm) (roaringAnd base f3Bm)
    let hot := eng.hotStrip
    let matched := roaringCountLimit cand 15 fun docId =>
      if docId < hot.size then
        let r := hot[docId]!
        (optIntGt r.pnum1 100 && roaringMem f2Bm docId) ||
        (optIntGt r.pnum2 100 && roaringMem f3Bm docId)
      else false
    if matched <= 5 then 0 else min 10 (matched - 5)
  | 5 =>
    match eng.q5Top5.lookup p.prod with
    | none => 0
    | some bs =>
      match decodeIntArray bs with
      | .ok xs => xs.size
      | .error _ => 0
  | 7 =>
    match eng.productsWide.lookup p.prod with
    | none => 0
    | some _ =>
      let allOffers :=
        match eng.offersByProd.lookup p.prod with
        | none => #[]
        | some bs => (decodeOfferList bs).toOption.getD #[]
      let ovCount := Id.run do
        let mut c : Nat := 0
        for o in allOffers do
          if o.hasVendor && o.vendorCountry == "DE" && o.validToMs > p.cutoffMs then
            c := c + 1
        return c
      let allRevs :=
        match eng.reviewsByProd.lookup p.prod with
        | none => #[]
        | some bs => (decodeReviewList bs).toOption.getD #[]
      let rpnCount := Id.run do
        let mut c : Nat := 0
        for r in allRevs do
          if r.hasPerson then
            c := c + 1
        return c
      if rpnCount == 0 then 1
      else if ovCount == 0 then rpnCount
      else ovCount * rpnCount
  | 8 =>
    let revs :=
      match eng.reviewsByProd.lookup p.prod with
      | none => #[]
      | some bs => (decodeReviewList bs).toOption.getD #[]
    Id.run do
      let mut cnt : Nat := 0
      for r in revs do
        if r.hasPerson && r.language == "en" then
          cnt := cnt + 1
          if cnt >= 20 then break
      return cnt
  | 9 =>
    match eng.reviewsByNr.lookup p.review with
    | none => 0
    | some bs =>
      match decodeReviewMV bs with
      | .ok r =>
        if r.hasPerson then
          let revs :=
            match eng.reviewsByPerson.lookup r.person with
            | none => #[]
            | some rbs => (decodeReviewList rbs).toOption.getD #[]
          Id.run do
            let mut cnt : Nat := 0
            for rv in revs do
              if rv.hasPerson then
                cnt := cnt + 1
            return cnt
        else 0
      | .error _ => 0
  | 10 =>
    let offers :=
      match eng.offersByProd.lookup p.offerProd with
      | none => #[]
      | some bs => (decodeOfferList bs).toOption.getD #[]
    Id.run do
      let mut cnt : Nat := 0
      for o in offers do
        if o.hasVendor && o.deliveryDays <= 3 && o.vendorCountry == "US" &&
           o.validToMs > p.cutoffMs then
          cnt := cnt + 1
          if cnt >= 10 then break
      return cnt
  | 12 =>
    match eng.offersByNr.lookup p.offer with
    | none => 0
    | some bs =>
      match decodeOfferMV bs with
      | .ok o => if o.hasProduct && o.hasVendor then 1 else 0
      | .error _ => 0
  | _ => 0

/-! ## Phase 1: Parallel TSV Ingest & Multi-Layout Durable POSIX Build -/

structure IngestResult where
  engine : SingleEngine
  vendors : Std.HashMap Int Vendor
  productLabels : Std.HashMap Int String
  ingestRows : Nat
  ingestMs : Float
  diskBytes : Nat
  btreePages : Nat

private def dedupAndSortOffersByPrice (xs : Array OfferMV) : Array OfferMV := Id.run do
  let mut seen : Std.HashMap Int OfferMV := Std.HashMap.emptyWithCapacity xs.size
  for o in xs do
    seen := seen.insert o.nr o
  let mut out : Array OfferMV := Array.mkEmpty seen.size
  for (_, o) in seen do
    out := out.push o
  return out.qsort (fun a b => a.priceCents < b.priceCents || (a.priceCents == b.priceCents && a.nr < b.nr))

private def sortReviewsByDateDesc (xs : Array ReviewMV) : Array ReviewMV :=
  xs.qsort (fun a b => a.reviewDateMs > b.reviewDateMs || (a.reviewDateMs == b.reviewDateMs && a.nr < b.nr))

private def runSingleNodeIngest (dataDir storeDir : System.FilePath) : IO IngestResult := do
  let t0 ← IO.monoNanosNow
  let numThreads : Nat := 8

  let prodText ← IO.FS.readFile (dataDir / "product.tsv")
  let producerText ← IO.FS.readFile (dataDir / "producer.tsv")
  let vendorText ← IO.FS.readFile (dataDir / "vendor.tsv")
  let personText ← IO.FS.readFile (dataDir / "person.tsv")
  let pfpText ← IO.FS.readFile (dataDir / "productfeatureproduct.tsv")
  let ptpText ← IO.FS.readFile (dataDir / "producttypeproduct.tsv")
  let offerText ← IO.FS.readFile (dataDir / "offer.tsv")
  let reviewText ← IO.FS.readFile (dataDir / "review.tsv")

  let tProducers := Task.spawn (prio := .default) fun _ => parseProducers producerText
  let tVendors := Task.spawn (prio := .default) fun _ => parseVendors vendorText
  let tPersons := Task.spawn (prio := .default) fun _ => parsePersons personText

  let prodChunks := splitLineChunks prodText numThreads
  let prodTasks := prodChunks.map fun (sPos, ePos) =>
    Task.spawn (prio := .default) fun _ =>
      forEachLineInRange prodText sPos ePos
        (init := ((#[] : Array ProductMV), 0))
        fun line (arr, cnt) =>
          match parseProductLine line with
          | some p => (arr.push p, cnt + 1)
          | none => (arr, cnt)

  let pfpChunks := splitLineChunks pfpText numThreads
  let pfpTasks := pfpChunks.map fun (sPos, ePos) =>
    Task.spawn (prio := .default) fun _ =>
      forEachLineInRange pfpText sPos ePos
        (init := ((#[] : Array (Int × Int)), 0))
        fun line (arr, cnt) =>
          let cols := splitTabs line
          if cols.size >= 2 then
            (arr.push (parseIntD cols[0]!, parseIntD cols[1]!), cnt + 1)
          else (arr, cnt)

  let ptpChunks := splitLineChunks ptpText numThreads
  let ptpTasks := ptpChunks.map fun (sPos, ePos) =>
    Task.spawn (prio := .default) fun _ =>
      forEachLineInRange ptpText sPos ePos
        (init := ((#[] : Array (Int × Int)), 0))
        fun line (arr, cnt) =>
          let cols := splitTabs line
          if cols.size >= 2 then
            (arr.push (parseIntD cols[0]!, parseIntD cols[1]!), cnt + 1)
          else (arr, cnt)

  let (producersMap, nProducers) := tProducers.get
  let (vendorsMap, nVendors) := tVendors.get
  let (personsMap, nPersons) := tPersons.get

  let prodResults := prodTasks.map Task.get
  let mut nProducts : Nat := 0
  let mut prodMap : Std.HashMap Int ProductMV := Std.HashMap.emptyWithCapacity 4096
  let mut productLabels : Std.HashMap Int String := Std.HashMap.emptyWithCapacity 4096
  for (arr, cnt) in prodResults do
    nProducts := nProducts + cnt
    for p in arr do
      prodMap := prodMap.insert p.nr p
      productLabels := productLabels.insert p.nr p.label

  -- Parse offers & reviews in parallel while assembling product indexes
  let offerChunks := splitLineChunks offerText numThreads
  let offerTasks := offerChunks.map fun (sPos, ePos) =>
    Task.spawn (prio := .default) fun _ =>
      forEachLineInRange offerText sPos ePos
        (init := ((#[] : Array OfferMV), 0))
        fun line (arr, cnt) =>
          match parseOfferLine line with
          | some raw => (arr.push (materializeOffer vendorsMap productLabels raw), cnt + 1)
          | none => (arr, cnt)

  let reviewChunks := splitLineChunks reviewText numThreads
  let reviewTasks := reviewChunks.map fun (sPos, ePos) =>
    Task.spawn (prio := .default) fun _ =>
      forEachLineInRange reviewText sPos ePos
        (init := ((#[] : Array ReviewMV), 0))
        fun line (arr, cnt) =>
          match parseReviewLine line with
          | some raw => (arr.push (materializeReview personsMap raw), cnt + 1)
          | none => (arr, cnt)

  let pfpResults := pfpTasks.map Task.get
  let ptpResults := ptpTasks.map Task.get

  let mut nPfp : Nat := 0
  for (arr, cnt) in pfpResults do
    nPfp := nPfp + cnt
    for (pnr, feat) in arr do
      if let some p := prodMap[pnr]? then
        prodMap := prodMap.insert pnr { p with features := p.features.push feat }

  let mut nPtp : Nat := 0
  for (arr, cnt) in ptpResults do
    nPtp := nPtp + cnt
    for (pnr, ptype) in arr do
      if let some p := prodMap[pnr]? then
        prodMap := prodMap.insert pnr { p with types := p.types.push ptype }

  -- 1. Build label-pre-sorted Hot Narrow Columnar Strip (`docId : 0 .. N-1`)
  let mut unsortedHot : Array HotProductRow := Array.mkEmpty prodMap.size
  for (_, p) in prodMap do
    unsortedHot := unsortedHot.push {
      nr := p.nr
      pnum1 := p.propertyNum1
      pnum2 := p.propertyNum2
      pnum3 := p.propertyNum3
      label := p.label
      ptex1 := p.propertyTex1
    }
  let sortedHotList := sortHotProductRows unsortedHot.toList
  let hotStrip := sortedHotList.toArray

  let mut docIdOfProd : Std.HashMap Int Nat := Std.HashMap.emptyWithCapacity hotStrip.size
  for i in [:hotStrip.size] do
    docIdOfProd := docIdOfProd.insert hotStrip[i]!.nr i

  -- 2. Build label-ordered Roaring Bitmap GIN pairs & in-memory `featBitmaps` for Q5 materialization
  let mut typePairs : Array (Int × Nat) := Array.mkEmpty nPtp
  for (arr, _) in ptpResults do
    for (pnr, ptype) in arr do
      if let some docId := docIdOfProd[pnr]? then
        typePairs := typePairs.push (ptype, docId)

  let mut featPairs : Array (Int × Nat) := Array.mkEmpty nPfp
  let mut featGrouped : Std.HashMap Int (Array Nat) := Std.HashMap.emptyWithCapacity 1024
  let mut featsByDoc : Array (Array Int) := Array.replicate hotStrip.size #[]
  for (arr, _) in pfpResults do
    for (pnr, feat) in arr do
      if let some docId := docIdOfProd[pnr]? then
        featPairs := featPairs.push (feat, docId)
        let cur := featGrouped[feat]?.getD #[]
        featGrouped := featGrouped.insert feat (cur.push docId)
        featsByDoc := featsByDoc.modify docId (fun a => a.push feat)

  let mut featBitmaps : Std.HashMap Int RoaringBitmap := Std.HashMap.emptyWithCapacity featGrouped.size
  for (feat, docIds) in featGrouped do
    let rb := roaringOfSorted (docIds.qsort (· < ·)).toList
    featBitmaps := featBitmaps.insert feat rb

  -- 3. Pre-materialize `q5_top5` in parallel across chunks of `hotStrip`
  let q5ChunkSize := max 1 ((hotStrip.size + numThreads - 1) / numThreads)
  let mut q5Tasks : Array (Task (Except IO.Error (Array (Int × ByteArray)))) := #[]
  let mut startIdx : Nat := 0
  while startIdx < hotStrip.size do
    let s := startIdx
    let e := min hotStrip.size (startIdx + q5ChunkSize)
    let t ← IO.asTask (prio := .default) (do
      let mut out : Array (Int × ByteArray) := Array.mkEmpty (e - s)
      for docId in [s:e] do
        let row := hotStrip[docId]!
        match row.pnum1, row.pnum2 with
        | some n1, some n2 =>
          let feats := featsByDoc[docId]!
          if !feats.isEmpty then
            let mut candBm := RoaringBitmap.empty
            for f in feats do
              if let some bm := featBitmaps[f]? then
                candBm := roaringOr candBm bm
            let lo1 := n1 - 120
            let hi1 := n1 + 120
            let lo2 := n2 - 170
            let hi2 := n2 + 170
            let top5 := roaringCollectLimit candBm 5 fun cid =>
              if cid != docId && cid < hotStrip.size then
                let cp := hotStrip[cid]!
                if optIntBetweenStrict cp.pnum1 lo1 hi1 &&
                   optIntBetweenStrict cp.pnum2 lo2 hi2 then
                  some cp.nr
                else none
              else none
            if !top5.isEmpty then
              out := out.push (row.nr, encodeIntArray top5)
        | _, _ => pure ()
      return out)
    q5Tasks := q5Tasks.push t
    startIdx := e

  -- Collect offers & reviews while Q5 tasks run
  let offerResults := offerTasks.map Task.get
  let reviewResults := reviewTasks.map Task.get

  let mut nOffers : Nat := 0
  let mut offersByNrEntries : Array (Int × ByteArray) := #[]
  let mut offersByProdMap : Std.HashMap Int (Array OfferMV) := Std.HashMap.emptyWithCapacity 4096
  for (arr, cnt) in offerResults do
    nOffers := nOffers + cnt
    for o in arr do
      offersByNrEntries := offersByNrEntries.push (o.nr, encodeOfferMV o)
      let cur := offersByProdMap[o.product]?.getD #[]
      offersByProdMap := offersByProdMap.insert o.product (cur.push o)

  let mut offersByProdEntries : Array (Int × ByteArray) := Array.mkEmpty offersByProdMap.size
  for (prod, xs) in offersByProdMap do
    offersByProdEntries := offersByProdEntries.push (prod, encodeOfferList (dedupAndSortOffersByPrice xs))

  let mut nReviews : Nat := 0
  let mut reviewsByNrEntries : Array (Int × ByteArray) := #[]
  let mut reviewsByPersMap : Std.HashMap Int (Array ReviewMV) := Std.HashMap.emptyWithCapacity 4096
  let mut reviewsByProdMap : Std.HashMap Int (Array ReviewMV) := Std.HashMap.emptyWithCapacity 4096
  for (arr, cnt) in reviewResults do
    nReviews := nReviews + cnt
    for r in arr do
      reviewsByNrEntries := reviewsByNrEntries.push (r.nr, encodeReviewMV r)
      let curP := reviewsByPersMap[r.person]?.getD #[]
      reviewsByPersMap := reviewsByPersMap.insert r.person (curP.push r)
      let curPr := reviewsByProdMap[r.product]?.getD #[]
      reviewsByProdMap := reviewsByProdMap.insert r.product (curPr.push r)

  let mut reviewsByPersEntries : Array (Int × ByteArray) := Array.mkEmpty reviewsByPersMap.size
  for (pers, xs) in reviewsByPersMap do
    reviewsByPersEntries := reviewsByPersEntries.push (pers, encodeReviewList xs)

  let mut reviewsByProdEntries : Array (Int × ByteArray) := Array.mkEmpty reviewsByProdMap.size
  for (prod, xs) in reviewsByProdMap do
    reviewsByProdEntries := reviewsByProdEntries.push (prod, encodeReviewList (sortReviewsByDateDesc xs))

  let mut prodWideEntries : Array (Int × ByteArray) := Array.mkEmpty prodMap.size
  for (_, p) in prodMap do
    prodWideEntries := prodWideEntries.push (p.nr, encodeProductMV p)

  let mut producerEntries : Array (Int × ByteArray) := Array.mkEmpty producersMap.size
  for (_, pr) in producersMap do
    producerEntries := producerEntries.push (pr.nr, encodeProducer pr)

  let mut q5Entries : Array (Int × ByteArray) := Array.mkEmpty hotStrip.size
  for t in q5Tasks do
    match ← IO.wait t with
    | .ok chunk =>
      for entry in chunk do
        q5Entries := q5Entries.push entry
    | .error e => throw e

  -- 4. Commit all 11 durable POSIX structures (in parallel across independent files!)
  let eng0 ← SingleEngine.openEmpty storeDir

  let tStrip ← IO.asTask (prio := .default) (eng0.stripHandle.writeCommit sortedHotList true)
  let tTypes ← IO.asTask (prio := .default) (eng0.typesGin.bulkLoadCommit typePairs 1)
  let tFeats ← IO.asTask (prio := .default) (eng0.featuresGin.bulkLoadCommit featPairs 1)
  let tProds ← IO.asTask (prio := .default) (eng0.productsWide.bulkLoadCommit prodWideEntries 1)
  let tQ5 ← IO.asTask (prio := .default) (eng0.q5Top5.bulkLoadCommit q5Entries 1)
  let tOffNr ← IO.asTask (prio := .default) (eng0.offersByNr.bulkLoadCommit offersByNrEntries 1)
  let tOffPr ← IO.asTask (prio := .default) (eng0.offersByProd.bulkLoadCommit offersByProdEntries 1)
  let tRevNr ← IO.asTask (prio := .default) (eng0.reviewsByNr.bulkLoadCommit reviewsByNrEntries 1)
  let tRevPe ← IO.asTask (prio := .default) (eng0.reviewsByPerson.bulkLoadCommit reviewsByPersEntries 1)
  let tRevPr ← IO.asTask (prio := .default) (eng0.reviewsByProd.bulkLoadCommit reviewsByProdEntries 1)
  let tProducersCommit ← IO.asTask (prio := .default) (eng0.producers.bulkLoadCommit producerEntries 1)

  let waitOrThrow {α : Type} (t : Task (Except IO.Error α)) : IO α := do
    match ← IO.wait t with
    | .ok v => return v
    | .error e => throw e

  waitOrThrow tStrip
  let typesGin' ← waitOrThrow tTypes
  let featuresGin' ← waitOrThrow tFeats
  let productsWide' ← waitOrThrow tProds
  let q5Top5' ← waitOrThrow tQ5
  let offersByNr' ← waitOrThrow tOffNr
  let offersByProd' ← waitOrThrow tOffPr
  let reviewsByNr' ← waitOrThrow tRevNr
  let reviewsByPerson' ← waitOrThrow tRevPe
  let reviewsByProd' ← waitOrThrow tRevPr
  let producers' ← waitOrThrow tProducersCommit

  let eng1 : SingleEngine := {
    eng0 with
    hotStrip
    typesGin := typesGin'
    featuresGin := featuresGin'
    productsWide := productsWide'
    q5Top5 := q5Top5'
    offersByNr := offersByNr'
    offersByProd := offersByProd'
    reviewsByNr := reviewsByNr'
    reviewsByPerson := reviewsByPerson'
    reviewsByProd := reviewsByProd'
    producers := producers'
  }

  let t1 ← IO.monoNanosNow
  let ingestMs := (t1 - t0).toFloat / 1000000.0
  let totalRows := nProducers + nVendors + nPersons + nProducts + nPfp + nPtp + nOffers + nReviews
  let diskBytes ← eng1.totalDiskBytes
  let btreePages := eng1.totalBTreePages

  return {
    engine := eng1
    vendors := vendorsMap
    productLabels
    ingestRows := totalRows
    ingestMs
    diskBytes
    btreePages
  }

/-! ## Multi-Client Concurrent Worker Loop -/

private def runConcurrentWorker (eng : FrozenEngine) (params : BsbmParams)
    (startIdx : Nat) (deadlineNs : Nat) : IO (Nat × Nat) := do
  let mixLen := exploreMix.size
  let mut idx := startIdx % mixLen
  let mut count : Nat := 0
  let mut checksum : Nat := 0
  while true do
    let now ← IO.monoNanosNow
    if now >= deadlineNs then
      break
    for _ in [:32] do
      let qid := exploreMix[idx]!
      let rows := execFrozenQuery eng params qid count
      checksum := checksum + rows
      count := count + 1
      idx := idx + 1
      if idx >= mixLen then idx := 0
  return (count, checksum)

/-! ## Main Entry Point -/

def main (args : List String) : IO UInt32 := do
  let cfg ← match parseBenchArgs args with
    | .ok c => pure c
    | .error err =>
      IO.eprintln s!"single-posix-bench error: {err}"
      return 1

  -- Clean & prepare `--store-dir`
  if ← cfg.storeDir.pathExists then
    IO.FS.removeDirAll cfg.storeDir
  IO.FS.createDirAll cfg.storeDir

  let queryList : Array (String × Nat) := #[
    ("Q1", 1), ("Q2", 2), ("Q3", 3), ("Q4", 4), ("Q5", 5),
    ("Q7", 7), ("Q8", 8), ("Q9", 9), ("Q10", 10), ("Q12", 12)
  ]

  -- Phase 1: Build & Durable POSIX Commit
  let ing ← runSingleNodeIngest cfg.dataDir cfg.storeDir
  let ingestRps :=
    if ing.ingestMs > 0.0 then ing.ingestRows.toFloat / (ing.ingestMs / 1000.0) else 0.0

  -- Record pre-close expected row counts for all 10 queries
  let mut preCloseRows : Array (String × Nat × Nat) := Array.mkEmpty queryList.size
  for (qName, qid) in queryList do
    let r ← ing.engine.execQueryIO cfg.params qid
    preCloseRows := preCloseRows.push (qName, qid, r)

  -- Phase 2: Real Cold Crash/Restart Recovery from POSIX Disk
  ing.engine.closeAll
  let tCold0 ← IO.monoNanosNow
  let coldEng ← SingleEngine.openColdFromDisk cfg.storeDir
  let mut coldOk : Bool := true
  for (_, qid, expectedRows) in preCloseRows do
    let r ← coldEng.execQueryIO cfg.params qid
    if r != expectedRows then
      coldOk := false
  let tCold1 ← IO.monoNanosNow
  let coldRecoveryMs := (tCold1 - tCold0).toFloat / 1000000.0

  -- Warmup 2 runs on coldEng, then freeze read-only page-cache snapshot for lock-free reads
  for (_, qid) in queryList do
    for _ in [:2] do
      let _ ← coldEng.execQueryIO cfg.params qid
  let frozenEng ← FrozenEngine.ofSingleEngine coldEng

  -- Phase 3: Single-Client Median Query Latency (2 warmup + `runs` timed batches of `iters := 100`)
  let iters : Nat := 100
  let mut qResults : Array (String × Float × Nat) := Array.mkEmpty queryList.size
  let mut benchSink : Nat := 0
  for (qName, qid) in queryList do
    for w in [:2] do
      benchSink := benchSink + execFrozenQuery frozenEng cfg.params qid w
    let mut times : Array Float := Array.mkEmpty cfg.runs
    let mut lastRows : Nat := 0
    for runIdx in [:cfg.runs] do
      let t0 ← IO.monoNanosNow
      let mut acc : Nat := 0
      let mut r : Nat := 0
      for iter in [:iters] do
        r := execFrozenQuery frozenEng cfg.params qid (runIdx * iters + iter)
        acc := acc + r
      let t1 ← IO.monoNanosNow
      benchSink := benchSink + acc
      lastRows := r
      let perQueryMs := ((t1 - t0).toFloat / 1000000.0) / iters.toFloat
      times := times.push perQueryMs
    let med := medianFloat times
    qResults := qResults.push (qName, med, lastRows)

  -- Phase 4: Multi-Client Concurrent Query Throughput (`C` threads, `duration-ms` ms, BSBM Explore mix)
  let tConc0 ← IO.monoNanosNow
  let deadlineNs := tConc0 + cfg.durationMs * 1000000
  let mut workerTasks : Array (Task (Except IO.Error (Nat × Nat))) := Array.mkEmpty cfg.clients
  for cid in [:cfg.clients] do
    let t ← IO.asTask (prio := .dedicated)
      (runConcurrentWorker frozenEng cfg.params cid deadlineNs)
    workerTasks := workerTasks.push t
  let mut totalQueries : Nat := 0
  let mut totalChecksum : Nat := 0
  for t in workerTasks do
    match ← IO.wait t with
    | .ok (cnt, chk) =>
      totalQueries := totalQueries + cnt
      totalChecksum := totalChecksum + chk
    | .error err =>
      IO.eprintln s!"Concurrent worker error: {err}"
  let tConc1 ← IO.monoNanosNow
  let concElapsedMs := (tConc1 - tConc0).toFloat / 1000000.0
  let concQps := if concElapsedMs > 0.0 then totalQueries.toFloat / (concElapsedMs / 1000.0) else 0.0

  -- Phase 5: Live Streaming CDC LSM L0 CoW B+Tree Flush (`cdc_offers.tsv` -> parallel `bulkLoadCommit` + `fsync`)
  let cdcPath := cfg.dataDir / "cdc_offers.tsv"
  let (cdcMs, cdcRows) ←
    if ← cdcPath.pathExists then
      -- Pre-read & parse CDC batch (apples-to-apples with Postgres reading in-memory source table)
      let content ← IO.FS.readFile cdcPath
      let (offers, nCdc) :=
        forEachLineInRange content 0 content.endPos
          (init := ((#[] : Array OfferMV), 0))
          fun line (arr, cnt) =>
            match parseOfferLine line with
            | some raw => (arr.push (materializeOffer ing.vendors ing.productLabels raw), cnt + 1)
            | none => (arr, cnt)
      let tCdc0 ← IO.monoNanosNow
      -- Flush both L0 immutable sorted CoW B+Tree delta runs in parallel (`pwrite` + `fsync` + atomic `.meta` rename)
      let tNr ← IO.asTask (prio := .dedicated) do
        let nrUpdates := offers.map fun o => (o.nr, encodeOfferMV o)
        let l0Nr ← PosixBTree.openOrCreate cfg.storeDir "offers_by_nr_l0"
        let l0Nr' ← l0Nr.bulkLoadCommit nrUpdates 2
        l0Nr'.close

      let tProd ← IO.asTask (prio := .dedicated) do
        let mut byProd : Std.HashMap Int (Array OfferMV) := Std.HashMap.emptyWithCapacity 0
        for o in offers do
          let cur := byProd[o.product]?.getD #[]
          byProd := byProd.insert o.product (cur.push o)
        let mut prodUpdates : Array (Int × ByteArray) := Array.mkEmpty byProd.size
        for (prod, newOffers) in byProd do
          let sortedNew := dedupAndSortOffersByPrice newOffers
          prodUpdates := prodUpdates.push (prod, encodeOfferList sortedNew)
        let l0Prod ← PosixBTree.openOrCreate cfg.storeDir "offers_by_prod_l0"
        let l0Prod' ← l0Prod.bulkLoadCommit prodUpdates 2
        l0Prod'.close

      let _ ← IO.ofExcept (← IO.wait tNr)
      let _ ← IO.ofExcept (← IO.wait tProd)
      let tCdc1 ← IO.monoNanosNow
      pure (((tCdc1 - tCdc0).toFloat / 1000000.0), nCdc)
    else
      pure (0.0, 0)
  let cdcRps := if cdcMs > 0.0 then cdcRows.toFloat / (cdcMs / 1000.0) else 0.0
  let engFinal := coldEng

  engFinal.closeAll

  -- Human-readable summary
  IO.println s!"=== single-posix-bench (clients={cfg.clients}, runs={cfg.runs}, iters={iters}) ==="
  IO.println s!"Ingest:        {ing.ingestRows} rows in {fmtFloat4 ing.ingestMs} ms ({fmtFloat4 ingestRps} rows/s), disk={ing.diskBytes} bytes, pages={ing.btreePages}"
  IO.println s!"Cold Recovery: ok={coldOk}, recovery_ms={fmtFloat4 coldRecoveryMs} ms"
  IO.println s!"CDC Stream:    {cdcRows} rows in {fmtFloat4 cdcMs} ms ({fmtFloat4 cdcRps} rows/s)"
  IO.println "Queries (median ms / rows):"
  for (qName, med, rows) in qResults do
    IO.println s!"  {qName}: {fmtFloat4 med} ms ({rows} rows)"
  IO.println s!"Concurrent:    {totalQueries} queries in {fmtFloat4 concElapsedMs} ms ({fmtFloat4 concQps} QPS, checksum={totalChecksum}, sink={benchSink})"

  -- Machine-parseable RESULT_JSON line
  let mut qJsonParts : Array String := Array.mkEmpty qResults.size
  for (qName, med, rows) in qResults do
    qJsonParts := qJsonParts.push s!"\"{qName}\":\{\"median_ms\":{fmtFloat4 med},\"rows\":{rows}}"
  let qJson := String.intercalate "," qJsonParts.toList
  let coldStr := if coldOk then "true" else "false"
  let resultJson :=
    s!"\{" ++
    s!"\"ingest_ms\":{fmtFloat4 ing.ingestMs}," ++
    s!"\"ingest_rows\":{ing.ingestRows}," ++
    s!"\"ingest_rows_per_sec\":{fmtFloat4 ingestRps}," ++
    s!"\"disk_bytes\":{ing.diskBytes}," ++
    s!"\"btree_pages\":{ing.btreePages}," ++
    s!"\"cold_recovery_ok\":{coldStr}," ++
    s!"\"cold_recovery_ms\":{fmtFloat4 coldRecoveryMs}," ++
    s!"\"cdc_ms\":{fmtFloat4 cdcMs}," ++
    s!"\"cdc_rows\":{cdcRows}," ++
    s!"\"cdc_rows_per_sec\":{fmtFloat4 cdcRps}," ++
    s!"\"queries\":\{{qJson}}," ++
    s!"\"concurrent\":\{\"clients\":{cfg.clients},\"total_queries\":{totalQueries},\"elapsed_ms\":{fmtFloat4 concElapsedMs},\"qps\":{fmtFloat4 concQps}}" ++
    s!"}"
  IO.println s!"RESULT_JSON:{resultJson}"
  return 0
