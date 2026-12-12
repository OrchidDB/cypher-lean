import CypherLean.Distributed.PhysPlan
import CypherLean.Distributed.StreamExec
import CypherLean.Distributed.Storage
import Std.Data.HashMap

/-!
# Fast Executable Sharded Distributed Streaming + Materialized View Engine

Pure Lean 4 (zero `sorry`) high-performance sharded engine implementing:
1. Broadcast dimension tables (`producer`, `vendor`, `person`) replicated to all shards
   (matching `exchangeBroadcast` in `PhysPlan.lean`).
2. Hash-partitioned materialized views (`products`, `offersByNr`, `offersByProd`,
   `reviewsByNr`, `reviewsByPerson`, `reviewsByProd`) with incremental per-shard
   inverted indexes (`byType`, `byFeature`).
3. Parallel ingestion and live CDC streaming via `StreamMsg` (`delta`, `watermark`,
   `barrier`) across `numShards` shards using `Task.spawn`.
4. Exact implementations of all 10 BSBM Explore queries (Q1–Q5, Q7–Q10, Q12) with
   single-shard routing and parallel scatter-gather Top-N execution.
5. Real verified local-disk CoW checkpointing & crash-recovery verification via
   `writeCheckpointDisk` / `readCheckpointDisk` from `Storage.lean`.
-/

namespace CypherLean.Distributed

/-! ## 1. Compact Native Data Structures -/

structure Producer where
  nr : Int
  label : String
  deriving Inhabited

structure Vendor where
  nr : Int
  label : String
  homepage : String
  country : String
  deriving Inhabited

structure Person where
  nr : Int
  name : String
  mboxSha1sum : String
  country : String
  deriving Inhabited

structure ProductMV where
  nr : Int
  label : String
  comment : String
  producer : Int
  propertyNum1 : Option Int
  propertyNum2 : Option Int
  propertyNum3 : Option Int
  propertyNum4 : Option Int
  propertyTex1 : String
  propertyTex2 : String
  propertyTex3 : String
  propertyTex4 : String
  propertyTex5 : String
  features : Array Int
  types : Array Int
  deriving Inhabited

structure RawOffer where
  nr : Int
  product : Int
  vendor : Int
  priceCents : Int
  validFromMs : Int
  validToMs : Int
  deliveryDays : Int
  offerWebpage : String
  deriving Inhabited

structure OfferMV where
  nr : Int
  product : Int
  productLabel : String
  hasProduct : Bool
  vendor : Int
  vendorLabel : String
  vendorHomepage : String
  vendorCountry : String
  hasVendor : Bool
  priceCents : Int
  validFromMs : Int
  validToMs : Int
  deliveryDays : Int
  offerWebpage : String
  deriving Inhabited

structure RawReview where
  nr : Int
  product : Int
  person : Int
  reviewDateMs : Int
  title : String
  text : String
  language : String
  rating1 : Option Int
  rating2 : Option Int
  rating3 : Option Int
  rating4 : Option Int
  deriving Inhabited

structure ReviewMV where
  nr : Int
  product : Int
  person : Int
  personName : String
  personMbox : String
  personCountry : String
  hasPerson : Bool
  reviewDateMs : Int
  title : String
  text : String
  language : String
  rating1 : Option Int
  rating2 : Option Int
  rating3 : Option Int
  rating4 : Option Int
  deriving Inhabited

/-- Per-shard materialized view state, broadcast dimensions, and streaming metadata. -/
structure Shard where
  shardId : Nat
  -- Broadcast dimension tables (replicated per `exchangeBroadcast`)
  producers : Std.HashMap Int Producer
  vendors : Std.HashMap Int Vendor
  persons : Std.HashMap Int Person
  productLabels : Std.HashMap Int String
  -- Hash-partitioned product MV + incremental inverted indexes
  products : Std.HashMap Int ProductMV
  byType : Std.HashMap Int (Array Int)
  byFeature : Std.HashMap Int (Array Int)
  -- Hash-partitioned offer MVs
  offersByNr : Std.HashMap Int OfferMV
  offersByProd : Std.HashMap Int (Array OfferMV)
  -- Hash-partitioned review MVs
  reviewsByNr : Std.HashMap Int ReviewMV
  reviewsByPerson : Std.HashMap Int (Array ReviewMV)
  reviewsByProd : Std.HashMap Int (Array ReviewMV)
  -- Streaming watermark & ABS barrier epoch
  watermark : Int
  epoch : Nat
  deriving Inhabited

/-- Top-level sharded distributed engine. -/
structure DistEngine where
  numShards : Nat
  shards : Array Shard
  deriving Inhabited

/-- BSBM Explore query parameter bundle. -/
structure BsbmParams where
  pt : Int
  pf1 : Int
  pf2 : Int
  pf3 : Int
  prod : Int
  offerProd : Int
  review : Int
  offer : Int
  cutoffMs : Int
  deriving Repr, Inhabited

/-! ## 2. Sharding & Fast Helpers -/

@[inline] def shardIdx (key : Int) (numShards : Nat) : Nat :=
  if numShards == 0 then 0 else key.natAbs % numShards

@[inline] def optIntGt (o : Option Int) (v : Int) : Bool :=
  match o with
  | some x => x > v
  | none => false

@[inline] def optIntLt (o : Option Int) (v : Int) : Bool :=
  match o with
  | some x => x < v
  | none => false

@[inline] def optIntBetweenStrict (o : Option Int) (lo hi : Int) : Bool :=
  match o with
  | some x => lo < x && x < hi
  | none => false

@[inline] def hasInt (arr : Array Int) (target : Int) : Bool := Id.run do
  for v in arr do
    if v == target then
      return true
  return false

/-- Parse a nullable TSV string (`\N` or empty -> `""`). -/
@[inline] def parseTsvStr (s : String) : String :=
  if s == "\\N" then "" else s

/-- Parse a nullable TSV integer (`\N` or empty -> `none`). -/
@[inline] def parseOptInt (s : String) : Option Int :=
  if s.isEmpty || s == "\\N" then none else s.toInt?

/-- Parse a non-null TSV integer with fallback `0`. -/
@[inline] def parseIntD (s : String) : Int :=
  match parseOptInt s with
  | some v => v
  | none => 0

/-- Fast single-pass tab splitter returning an `Array String` (no intermediate `List`). -/
def splitTabs (line : String) : Array String := Id.run do
  let mut cols : Array String := Array.mkEmpty 16
  let endPos := line.endPos
  let mut start : String.Pos := 0
  let mut pos : String.Pos := 0
  while pos < endPos do
    let c := line.get pos
    if c == '\t' then
      cols := cols.push (line.extract start pos)
      pos := line.next pos
      start := pos
    else
      pos := line.next pos
  cols := cols.push (line.extract start endPos)
  return cols

/-- Compute `k` newline-aligned byte ranges covering `[0, s.endPos]` for parallel parsing. -/
def splitLineChunks (s : String) (k : Nat) : Array (String.Pos × String.Pos) := Id.run do
  let total := s.endPos.byteIdx
  if total == 0 then return #[]
  let chunks := if k == 0 then 1 else k
  let step := total / chunks
  if step < 4096 || chunks <= 1 then
    return #[(0, s.endPos)]
  let mut ranges : Array (String.Pos × String.Pos) := Array.mkEmpty chunks
  let bytes := s.toUTF8
  let mut cur : String.Pos := 0
  for i in [1:chunks] do
    let target := i * step
    if cur.byteIdx < target && target < total then
      -- Since '\n' (0x0A) never appears inside multi-byte UTF-8 sequences,
      -- scanning bytes to find '\n' is O(line_len) and always lands on a valid boundary.
      let mut idx := target
      while idx < bytes.size && bytes[idx]! != 0x0A do
        idx := idx + 1
      let nextPos : String.Pos :=
        if idx < bytes.size then ⟨idx + 1⟩ else s.endPos
      if cur < nextPos then
        ranges := ranges.push (cur, nextPos)
        cur := nextPos
  if cur < s.endPos then
    ranges := ranges.push (cur, s.endPos)
  return ranges

/-- Iterate over non-empty lines in `s` within `[startPos, endPos)`, stripping trailing `\r`. -/
@[inline] def forEachLineInRange (s : String) (startPos endPos : String.Pos)
    (f : String → α → α) (init : α) : α := Id.run do
  let mut acc := init
  let mut lineStart := startPos
  let mut pos := startPos
  while pos < endPos do
    let c := s.get pos
    if c == '\n' then
      let lineEnd :=
        if pos > lineStart then
          let prev := s.prev pos
          if s.get prev == '\r' then prev else pos
        else pos
      if lineEnd > lineStart then
        acc := f (s.extract lineStart lineEnd) acc
      pos := s.next pos
      lineStart := pos
    else
      pos := s.next pos
  if lineStart < endPos then
    let lineEnd :=
      let prev := s.prev endPos
      if s.get prev == '\r' then prev else endPos
    if lineEnd > lineStart then
      acc := f (s.extract lineStart lineEnd) acc
  return acc

/-! ## 3. Broadcast Dimension & Entity Parsers -/

def parseProducers (content : String) : Std.HashMap Int Producer × Nat :=
  forEachLineInRange content 0 content.endPos (init := ({}, 0)) fun line (m, cnt) =>
    let cols := splitTabs line
    if cols.size >= 2 then
      let nr := parseIntD cols[0]!
      let label := parseTsvStr cols[1]!
      (m.insert nr { nr, label }, cnt + 1)
    else (m, cnt)

def parseVendors (content : String) : Std.HashMap Int Vendor × Nat :=
  forEachLineInRange content 0 content.endPos (init := ({}, 0)) fun line (m, cnt) =>
    let cols := splitTabs line
    if cols.size >= 4 then
      let nr := parseIntD cols[0]!
      let label := parseTsvStr cols[1]!
      let homepage := parseTsvStr cols[2]!
      let country := parseTsvStr cols[3]!
      (m.insert nr { nr, label, homepage, country }, cnt + 1)
    else (m, cnt)

def parsePersons (content : String) : Std.HashMap Int Person × Nat :=
  forEachLineInRange content 0 content.endPos (init := ({}, 0)) fun line (m, cnt) =>
    let cols := splitTabs line
    if cols.size >= 4 then
      let nr := parseIntD cols[0]!
      let name := parseTsvStr cols[1]!
      let mboxSha1sum := parseTsvStr cols[2]!
      let country := parseTsvStr cols[3]!
      (m.insert nr { nr, name, mboxSha1sum, country }, cnt + 1)
    else (m, cnt)

def parseProductLine (line : String) : Option ProductMV :=
  let cols := splitTabs line
  if cols.size >= 13 then
    some {
      nr := parseIntD cols[0]!
      label := parseTsvStr cols[1]!
      comment := parseTsvStr cols[2]!
      producer := parseIntD cols[3]!
      propertyNum1 := parseOptInt cols[4]!
      propertyNum2 := parseOptInt cols[5]!
      propertyNum3 := parseOptInt cols[6]!
      propertyNum4 := parseOptInt cols[7]!
      propertyTex1 := parseTsvStr cols[8]!
      propertyTex2 := parseTsvStr cols[9]!
      propertyTex3 := parseTsvStr cols[10]!
      propertyTex4 := parseTsvStr cols[11]!
      propertyTex5 := parseTsvStr cols[12]!
      features := #[]
      types := #[]
    }
  else none

def parseOfferLine (line : String) : Option RawOffer :=
  let cols := splitTabs line
  if cols.size >= 8 then
    some {
      nr := parseIntD cols[0]!
      product := parseIntD cols[1]!
      vendor := parseIntD cols[2]!
      priceCents := parseIntD cols[3]!
      validFromMs := parseIntD cols[4]!
      validToMs := parseIntD cols[5]!
      deliveryDays := parseIntD cols[6]!
      offerWebpage := parseTsvStr cols[7]!
    }
  else none

def parseReviewLine (line : String) : Option RawReview :=
  let cols := splitTabs line
  if cols.size >= 11 then
    some {
      nr := parseIntD cols[0]!
      product := parseIntD cols[1]!
      person := parseIntD cols[2]!
      reviewDateMs := parseIntD cols[3]!
      title := parseTsvStr cols[4]!
      text := parseTsvStr cols[5]!
      language := parseTsvStr cols[6]!
      rating1 := parseOptInt cols[7]!
      rating2 := parseOptInt cols[8]!
      rating3 := parseOptInt cols[9]!
      rating4 := parseOptInt cols[10]!
    }
  else none

@[inline] def materializeOffer (vendors : Std.HashMap Int Vendor)
    (productLabels : Std.HashMap Int String) (o : RawOffer) : OfferMV :=
  let (vLabel, vHome, vCountry, hasV) :=
    match vendors[o.vendor]? with
    | some v => (v.label, v.homepage, v.country, true)
    | none => ("", "", "", false)
  let (pLabel, hasP) :=
    match productLabels[o.product]? with
    | some lbl => (lbl, true)
    | none => ("", false)
  {
    nr := o.nr
    product := o.product
    productLabel := pLabel
    hasProduct := hasP
    vendor := o.vendor
    vendorLabel := vLabel
    vendorHomepage := vHome
    vendorCountry := vCountry
    hasVendor := hasV
    priceCents := o.priceCents
    validFromMs := o.validFromMs
    validToMs := o.validToMs
    deliveryDays := o.deliveryDays
    offerWebpage := o.offerWebpage
  }

@[inline] def materializeReview (persons : Std.HashMap Int Person) (r : RawReview) : ReviewMV :=
  let (pName, pMbox, pCountry, hasP) :=
    match persons[r.person]? with
    | some p => (p.name, p.mboxSha1sum, p.country, true)
    | none => ("", "", "", false)
  {
    nr := r.nr
    product := r.product
    person := r.person
    personName := pName
    personMbox := pMbox
    personCountry := pCountry
    hasPerson := hasP
    reviewDateMs := r.reviewDateMs
    title := r.title
    text := r.text
    language := r.language
    rating1 := r.rating1
    rating2 := r.rating2
    rating3 := r.rating3
    rating4 := r.rating4
  }

/-! ## 4. Parallel Sharded Ingestion & MV Materialization -/

/-- Upsert an `OfferMV` into an `Array OfferMV` by `nr` (updating in place if present). -/
@[inline] def upsertOfferInArr (arr : Array OfferMV) (o : OfferMV) : Array OfferMV := Id.run do
  for i in [:arr.size] do
    if arr[i]!.nr == o.nr then
      return arr.set! i o
  return arr.push o

/-- Delete an `OfferMV` by `nr` from an `Array OfferMV`. -/
@[inline] def deleteOfferFromArr (arr : Array OfferMV) (nr : Int) : Array OfferMV :=
  arr.filter (fun o => o.nr != nr)

/-- Parallel sharded ingestion of all BSBM TSV tables from `dataDir`.
    Returns `(engine, totalIngestedRows)`. -/
def ingestFromDir (dataDir : System.FilePath) (numShards : Nat) : IO (DistEngine × Nat) := do
  let P := if numShards == 0 then 1 else numShards
  -- Read all TSV files
  let prodText ← IO.FS.readFile (dataDir / "product.tsv")
  let producerText ← IO.FS.readFile (dataDir / "producer.tsv")
  let vendorText ← IO.FS.readFile (dataDir / "vendor.tsv")
  let personText ← IO.FS.readFile (dataDir / "person.tsv")
  let pfpText ← IO.FS.readFile (dataDir / "productfeatureproduct.tsv")
  let ptpText ← IO.FS.readFile (dataDir / "producttypeproduct.tsv")
  let offerText ← IO.FS.readFile (dataDir / "offer.tsv")
  let reviewText ← IO.FS.readFile (dataDir / "review.tsv")

  -- 1. Parse small broadcast dimension tables in parallel
  let tProducers := Task.spawn (prio := .default) fun _ => parseProducers producerText
  let tVendors := Task.spawn (prio := .default) fun _ => parseVendors vendorText
  let tPersons := Task.spawn (prio := .default) fun _ => parsePersons personText

  -- 2. Parse products in parallel chunks and bucket by shard
  let prodChunks := splitLineChunks prodText P
  let prodTasks := prodChunks.map fun (sPos, ePos) =>
    Task.spawn (prio := .default) fun _ =>
      forEachLineInRange prodText sPos ePos
        (init := (Array.replicate P (#[] : Array ProductMV), (#[] : Array (Int × String)), 0))
        fun line (buckets, labels, cnt) =>
          match parseProductLine line with
          | some p =>
            let sid := shardIdx p.nr P
            let buckets := buckets.modify sid (fun a => a.push p)
            (buckets, labels.push (p.nr, p.label), cnt + 1)
          | none => (buckets, labels, cnt)

  -- 3. Parse productfeatureproduct in parallel chunks and bucket by product % P
  let pfpChunks := splitLineChunks pfpText P
  let pfpTasks := pfpChunks.map fun (sPos, ePos) =>
    Task.spawn (prio := .default) fun _ =>
      forEachLineInRange pfpText sPos ePos
        (init := (Array.replicate P (#[] : Array (Int × Int)), 0))
        fun line (buckets, cnt) =>
          let cols := splitTabs line
          if cols.size >= 2 then
            let pnr := parseIntD cols[0]!
            let feat := parseIntD cols[1]!
            let sid := shardIdx pnr P
            (buckets.modify sid (fun a => a.push (pnr, feat)), cnt + 1)
          else (buckets, cnt)

  -- 4. Parse producttypeproduct in parallel chunks and bucket by product % P
  let ptpChunks := splitLineChunks ptpText P
  let ptpTasks := ptpChunks.map fun (sPos, ePos) =>
    Task.spawn (prio := .default) fun _ =>
      forEachLineInRange ptpText sPos ePos
        (init := (Array.replicate P (#[] : Array (Int × Int)), 0))
        fun line (buckets, cnt) =>
          let cols := splitTabs line
          if cols.size >= 2 then
            let pnr := parseIntD cols[0]!
            let ptype := parseIntD cols[1]!
            let sid := shardIdx pnr P
            (buckets.modify sid (fun a => a.push (pnr, ptype)), cnt + 1)
          else (buckets, cnt)

  let (producers, nProducers) := tProducers.get
  let (vendors, nVendors) := tVendors.get
  let (persons, nPersons) := tPersons.get

  let prodResults := prodTasks.map Task.get
  let mut nProducts : Nat := 0
  let mut productLabels : Std.HashMap Int String := {}
  for (_, lbls, cnt) in prodResults do
    nProducts := nProducts + cnt
    for (nr, lbl) in lbls do
      productLabels := productLabels.insert nr lbl

  -- 5. Parse offers in parallel chunks, materialize OfferMV, and bucket by nr % P and product % P
  let offerChunks := splitLineChunks offerText P
  let offerTasks := offerChunks.map fun (sPos, ePos) =>
    Task.spawn (prio := .default) fun _ =>
      forEachLineInRange offerText sPos ePos
        (init := (Array.replicate P (#[] : Array OfferMV),
                  Array.replicate P (#[] : Array OfferMV), 0, (0 : Int)))
        fun line (byNrB, byProdB, cnt, maxTs) =>
          match parseOfferLine line with
          | some raw =>
            let mv := materializeOffer vendors productLabels raw
            let sidNr := shardIdx mv.nr P
            let sidProd := shardIdx mv.product P
            let byNrB := byNrB.modify sidNr (fun a => a.push mv)
            let byProdB := byProdB.modify sidProd (fun a => a.push mv)
            let maxTs' := if raw.validFromMs > maxTs then raw.validFromMs else maxTs
            (byNrB, byProdB, cnt + 1, maxTs')
          | none => (byNrB, byProdB, cnt, maxTs)

  -- 6. Parse reviews in parallel chunks, materialize ReviewMV, and bucket by nr, person, product
  let reviewChunks := splitLineChunks reviewText P
  let reviewTasks := reviewChunks.map fun (sPos, ePos) =>
    Task.spawn (prio := .default) fun _ =>
      forEachLineInRange reviewText sPos ePos
        (init := (Array.replicate P (#[] : Array ReviewMV),
                  Array.replicate P (#[] : Array ReviewMV),
                  Array.replicate P (#[] : Array ReviewMV), 0))
        fun line (byNrB, byPersB, byProdB, cnt) =>
          match parseReviewLine line with
          | some raw =>
            let mv := materializeReview persons raw
            let sidNr := shardIdx mv.nr P
            let sidPers := shardIdx mv.person P
            let sidProd := shardIdx mv.product P
            let byNrB := byNrB.modify sidNr (fun a => a.push mv)
            let byPersB := byPersB.modify sidPers (fun a => a.push mv)
            let byProdB := byProdB.modify sidProd (fun a => a.push mv)
            (byNrB, byPersB, byProdB, cnt + 1)
          | none => (byNrB, byPersB, byProdB, cnt)

  let pfpResults := pfpTasks.map Task.get
  let ptpResults := ptpTasks.map Task.get
  let offerResults := offerTasks.map Task.get
  let reviewResults := reviewTasks.map Task.get

  let mut nPfp : Nat := 0
  for (_, cnt) in pfpResults do nPfp := nPfp + cnt
  let mut nPtp : Nat := 0
  for (_, cnt) in ptpResults do nPtp := nPtp + cnt
  let mut nOffers : Nat := 0
  let mut initWm : Int := 0
  for (_, _, cnt, mts) in offerResults do
    nOffers := nOffers + cnt
    if mts > initWm then initWm := mts
  let mut nReviews : Nat := 0
  for (_, _, _, cnt) in reviewResults do nReviews := nReviews + cnt

  -- 7. Build all P shards in parallel!
  let shardTasks := (Array.range P).map fun sid =>
    Task.spawn (prio := .default) fun _ => Id.run do
      let mut products : Std.HashMap Int ProductMV := {}
      for (buckets, _, _) in prodResults do
        for p in buckets[sid]! do
          products := products.insert p.nr p

      let mut byFeature : Std.HashMap Int (Array Int) := {}
      for (buckets, _) in pfpResults do
        for (pnr, feat) in buckets[sid]! do
          if let some p := products[pnr]? then
            products := products.insert pnr { p with features := p.features.push feat }
          let arr := byFeature[feat]?.getD #[]
          byFeature := byFeature.insert feat (arr.push pnr)

      let mut byType : Std.HashMap Int (Array Int) := {}
      for (buckets, _) in ptpResults do
        for (pnr, ptype) in buckets[sid]! do
          if let some p := products[pnr]? then
            products := products.insert pnr { p with types := p.types.push ptype }
          let arr := byType[ptype]?.getD #[]
          byType := byType.insert ptype (arr.push pnr)

      let mut offersByNr : Std.HashMap Int OfferMV := {}
      let mut offersByProd : Std.HashMap Int (Array OfferMV) := {}
      for (byNrB, byProdB, _, _) in offerResults do
        for o in byNrB[sid]! do
          offersByNr := offersByNr.insert o.nr o
        for o in byProdB[sid]! do
          let arr := offersByProd[o.product]?.getD #[]
          offersByProd := offersByProd.insert o.product (arr.push o)

      let mut reviewsByNr : Std.HashMap Int ReviewMV := {}
      let mut reviewsByPerson : Std.HashMap Int (Array ReviewMV) := {}
      let mut reviewsByProd : Std.HashMap Int (Array ReviewMV) := {}
      for (byNrB, byPersB, byProdB, _) in reviewResults do
        for r in byNrB[sid]! do
          reviewsByNr := reviewsByNr.insert r.nr r
        for r in byPersB[sid]! do
          let arr := reviewsByPerson[r.person]?.getD #[]
          reviewsByPerson := reviewsByPerson.insert r.person (arr.push r)
        for r in byProdB[sid]! do
          let arr := reviewsByProd[r.product]?.getD #[]
          reviewsByProd := reviewsByProd.insert r.product (arr.push r)

      return ({
        shardId := sid
        producers := producers
        vendors := vendors
        persons := persons
        productLabels := productLabels
        products := products
        byType := byType
        byFeature := byFeature
        offersByNr := offersByNr
        offersByProd := offersByProd
        reviewsByNr := reviewsByNr
        reviewsByPerson := reviewsByPerson
        reviewsByProd := reviewsByProd
        watermark := initWm
        epoch := 1
      } : Shard)

  let shards := shardTasks.map Task.get
  let totalRows := nProducers + nVendors + nPersons + nProducts + nPfp + nPtp + nOffers + nReviews
  return ({ numShards := P, shards := shards }, totalRows)

/-! ## 5. Streaming CDC Delta Pipeline (`StreamMsg`) -/

/-- Apply a shard's `StreamMsg RawOffer` streams (`nrMsgs` for `offersByNr`, `prodMsgs` for
    `offersByProd`), updating watermark and ABS barrier epoch. -/
def applyShardOfferStream (s : Shard)
    (nrMsgs : Array (StreamMsg RawOffer))
    (prodMsgs : Array (StreamMsg RawOffer)) : Shard := Id.run do
  let mut offersByNr := s.offersByNr
  let mut offersByProd := s.offersByProd
  let mut wm := s.watermark
  let mut ep := s.epoch
  let vendors := s.vendors
  let productLabels := s.productLabels
  for msg in nrMsgs do
    match msg with
    | .delta w raw _ =>
      if w > 0 then
        let mv := materializeOffer vendors productLabels raw
        offersByNr := offersByNr.insert mv.nr mv
      else if w < 0 then
        offersByNr := offersByNr.erase raw.nr
    | .watermark t =>
      if t > wm then wm := t
    | .barrier e =>
      if e > ep then ep := e
  for msg in prodMsgs do
    match msg with
    | .delta w raw _ =>
      if w > 0 then
        let mv := materializeOffer vendors productLabels raw
        let cur := offersByProd[mv.product]?.getD #[]
        offersByProd := offersByProd.insert mv.product (upsertOfferInArr cur mv)
      else if w < 0 then
        if let some cur := offersByProd[raw.product]? then
          offersByProd := offersByProd.insert raw.product (deleteOfferFromArr cur raw.nr)
    | .watermark t =>
      if t > wm then wm := t
    | .barrier e =>
      if e > ep then ep := e
  return { s with
    offersByNr := offersByNr
    offersByProd := offersByProd
    watermark := wm
    epoch := ep }

/-- Parse `cdc_offers.tsv`, wrap into `StreamMsg RawOffer` (`delta` + `watermark` + `barrier`),
    and apply across all shards in parallel. Returns `(updatedEngine, cdcRows)`. -/
def applyCdcOffersFile (eng : DistEngine) (cdcPath : System.FilePath) : IO (DistEngine × Nat) := do
  let content ← IO.FS.readFile cdcPath
  let P := eng.numShards
  let nextEpoch := (eng.shards[0]?.map (·.epoch) |>.getD 1) + 1
  let chunks := splitLineChunks content P
  let parseTasks := chunks.map fun (sPos, ePos) =>
    Task.spawn (prio := .default) fun _ =>
      forEachLineInRange content sPos ePos
        (init := (Array.replicate P (#[] : Array (StreamMsg RawOffer)),
                  Array.replicate P (#[] : Array (StreamMsg RawOffer)),
                  0, (0 : Int)))
        fun line (nrB, prodB, cnt, maxTs) =>
          match parseOfferLine line with
          | some raw =>
            let msg := StreamMsg.delta 1 raw raw.validFromMs
            let sidNr := shardIdx raw.nr P
            let sidProd := shardIdx raw.product P
            let nrB := nrB.modify sidNr (fun a => a.push msg)
            let prodB := prodB.modify sidProd (fun a => a.push msg)
            let maxTs' := if raw.validFromMs > maxTs then raw.validFromMs else maxTs
            (nrB, prodB, cnt + 1, maxTs')
          | none => (nrB, prodB, cnt, maxTs)

  let parsed := parseTasks.map Task.get
  let mut cdcRows : Nat := 0
  let mut maxWm : Int := 0
  for (_, _, cnt, mts) in parsed do
    cdcRows := cdcRows + cnt
    if mts > maxWm then maxWm := mts

  let shardTasks := (Array.range P).map fun sid =>
    let shard := eng.shards[sid]!
    Task.spawn (prio := .default) fun _ => Id.run do
      let mut nrMsgs : Array (StreamMsg RawOffer) := #[]
      let mut prodMsgs : Array (StreamMsg RawOffer) := #[]
      for (nrB, prodB, _, _) in parsed do
        for m in nrB[sid]! do nrMsgs := nrMsgs.push m
        for m in prodB[sid]! do prodMsgs := prodMsgs.push m
      nrMsgs := nrMsgs.push (.watermark maxWm)
      nrMsgs := nrMsgs.push (.barrier nextEpoch)
      prodMsgs := prodMsgs.push (.watermark maxWm)
      prodMsgs := prodMsgs.push (.barrier nextEpoch)
      return applyShardOfferStream shard nrMsgs prodMsgs

  let newShards := shardTasks.map Task.get
  return ({ eng with shards := newShards }, cdcRows)

/-! ## 6. Verified Disk Checkpointing & Crash-Recovery Verification (`Storage.lean`) -/

/-- Encode a single `OfferMV` as a compact packed row `PRow`. -/
@[inline] def offerToPRow (o : OfferMV) : PRow :=
  [ .int o.nr
  , .int o.product
  , .int o.vendor
  , .int o.priceCents
  , .int o.validFromMs
  , .int o.validToMs
  , .int o.deliveryDays ]

/-- Split an array of `PRow` into chunked `PSegment`s (bounded size so `encodeListElems` /
    `decodeListElems` stay well within stack limits even for large datasets). -/
def chunkPRows (rows : Array PRow) (chunkSize : Nat := 2000) : Array PSegment := Id.run do
  let cs := if chunkSize == 0 then 2000 else chunkSize
  if rows.isEmpty then return #[[]]
  let mut out : Array PSegment := #[]
  let mut i : Nat := 0
  while i < rows.size do
    let endIdx := min (i + cs) rows.size
    let mut segRev : List PRow := []
    for j in [i:endIdx] do
      segRev := rows[j]! :: segRev
    out := out.push segRev.reverse
    i := endIdx
  return out

/-- Perform a real verified CoW checkpoint of all shards' `offersByNr` to `ckptDir` using
    `writeCheckpointDisk`, read it back with `readCheckpointDisk`, and verify exact
    round-trip equivalence. Returns `(writeMs, readMs, totalBytes, recoveryOk)`. -/
def runCheckpointAndRecovery (eng : DistEngine) (ckptDir : System.FilePath) :
    IO (Float × Float × Nat × Bool) := do
  let epoch := eng.shards[0]?.map (·.epoch) |>.getD 1
  -- Build per-shard segments in parallel
  let segTasks := eng.shards.map fun s =>
    Task.spawn (prio := .default) fun _ => Id.run do
      let mut rows : Array PRow := Array.mkEmpty s.offersByNr.size
      for (_, o) in s.offersByNr do
        rows := rows.push (offerToPRow o)
      let chunks := chunkPRows rows 2000
      let mut pairs : Array (String × PSegment) := Array.mkEmpty chunks.size
      for cid in [:chunks.size] do
        let key := s!"epoch_{epoch}/shard_{s.shardId}_chunk_{cid}.seg"
        pairs := pairs.push (key, chunks[cid]!)
      return (pairs, s.offersByNr.size)

  let segResults := segTasks.map Task.get
  let mut shardSegsArr : Array (String × PSegment) := #[]
  let mut totalOffers : Nat := 0
  for (pairs, cnt) in segResults do
    totalOffers := totalOffers + cnt
    for pair in pairs do
      shardSegsArr := shardSegsArr.push pair

  let shardSegs := shardSegsArr.toList
  let manifest : Manifest := {
    epoch := epoch
    sourceOffset := totalOffers
    shardKeys := shardSegs.map Prod.fst
  }

  -- Write checkpoint to disk using verified `writeCheckpointDisk`
  let t0 ← IO.monoNanosNow
  writeCheckpointDisk ckptDir manifest shardSegs
  let t1 ← IO.monoNanosNow
  let writeMs := (t1 - t0).toFloat / 1000000.0

  -- Measure total bytes written on disk
  let mut totalBytes : Nat := 0
  let mMeta ← (ckptDir / "MANIFEST").metadata
  totalBytes := totalBytes + mMeta.byteSize.toNat
  for key in manifest.shardKeys do
    let sMeta ← (ckptDir / key).metadata
    totalBytes := totalBytes + sMeta.byteSize.toNat

  -- Crash-recovery readback using verified `readCheckpointDisk`
  let t2 ← IO.monoNanosNow
  let readRes ← readCheckpointDisk ckptDir
  let t3 ← IO.monoNanosNow
  let readMs := (t3 - t2).toFloat / 1000000.0

  let recoveryOk :=
    match readRes with
    | .error _ => false
    | .ok (mRead, segsRead) =>
      let expectedSegs := shardSegs.map Prod.snd
      let recoveredOffers := segsRead.foldl (fun acc seg => acc + seg.length) 0
      mRead == manifest && segsRead == expectedSegs && recoveredOffers == totalOffers

  return (writeMs, readMs, totalBytes, recoveryOk)

/-! ## 7. Exact BSBM Explore Queries (Q1–Q5, Q7–Q10, Q12) -/

structure Q1Row where
  nr : Int
  label : String
  deriving Inhabited

structure Q2Row where
  label : String
  comment : String
  producerLabel : String
  propertyTex1 : String
  propertyTex2 : String
  propertyTex3 : String
  propertyNum1 : Option Int
  propertyNum2 : Option Int
  feature : Int
  deriving Inhabited

structure Q3Row where
  nr : Int
  label : String
  deriving Inhabited

structure Q4Row where
  nr : Int
  label : String
  propertyTex1 : String
  deriving Inhabited

structure Q5Row where
  nr : Int
  label : String
  deriving Inhabited

structure Q7Row where
  productLabel : String
  offerNr : Option Int
  priceCents : Option Int
  vendorLabel : Option String
  reviewNr : Option Int
  reviewTitle : Option String
  personName : Option String
  rating1 : Option Int
  deriving Inhabited

structure Q8Row where
  nr : Int
  title : String
  text : String
  reviewDateMs : Int
  personName : String
  rating1 : Option Int
  rating2 : Option Int
  rating3 : Option Int
  rating4 : Option Int
  deriving Inhabited

structure Q9Row where
  nr : Int
  title : String
  personNr : Int
  personName : String
  personMbox : String
  personCountry : String
  deriving Inhabited

structure Q10Row where
  nr : Int
  priceCents : Int
  deriving Inhabited

/-- Helper: execute `f` across all shards in parallel (running shard 0 on caller thread). -/
@[inline] def scatterGather {α : Type} (shards : Array Shard) (f : Shard → α) : Array α := Id.run do
  let n := shards.size
  if n == 0 then return #[]
  if n == 1 then return #[f shards[0]!]
  let mut tasks : Array (Task α) := Array.mkEmpty (n - 1)
  for i in [1:n] do
    let s := shards[i]!
    tasks := tasks.push (Task.spawn (prio := .default) fun _ => f s)
  let r0 := f shards[0]!
  let mut out : Array α := Array.mkEmpty n
  out := out.push r0
  for t in tasks do
    out := out.push t.get
  return out

/-- Helper: take up to `k` elements from an array. -/
@[inline] def takeArr {α : Type} (arr : Array α) (k : Nat) : Array α :=
  if arr.size <= k then arr else arr.extract 0 k

/-- **Q1**: distinct `(p.nr, p.label)` where `pt ∈ p.types`, `p.propertynum1 > 100`,
    `pf1 ∈ p.features`, `pf2 ∈ p.features`, ordered by `label ASC`, `LIMIT 10`. -/
def runQ1 (eng : DistEngine) (params : BsbmParams) : Array Q1Row := Id.run do
  let pt := params.pt
  let pf1 := params.pf1
  let pf2 := params.pf2
  let partials := scatterGather eng.shards fun s => Id.run do
    let mut localRows : Array Q1Row := #[]
    if let some pnrs := s.byType[pt]? then
      for pnr in pnrs do
        if let some p := s.products[pnr]? then
          if optIntGt p.propertyNum1 100 && hasInt p.features pf1 && hasInt p.features pf2 then
            localRows := localRows.push { nr := p.nr, label := p.label }
    let sorted := localRows.qsort (fun a b => a.label < b.label)
    return takeArr sorted 10
  let mut merged : Array Q1Row := #[]
  for part in partials do
    for r in part do
      merged := merged.push r
  let sorted := merged.qsort (fun a b => a.label < b.label)
  return takeArr sorted 10

/-- **Q2**: all `(p.label, ..., f)` for `p.nr == prod` joined with `p.features`
    (requiring `p.producer` to exist in `producer`). Routed to 1 shard. -/
def runQ2 (eng : DistEngine) (params : BsbmParams) : Array Q2Row := Id.run do
  let sid := shardIdx params.prod eng.numShards
  let s := eng.shards[sid]!
  match s.products[params.prod]? with
  | none => return #[]
  | some p =>
    match s.producers[p.producer]? with
    | none => return #[]
    | some prodRec =>
      let mut out : Array Q2Row := Array.mkEmpty p.features.size
      for f in p.features do
        out := out.push {
          label := p.label
          comment := p.comment
          producerLabel := prodRec.label
          propertyTex1 := p.propertyTex1
          propertyTex2 := p.propertyTex2
          propertyTex3 := p.propertyTex3
          propertyNum1 := p.propertyNum1
          propertyNum2 := p.propertyNum2
          feature := f
        }
      return out

/-- **Q3**: `(p.nr, p.label)` where `pt ∈ p.types`, `p.propertynum1 > 100`,
    `p.propertynum3 < 1500` (non-null), `pf1 ∈ p.features`, `pf2 ∉ p.features`,
    ordered by `label ASC`, `LIMIT 10`. -/
def runQ3 (eng : DistEngine) (params : BsbmParams) : Array Q3Row := Id.run do
  let pt := params.pt
  let pf1 := params.pf1
  let pf2 := params.pf2
  let partials := scatterGather eng.shards fun s => Id.run do
    let mut localRows : Array Q3Row := #[]
    if let some pnrs := s.byType[pt]? then
      for pnr in pnrs do
        if let some p := s.products[pnr]? then
          if optIntGt p.propertyNum1 100 && optIntLt p.propertyNum3 1500 &&
             hasInt p.features pf1 && !hasInt p.features pf2 then
            localRows := localRows.push { nr := p.nr, label := p.label }
    let sorted := localRows.qsort (fun a b => a.label < b.label)
    return takeArr sorted 10
  let mut merged : Array Q3Row := #[]
  for part in partials do
    for r in part do
      merged := merged.push r
  let sorted := merged.qsort (fun a b => a.label < b.label)
  return takeArr sorted 10

/-- **Q4**: distinct `(p.nr, p.label, p.propertytex1)` where `pt ∈ p.types`,
    `pf1 ∈ p.features`, AND (`(p.propertynum1 > 100 && pf2 ∈ p.features) ||
    (p.propertynum2 > 100 && pf3 ∈ p.features)`), ordered by `label ASC`,
    `LIMIT 10 OFFSET 5`. -/
def runQ4 (eng : DistEngine) (params : BsbmParams) : Array Q4Row := Id.run do
  let pt := params.pt
  let pf1 := params.pf1
  let pf2 := params.pf2
  let pf3 := params.pf3
  let partials := scatterGather eng.shards fun s => Id.run do
    let mut localRows : Array Q4Row := #[]
    if let some pnrs := s.byType[pt]? then
      for pnr in pnrs do
        if let some p := s.products[pnr]? then
          if hasInt p.features pf1 then
            let branch1 := optIntGt p.propertyNum1 100 && hasInt p.features pf2
            let branch2 := optIntGt p.propertyNum2 100 && hasInt p.features pf3
            if branch1 || branch2 then
              localRows := localRows.push { nr := p.nr, label := p.label, propertyTex1 := p.propertyTex1 }
    let sorted := localRows.qsort (fun a b => a.label < b.label)
    return takeArr sorted 15
  let mut merged : Array Q4Row := #[]
  for part in partials do
    for r in part do
      merged := merged.push r
  let sorted := merged.qsort (fun a b => a.label < b.label)
  if sorted.size <= 5 then
    return #[]
  else
    let endIdx := min 15 sorted.size
    return sorted.extract 5 endIdx

/-- **Q5**: distinct `(p.nr, p.label)` where `p.nr != prod`, `p` shares at least one feature
    with `po` (`po.nr == prod`), `po.propertynum1 - 120 < p.propertynum1 < po.propertynum1 + 120`,
    `po.propertynum2 - 170 < p.propertynum2 < po.propertynum2 + 170`,
    ordered by `label ASC`, `LIMIT 5`. -/
def runQ5 (eng : DistEngine) (params : BsbmParams) : Array Q5Row := Id.run do
  let prodSid := shardIdx params.prod eng.numShards
  let prodShard := eng.shards[prodSid]!
  let some po := prodShard.products[params.prod]? | return #[]
  let some n1 := po.propertyNum1 | return #[]
  let some n2 := po.propertyNum2 | return #[]
  if po.features.isEmpty then return #[]
  let lo1 := n1 - 120
  let hi1 := n1 + 120
  let lo2 := n2 - 170
  let hi2 := n2 + 170
  let poFeats := po.features
  let prodNr := params.prod
  let partials := scatterGather eng.shards fun s => Id.run do
    let mut seen : Std.HashMap Int Unit := {}
    let mut localRows : Array Q5Row := #[]
    for f in poFeats do
      if let some pnrs := s.byFeature[f]? then
        for pnr in pnrs do
          if pnr != prodNr && !seen.contains pnr then
            seen := seen.insert pnr ()
            if let some p := s.products[pnr]? then
              if optIntBetweenStrict p.propertyNum1 lo1 hi1 &&
                 optIntBetweenStrict p.propertyNum2 lo2 hi2 then
                localRows := localRows.push { nr := p.nr, label := p.label }
    let sorted := localRows.qsort (fun a b => a.label < b.label)
    return takeArr sorted 5
  let mut merged : Array Q5Row := #[]
  for part in partials do
    for r in part do
      merged := merged.push r
  let sorted := merged.qsort (fun a b => a.label < b.label)
  return takeArr sorted 5

/-- **Q7**: `p` (`nr == prod`) LEFT JOIN (`ov` RIGHT JOIN `rpn` ON true) ON true, where
    `ov` = offers of `prod` with `vendor.country == "DE"` and `validto_ms > cutoff_ms`,
    and `rpn` = reviews of `prod` with valid person. Routed to 1 shard (`prod % P`). -/
def runQ7 (eng : DistEngine) (params : BsbmParams) : Array Q7Row := Id.run do
  let sid := shardIdx params.prod eng.numShards
  let s := eng.shards[sid]!
  let some p := s.products[params.prod]? | return #[]
  let allOffers := s.offersByProd[params.prod]?.getD #[]
  let mut ov : Array OfferMV := #[]
  for o in allOffers do
    if o.hasVendor && o.vendorCountry == "DE" && o.validToMs > params.cutoffMs then
      ov := ov.push o
  let allRevs := s.reviewsByProd[params.prod]?.getD #[]
  let mut rpn : Array ReviewMV := #[]
  for r in allRevs do
    if r.hasPerson then
      rpn := rpn.push r
  if rpn.isEmpty then
    return #[{
      productLabel := p.label
      offerNr := none
      priceCents := none
      vendorLabel := none
      reviewNr := none
      reviewTitle := none
      personName := none
      rating1 := none
    }]
  else if ov.isEmpty then
    let mut out : Array Q7Row := Array.mkEmpty rpn.size
    for r in rpn do
      out := out.push {
        productLabel := p.label
        offerNr := none
        priceCents := none
        vendorLabel := none
        reviewNr := some r.nr
        reviewTitle := some r.title
        personName := some r.personName
        rating1 := r.rating1
      }
    return out
  else
    let mut out : Array Q7Row := Array.mkEmpty (ov.size * rpn.size)
    for o in ov do
      for r in rpn do
        out := out.push {
          productLabel := p.label
          offerNr := some o.nr
          priceCents := some o.priceCents
          vendorLabel := some o.vendorLabel
          reviewNr := some r.nr
          reviewTitle := some r.title
          personName := some r.personName
          rating1 := r.rating1
        }
    return out

/-- **Q8**: reviews of `prod` with `language == "en"` (and valid person),
    ordered by `reviewdate_ms DESC`, `LIMIT 20`. Routed to 1 shard (`prod % P`). -/
def runQ8 (eng : DistEngine) (params : BsbmParams) : Array Q8Row := Id.run do
  let sid := shardIdx params.prod eng.numShards
  let s := eng.shards[sid]!
  let revs := s.reviewsByProd[params.prod]?.getD #[]
  let mut matched : Array Q8Row := #[]
  for r in revs do
    if r.hasPerson && r.language == "en" then
      matched := matched.push {
        nr := r.nr
        title := r.title
        text := r.text
        reviewDateMs := r.reviewDateMs
        personName := r.personName
        rating1 := r.rating1
        rating2 := r.rating2
        rating3 := r.rating3
        rating4 := r.rating4
      }
  let sorted := matched.qsort (fun a b => a.reviewDateMs > b.reviewDateMs)
  return takeArr sorted 20

/-- **Q9**: look up `r` with `r.nr == review`, find its `person` `p`, then all `r2`
    with `r2.person == p.nr`. Routed to 1 shard for `r` + 1 shard for `p.nr`. -/
def runQ9 (eng : DistEngine) (params : BsbmParams) : Array Q9Row := Id.run do
  let sidR := shardIdx params.review eng.numShards
  let sR := eng.shards[sidR]!
  let some r := sR.reviewsByNr[params.review]? | return #[]
  if !r.hasPerson then return #[]
  let sidP := shardIdx r.person eng.numShards
  let sP := eng.shards[sidP]!
  let revs := sP.reviewsByPerson[r.person]?.getD #[]
  let mut out : Array Q9Row := Array.mkEmpty revs.size
  for r2 in revs do
    if r2.hasPerson then
      out := out.push {
        nr := r2.nr
        title := r2.title
        personNr := r2.person
        personName := r2.personName
        personMbox := r2.personMbox
        personCountry := r2.personCountry
      }
  return out

/-- **Q10**: distinct `(o.nr, o.price_cents)` where `o.product == offer_prod`,
    `o.deliverydays <= 3`, `o.vendorCountry == "US"`, `o.validto_ms > cutoff_ms`,
    ordered by `price_cents ASC`, `LIMIT 10`. Routed to 1 shard (`offer_prod % P`). -/
def runQ10 (eng : DistEngine) (params : BsbmParams) : Array Q10Row := Id.run do
  let sid := shardIdx params.offerProd eng.numShards
  let s := eng.shards[sid]!
  let offers := s.offersByProd[params.offerProd]?.getD #[]
  let mut matched : Array Q10Row := #[]
  for o in offers do
    if o.hasVendor && o.deliveryDays <= 3 && o.vendorCountry == "US" && o.validToMs > params.cutoffMs then
      matched := matched.push { nr := o.nr, priceCents := o.priceCents }
  let sorted := matched.qsort (fun a b => a.priceCents < b.priceCents)
  return takeArr sorted 10

/-- **Q12**: offer `o` where `o.nr == offer` (joined with product & vendor).
    Routed to 1 shard (`offer % P`). -/
def runQ12 (eng : DistEngine) (params : BsbmParams) : Array OfferMV := Id.run do
  let sid := shardIdx params.offer eng.numShards
  let s := eng.shards[sid]!
  match s.offersByNr[params.offer]? with
  | some o =>
    if o.hasProduct && o.hasVendor then #[o] else #[]
  | none => #[]

/-- Dispatch any BSBM Explore query by ID (1..12) and return its row count. -/
@[inline] def runQueryCount (eng : DistEngine) (params : BsbmParams) (qid : Nat) : Nat :=
  match qid with
  | 1  => (runQ1 eng params).size
  | 2  => (runQ2 eng params).size
  | 3  => (runQ3 eng params).size
  | 4  => (runQ4 eng params).size
  | 5  => (runQ5 eng params).size
  | 7  => (runQ7 eng params).size
  | 8  => (runQ8 eng params).size
  | 9  => (runQ9 eng params).size
  | 10 => (runQ10 eng params).size
  | 12 => (runQ12 eng params).size
  | _  => 0

end CypherLean.Distributed
