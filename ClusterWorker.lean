import CypherLean.Distributed.PosixBTree
import CypherLean.Distributed.ClusterProto
import CypherLean.Distributed.PosixFFI
import CypherLean.Distributed.Engine
import Std.Data.HashMap

open CypherLean.Distributed
open CypherLean.Distributed.Proto

/-!
# `dist-worker`: Multi-Process Distributed Shard Worker Executable

Real OS-process shard worker backed by 9 durable on-disk POSIX CoW B+Trees / GIN
inverted indexes (`PosixBTree` / `PosixGin`) and a multi-connection length-prefixed
TCP RPC server (`PosixFFI` + `ClusterProto`).

CLI:
  `dist-worker --shard-id <i> --num-shards <P> --port <port> --dir <shard_dir>`
-/

structure WorkerConfig where
  shardId : Nat := 0
  numShards : Nat := 1
  port : UInt32 := 19100
  dir : System.FilePath := "/tmp/cypher_lean_shard_0"
  deriving Repr

def parseWorkerArgs (args : List String) : Except String WorkerConfig := do
  let mut cfg : WorkerConfig := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--shard-id" :: v :: tl =>
      match v.toNat? with
      | some n => cfg := { cfg with shardId := n }
      | none => throw s!"invalid --shard-id: {v}"
      rest := tl
    | "--num-shards" :: v :: tl =>
      match v.toNat? with
      | some n => cfg := { cfg with numShards := if n == 0 then 1 else n }
      | none => throw s!"invalid --num-shards: {v}"
      rest := tl
    | "--port" :: v :: tl =>
      match v.toNat? with
      | some n => cfg := { cfg with port := UInt32.ofNat n }
      | none => throw s!"invalid --port: {v}"
      rest := tl
    | "--dir" :: v :: tl =>
      cfg := { cfg with dir := System.FilePath.mk v }
      rest := tl
    | flag :: _ =>
      throw s!"unknown or incomplete CLI option: {flag}"
    | [] => break
  return cfg

/-- Mutable shard state holding all 9 real POSIX on-disk B+Trees and GIN indexes. -/
structure WorkerState where
  shardId : Nat
  numShards : Nat
  epoch : Nat
  watermark : Int
  products : PosixBTree
  producers : PosixBTree
  typesGin : PosixGin
  featuresGin : PosixGin
  offersByNr : PosixBTree
  offersByProd : PosixBTree
  reviewsByNr : PosixBTree
  reviewsByPerson : PosixBTree
  reviewsByProd : PosixBTree

namespace WorkerState

def openAll (shardId numShards : Nat) (dir : System.FilePath) : IO WorkerState := do
  IO.FS.createDirAll dir
  let products ← PosixBTree.openOrCreate dir "products"
  let producers ← PosixBTree.openOrCreate dir "producers"
  let typesGin ← PosixGin.openOrCreate dir "types_gin"
  let featuresGin ← PosixGin.openOrCreate dir "features_gin"
  let offersByNr ← PosixBTree.openOrCreate dir "offers_by_nr"
  let offersByProd ← PosixBTree.openOrCreate dir "offers_by_prod"
  let reviewsByNr ← PosixBTree.openOrCreate dir "reviews_by_nr"
  let reviewsByPerson ← PosixBTree.openOrCreate dir "reviews_by_person"
  let reviewsByProd ← PosixBTree.openOrCreate dir "reviews_by_prod"
  let restoredEpoch := if products.epoch > 0 then products.epoch else 0
  return {
    shardId
    numShards
    epoch := restoredEpoch
    watermark := 0
    products
    producers
    typesGin
    featuresGin
    offersByNr
    offersByProd
    reviewsByNr
    reviewsByPerson
    reviewsByProd
  }

def totalDiskBytes (st : WorkerState) : Nat :=
  st.products.fileEnd.toNat +
  st.producers.fileEnd.toNat +
  st.typesGin.tree.fileEnd.toNat +
  st.featuresGin.tree.fileEnd.toNat +
  st.offersByNr.fileEnd.toNat +
  st.offersByProd.fileEnd.toNat +
  st.reviewsByNr.fileEnd.toNat +
  st.reviewsByPerson.fileEnd.toNat +
  st.reviewsByProd.fileEnd.toNat

def totalBTreePages (st : WorkerState) : Nat :=
  st.products.pageCount +
  st.producers.pageCount +
  st.typesGin.tree.pageCount +
  st.featuresGin.tree.pageCount +
  st.offersByNr.pageCount +
  st.offersByProd.pageCount +
  st.reviewsByNr.pageCount +
  st.reviewsByPerson.pageCount +
  st.reviewsByProd.pageCount

def closeAll (st : WorkerState) : IO Unit := do
  st.products.close
  st.producers.close
  st.typesGin.close
  st.featuresGin.close
  st.offersByNr.close
  st.offersByProd.close
  st.reviewsByNr.close
  st.reviewsByPerson.close
  st.reviewsByProd.close

end WorkerState

/-! ## On-Disk B+Tree Lookup Helpers -/

private def lookupProduct (st : WorkerState) (pid : Int) : IO (Option ProductMV) := do
  match ← st.products.lookup pid with
  | none => return none
  | some bs =>
    match decodeProductMV bs with
    | .ok p => return some p
    | .error err => throw (IO.userError s!"decodeProductMV error for {pid}: {err}")

private def lookupOffersByProd (st : WorkerState) (prod : Int) : IO (Array OfferMV) := do
  match ← st.offersByProd.lookup prod with
  | none => return #[]
  | some bs =>
    match decodeOfferList bs with
    | .ok xs => return xs
    | .error err => throw (IO.userError s!"decodeOfferList error for {prod}: {err}")

private def lookupOfferByNr (st : WorkerState) (nr : Int) : IO (Option OfferMV) := do
  match ← st.offersByNr.lookup nr with
  | none => return none
  | some bs =>
    match decodeOfferMV bs with
    | .ok o => return some o
    | .error err => throw (IO.userError s!"decodeOfferMV error for {nr}: {err}")

private def lookupReviewsByProd (st : WorkerState) (prod : Int) : IO (Array ReviewMV) := do
  match ← st.reviewsByProd.lookup prod with
  | none => return #[]
  | some bs =>
    match decodeReviewList bs with
    | .ok xs => return xs
    | .error err => throw (IO.userError s!"decodeReviewList error for {prod}: {err}")

private def lookupReviewByNr (st : WorkerState) (nr : Int) : IO (Option ReviewMV) := do
  match ← st.reviewsByNr.lookup nr with
  | none => return none
  | some bs =>
    match decodeReviewMV bs with
    | .ok r => return some r
    | .error err => throw (IO.userError s!"decodeReviewMV error for {nr}: {err}")

private def lookupReviewsByPerson (st : WorkerState) (person : Int) : IO (Array ReviewMV) := do
  match ← st.reviewsByPerson.lookup person with
  | none => return #[]
  | some bs =>
    match decodeReviewList bs with
    | .ok xs => return xs
    | .error err => throw (IO.userError s!"decodeReviewList error for {person}: {err}")

/-! ## Query Execution Against Real On-Disk `PosixBTree` & `PosixGin` -/

private def handleQuery (st : WorkerState) (qid : Nat) (params : BsbmParams) : IO WorkerResp := do
  match qid with
  | 1 =>
    let tIds ← st.typesGin.lookup params.pt
    let f1Ids ← st.featuresGin.lookup params.pf1
    let f2Ids ← st.featuresGin.lookup params.pf2
    let cands := postIntersect (postIntersect tIds f1Ids) f2Ids
    let mut rows : Array (Int × String) := #[]
    for pid in cands do
      if let some p ← lookupProduct st pid then
        if optIntGt p.propertyNum1 100 then
          rows := rows.push (p.nr, p.label)
    let sorted := rows.qsort (fun a b => a.2 < b.2)
    return .queryLabeledRows (takeArr sorted 10)
  | 2 =>
    match ← lookupProduct st params.prod with
    | none => return .queryCount 0
    | some p =>
      match ← st.producers.lookup p.producer with
      | some _ => return .queryCount p.features.size
      | none => return .queryCount 0
  | 3 =>
    let tIds ← st.typesGin.lookup params.pt
    let f1Ids ← st.featuresGin.lookup params.pf1
    let f2Ids ← st.featuresGin.lookup params.pf2
    let cands := postDiff (postIntersect tIds f1Ids) f2Ids
    let mut rows : Array (Int × String) := #[]
    for pid in cands do
      if let some p ← lookupProduct st pid then
        if optIntGt p.propertyNum1 100 && optIntLt p.propertyNum3 1500 then
          rows := rows.push (p.nr, p.label)
    let sorted := rows.qsort (fun a b => a.2 < b.2)
    return .queryLabeledRows (takeArr sorted 10)
  | 4 =>
    let tIds ← st.typesGin.lookup params.pt
    let f1Ids ← st.featuresGin.lookup params.pf1
    let f2Ids ← st.featuresGin.lookup params.pf2
    let f3Ids ← st.featuresGin.lookup params.pf3
    let base := postIntersect tIds f1Ids
    let cands := postUnion (postIntersect base f2Ids) (postIntersect base f3Ids)
    let mut rows : Array (Int × String) := #[]
    for pid in cands do
      if let some p ← lookupProduct st pid then
        let branch1 := optIntGt p.propertyNum1 100 && hasInt p.features params.pf2
        let branch2 := optIntGt p.propertyNum2 100 && hasInt p.features params.pf3
        if branch1 || branch2 then
          rows := rows.push (p.nr, p.label)
    let sorted := rows.qsort (fun a b => a.2 < b.2)
    return .queryLabeledRows (takeArr sorted 15)
  | 7 =>
    match ← lookupProduct st params.prod with
    | none => return .queryCount 0
    | some _ =>
      let allOffers ← lookupOffersByProd st params.prod
      let mut ovCount : Nat := 0
      for o in allOffers do
        if o.hasVendor && o.vendorCountry == "DE" && o.validToMs > params.cutoffMs then
          ovCount := ovCount + 1
      let allRevs ← lookupReviewsByProd st params.prod
      let mut rpnCount : Nat := 0
      for r in allRevs do
        if r.hasPerson then
          rpnCount := rpnCount + 1
      let cnt :=
        if rpnCount == 0 then 1
        else if ovCount == 0 then rpnCount
        else ovCount * rpnCount
      return .queryCount cnt
  | 8 =>
    let revs ← lookupReviewsByProd st params.prod
    let mut matched : Array Int := #[]
    for r in revs do
      if r.hasPerson && r.language == "en" then
        matched := matched.push r.reviewDateMs
    let sorted := matched.qsort (fun a b => a > b)
    return .queryCount (min 20 sorted.size)
  | 10 =>
    let offers ← lookupOffersByProd st params.offerProd
    let mut seen : Std.HashMap Int Int := Std.HashMap.emptyWithCapacity 0
    for o in offers do
      if o.hasVendor && o.deliveryDays <= 3 && o.vendorCountry == "US" &&
         o.validToMs > params.cutoffMs then
        if !seen.contains o.nr then
          seen := seen.insert o.nr o.priceCents
    let mut matched : Array (Int × Int) := Array.mkEmpty seen.size
    for (nr, price) in seen do
      matched := matched.push (nr, price)
    let sorted := matched.qsort (fun a b => a.2 < b.2)
    return .queryCount (min 10 sorted.size)
  | 12 =>
    match ← lookupOfferByNr st params.offer with
    | some o =>
      return .queryCount (if o.hasProduct && o.hasVendor then 1 else 0)
    | none => return .queryCount 0
  | _ =>
    return .err s!"unsupported query id: {qid}"

/-! ## Request Dispatch -/

private def handleRequest (req : WorkerReq) (stateRef : IO.Ref WorkerState) :
    IO (WorkerResp × Bool) := do
  match req with
  | .ping =>
    let st ← stateRef.get
    let pid ← IO.Process.getPID
    return (.pong pid.toNat st.shardId, false)
  | .stats =>
    let st ← stateRef.get
    let pid ← IO.Process.getPID
    return (.statsResp pid.toNat st.epoch st.watermark st.totalDiskBytes st.totalBTreePages, false)
  | .ingestBatch epoch watermark producers vendors persons products typePairs featPairs
      offersByNr offersByProd reviewsByNr reviewsByPerson reviewsByProd =>
    let st ← stateRef.get
    let prodEntries := products.map fun p => (p.nr, encodeProductMV p)
    let producerEntries := producers.map fun p => (p.nr, encodeProducer p)
    let offerNrEntries := offersByNr.map fun o => (o.nr, encodeOfferMV o)
    let offerProdEntries := offersByProd.map fun (k, xs) => (k, encodeOfferList xs)
    let revNrEntries := reviewsByNr.map fun r => (r.nr, encodeReviewMV r)
    let revPersEntries := reviewsByPerson.map fun (k, xs) => (k, encodeReviewList xs)
    let revProdEntries := reviewsByProd.map fun (k, xs) => (k, encodeReviewList xs)

    let products' ← st.products.bulkLoadCommit prodEntries epoch
    let producers' ← st.producers.bulkLoadCommit producerEntries epoch
    let typesGin' ← st.typesGin.bulkLoadCommit typePairs epoch
    let featuresGin' ← st.featuresGin.bulkLoadCommit featPairs epoch
    let offersByNr' ← st.offersByNr.bulkLoadCommit offerNrEntries epoch
    let offersByProd' ← st.offersByProd.bulkLoadCommit offerProdEntries epoch
    let reviewsByNr' ← st.reviewsByNr.bulkLoadCommit revNrEntries epoch
    let reviewsByPerson' ← st.reviewsByPerson.bulkLoadCommit revPersEntries epoch
    let reviewsByProd' ← st.reviewsByProd.bulkLoadCommit revProdEntries epoch

    let st' : WorkerState := {
      st with
      epoch
      watermark
      products := products'
      producers := producers'
      typesGin := typesGin'
      featuresGin := featuresGin'
      offersByNr := offersByNr'
      offersByProd := offersByProd'
      reviewsByNr := reviewsByNr'
      reviewsByPerson := reviewsByPerson'
      reviewsByProd := reviewsByProd'
    }
    stateRef.set st'
    let totalRows :=
      producers.size + vendors.size + persons.size + products.size +
      typePairs.size + featPairs.size + offersByNr.size + reviewsByNr.size
    return (.ack epoch watermark totalRows st'.totalDiskBytes, false)
  | .cdcOffers epoch watermark offers =>
    let st ← stateRef.get
    let nrUpdates := offers.map fun o => (o.nr, encodeOfferMV o)
    let offersByNr' ← st.offersByNr.insertBatchCommit nrUpdates epoch

    let mut byProd : Std.HashMap Int (Array OfferMV) := Std.HashMap.emptyWithCapacity 0
    for o in offers do
      let cur := byProd[o.product]?.getD #[]
      byProd := byProd.insert o.product (cur.push o)

    let mut prodUpdates : Array (Int × ByteArray) := Array.mkEmpty byProd.size
    for (prod, newOffers) in byProd do
      let mut existing ← lookupOffersByProd st prod
      for o in newOffers do
        existing := upsertOfferInArr existing o
      prodUpdates := prodUpdates.push (prod, encodeOfferList existing)

    let offersByProd' ← st.offersByProd.insertBatchCommit prodUpdates epoch
    let st' : WorkerState := {
      st with
      epoch
      watermark
      offersByNr := offersByNr'
      offersByProd := offersByProd'
    }
    stateRef.set st'
    return (.ack epoch watermark offers.size st'.totalDiskBytes, false)
  | .query qid params =>
    let st ← stateRef.get
    let resp ← handleQuery st qid params
    return (resp, false)
  | .queryQ5Probe prod =>
    let st ← stateRef.get
    match ← lookupProduct st prod with
    | some p =>
      match p.propertyNum1, p.propertyNum2 with
      | some n1, some n2 =>
        if p.features.isEmpty then
          return (.q5ProbeResp false 0 0 #[], false)
        else
          return (.q5ProbeResp true n1 n2 p.features, false)
      | _, _ =>
        return (.q5ProbeResp false 0 0 #[], false)
    | none =>
      return (.q5ProbeResp false 0 0 #[], false)
  | .queryQ5Shard prod pnum1 pnum2 features =>
    let st ← stateRef.get
    let cands ← st.featuresGin.queryUnionAll features.toList
    let lo1 := pnum1 - 120
    let hi1 := pnum1 + 120
    let lo2 := pnum2 - 170
    let hi2 := pnum2 + 170
    let mut rows : Array (Int × String) := #[]
    for pid in cands do
      if pid != prod then
        if let some p ← lookupProduct st pid then
          if optIntBetweenStrict p.propertyNum1 lo1 hi1 &&
             optIntBetweenStrict p.propertyNum2 lo2 hi2 then
            rows := rows.push (p.nr, p.label)
    let sorted := rows.qsort (fun a b => a.2 < b.2)
    return (.queryLabeledRows (takeArr sorted 5), false)
  | .queryQ9Person reviewNr =>
    let st ← stateRef.get
    match ← lookupReviewByNr st reviewNr with
    | some r =>
      if r.hasPerson then
        return (.q9PersonResp true r.person, false)
      else
        return (.q9PersonResp false 0, false)
    | none =>
      return (.q9PersonResp false 0, false)
  | .queryQ9ByPerson personNr =>
    let st ← stateRef.get
    let revs ← lookupReviewsByPerson st personNr
    let mut cnt : Nat := 0
    for r in revs do
      if r.hasPerson then
        cnt := cnt + 1
    return (.queryCount cnt, false)
  | .shutdown =>
    let st ← stateRef.get
    return (.ack st.epoch st.watermark 0 st.totalDiskBytes, true)

/-! ## Multi-Connection TCP Client Loop -/

private def handleClient (clientFd : UInt32) (stateRef : IO.Ref WorkerState)
    (shutdownRef : IO.Ref Bool) : IO Unit := do
  let mut doExit := false
  try
    while !(← shutdownRef.get) do
      let some frame ← Posix.tcpRecvFrame clientFd | break
      let (resp, shouldShutdown) ←
        match decodeReq frame with
        | .error err => pure (.err err, false)
        | .ok req =>
          try
            handleRequest req stateRef
          catch e =>
            pure (.err (toString e), false)
      Posix.tcpSendFrame clientFd (encodeResp resp)
      if shouldShutdown then
        shutdownRef.set true
        doExit := true
        break
  catch _ =>
    pure ()
  finally
    Posix.tcpClose clientFd
  if doExit then
    let st ← stateRef.get
    st.closeAll
    IO.Process.exit 0

def main (args : List String) : IO UInt32 := do
  let cfg ← match parseWorkerArgs args with
    | .ok c => pure c
    | .error err =>
      IO.eprintln s!"dist-worker error: {err}"
      return 1

  let initState ← WorkerState.openAll cfg.shardId cfg.numShards cfg.dir
  let stateRef ← IO.mkRef initState
  let shutdownRef ← IO.mkRef false
  let listenFd ← Posix.tcpListen cfg.port

  while !(← shutdownRef.get) do
    let clientFd ← Posix.tcpAccept listenFd
    let _ ← IO.asTask (prio := .dedicated) (handleClient clientFd stateRef shutdownRef)

  Posix.tcpClose listenFd
  let st ← stateRef.get
  st.closeAll
  return 0
