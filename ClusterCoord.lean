import CypherLean.Distributed.ClusterProto
import CypherLean.Distributed.PosixFFI
import CypherLean.Distributed.Engine
import Std.Data.HashMap

open CypherLean.Distributed
open CypherLean.Distributed.Proto

/-!
# `dist-coord`: Multi-Process Distributed Coordinator & Benchmark Executable

Spawns `P` real `dist-worker` OS processes, orchestrates:
1. Parallel distributed MV ingestion over TCP into real on-disk POSIX B+Trees & GIN indexes.
2. Single-client median latency & row-count verification for all 10 BSBM Explore queries.
3. Real `SIGKILL` (`kill -9`) worker crash, OS process respawn, POSIX `.meta`+`.btree` recovery,
   and full Q1–Q12 post-crash equivalence verification.
4. Multi-client concurrent TCP query throughput (QPS) across `C` dedicated client threads.
5. Live streaming CDC delta batch (`cdc_offers.tsv`) over TCP using CoW B+Tree path-copying
   `insertBatchCommit` + `fsync`.
6. Clean cluster shutdown and machine-parseable `RESULT_JSON` output.
-/

structure CoordConfig where
  workerBin : String := ".lake/build/bin/dist-worker"
  dataDir : System.FilePath := "."
  clusterDir : System.FilePath := "/tmp/cypher_lean_cluster"
  shards : Nat := 4
  basePort : UInt32 := 19100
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

def parseCoordArgs (args : List String) : Except String CoordConfig := do
  let mut cfg : CoordConfig := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--worker-bin" :: v :: tl =>
      cfg := { cfg with workerBin := v }
      rest := tl
    | "--data-dir" :: v :: tl =>
      cfg := { cfg with dataDir := System.FilePath.mk v }
      rest := tl
    | "--cluster-dir" :: v :: tl =>
      cfg := { cfg with clusterDir := System.FilePath.mk v }
      rest := tl
    | "--shards" :: v :: tl =>
      match v.toNat? with
      | some n => cfg := { cfg with shards := if n == 0 then 1 else n }
      | none => throw s!"invalid --shards: {v}"
      rest := tl
    | "--base-port" :: v :: tl =>
      match v.toNat? with
      | some n => cfg := { cfg with basePort := UInt32.ofNat n }
      | none => throw s!"invalid --base-port: {v}"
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

/-! ## Worker Process & TCP RPC Helpers -/

abbrev WorkerChild := IO.Process.Child { stdin := .null, stdout := .inherit, stderr := .inherit }

private def spawnWorker (workerBin : String) (shardId numShards : Nat) (port : UInt32)
    (shardDir : System.FilePath) : IO WorkerChild :=
  IO.Process.spawn {
    cmd := workerBin
    args := #[
      "--shard-id", toString shardId,
      "--num-shards", toString numShards,
      "--port", toString port.toNat,
      "--dir", shardDir.toString
    ]
    stdin := .null
    stdout := .inherit
    stderr := .inherit
  }

private def connectWithRetry (host : String) (port : UInt32) (attempts : Nat := 40) : IO UInt32 := do
  let mut lastErr : String := "connection failed"
  for _ in [:attempts] do
    try
      let fd ← Posix.tcpConnect host port
      return fd
    catch e =>
      lastErr := toString e
      IO.sleep 25
  throw (IO.userError s!"failed to connect to {host}:{port} after {attempts} attempts: {lastErr}")

private def rpcCallPayload (fd : UInt32) (payload : ByteArray) : IO WorkerResp := do
  Posix.tcpSendFrame fd payload
  let some frame ← Posix.tcpRecvFrame fd
    | throw (IO.userError "unexpected EOF waiting for worker RPC response")
  match decodeResp frame with
  | .ok (.err msg) => throw (IO.userError s!"worker RPC error: {msg}")
  | .ok resp => return resp
  | .error err => throw (IO.userError s!"worker RPC decode error: {err}")

private def rpcCall (fd : UInt32) (req : WorkerReq) : IO WorkerResp :=
  rpcCallPayload fd (encodeReq req)

private def scatterGatherRpc (conns : Array UInt32) (req : WorkerReq) : IO (Array WorkerResp) := do
  let n := conns.size
  if n == 0 then return #[]
  let payload := encodeReq req
  if n == 1 then
    return #[← rpcCallPayload conns[0]! payload]
  let mut tasks : Array (Task (Except IO.Error WorkerResp)) := Array.mkEmpty (n - 1)
  for i in [1:n] do
    let fd := conns[i]!
    let t ← IO.asTask (prio := .dedicated) (rpcCallPayload fd payload)
    tasks := tasks.push t
  let r0 ← rpcCallPayload conns[0]! payload
  let mut out : Array WorkerResp := Array.mkEmpty n
  out := out.push r0
  for t in tasks do
    match ← IO.wait t with
    | .ok r => out := out.push r
    | .error e => throw e
  return out

private def mergeLabeledRows (resps : Array WorkerResp) : IO (Array (Int × String)) := do
  let mut merged : Array (Int × String) := #[]
  for r in resps do
    match r with
    | .queryLabeledRows rows =>
      for row in rows do
        merged := merged.push row
    | _ =>
      throw (IO.userError s!"expected queryLabeledRows from worker")
  return merged.qsort (fun a b => a.2 < b.2)

private def expectQueryCount : WorkerResp → IO Nat
  | .queryCount n => return n
  | _ => throw (IO.userError "expected queryCount response from worker")

/-! ## Distributed Query Execution Over Real TCP Sockets -/

private def execDistQuery (conns : Array UInt32) (params : BsbmParams) (qid : Nat) : IO Nat := do
  let P := conns.size
  match qid with
  | 1 =>
    let resps ← scatterGatherRpc conns (.query 1 params)
    let merged ← mergeLabeledRows resps
    return (takeArr merged 10).size
  | 2 =>
    let fd := conns[shardIdx params.prod P]!
    let resp ← rpcCall fd (.query 2 params)
    expectQueryCount resp
  | 3 =>
    let resps ← scatterGatherRpc conns (.query 3 params)
    let merged ← mergeLabeledRows resps
    return (takeArr merged 10).size
  | 4 =>
    let resps ← scatterGatherRpc conns (.query 4 params)
    let merged ← mergeLabeledRows resps
    if merged.size <= 5 then
      return 0
    else
      return min 10 (merged.size - 5)
  | 5 =>
    let probeFd := conns[shardIdx params.prod P]!
    match ← rpcCall probeFd (.queryQ5Probe params.prod) with
    | .q5ProbeResp true n1 n2 feats =>
      if feats.isEmpty then return 0
      let resps ← scatterGatherRpc conns (.queryQ5Shard params.prod n1 n2 feats)
      let merged ← mergeLabeledRows resps
      return (takeArr merged 5).size
    | .q5ProbeResp false _ _ _ => return 0
    | _ => throw (IO.userError "expected q5ProbeResp from worker")
  | 7 =>
    let fd := conns[shardIdx params.prod P]!
    let resp ← rpcCall fd (.query 7 params)
    expectQueryCount resp
  | 8 =>
    let fd := conns[shardIdx params.prod P]!
    let resp ← rpcCall fd (.query 8 params)
    expectQueryCount resp
  | 9 =>
    let revFd := conns[shardIdx params.review P]!
    match ← rpcCall revFd (.queryQ9Person params.review) with
    | .q9PersonResp true personNr =>
      let persFd := conns[shardIdx personNr P]!
      let resp ← rpcCall persFd (.queryQ9ByPerson personNr)
      expectQueryCount resp
    | .q9PersonResp false _ => return 0
    | _ => throw (IO.userError "expected q9PersonResp from worker")
  | 10 =>
    let fd := conns[shardIdx params.offerProd P]!
    let resp ← rpcCall fd (.query 10 params)
    expectQueryCount resp
  | 12 =>
    let fd := conns[shardIdx params.offer P]!
    let resp ← rpcCall fd (.query 12 params)
    expectQueryCount resp
  | _ =>
    return 0

/-! ## Parallel TSV Parsing & Distributed Ingest Over TCP -/

private structure IngestContext where
  vendors : Std.HashMap Int Vendor
  productLabels : Std.HashMap Int String
  ingestRows : Nat
  ingestMs : Float
  diskBytes : Nat
  btreePages : Nat

private def runDistributedIngest (dataDir : System.FilePath) (conns : Array UInt32) :
    IO IngestContext := do
  let P := conns.size
  let t0 ← IO.monoNanosNow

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

  let prodChunks := splitLineChunks prodText P
  let prodTasks := prodChunks.map fun (sPos, ePos) =>
    Task.spawn (prio := .default) fun _ =>
      forEachLineInRange prodText sPos ePos
        (init := (Array.replicate P (#[] : Array ProductMV), (#[] : Array (Int × String)), 0))
        fun line (buckets, labels, cnt) =>
          match parseProductLine line with
          | some p =>
            let sid := shardIdx p.nr P
            (buckets.modify sid (fun a => a.push p), labels.push (p.nr, p.label), cnt + 1)
          | none => (buckets, labels, cnt)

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

  let (producersMap, nProducers) := tProducers.get
  let (vendorsMap, nVendors) := tVendors.get
  let (personsMap, nPersons) := tPersons.get

  let producersArr : Array Producer := Id.run do
    let mut a : Array Producer := Array.mkEmpty producersMap.size
    for (_, v) in producersMap do a := a.push v
    return a
  let vendorsArr : Array Vendor := Id.run do
    let mut a : Array Vendor := Array.mkEmpty vendorsMap.size
    for (_, v) in vendorsMap do a := a.push v
    return a
  let personsArr : Array Person := Id.run do
    let mut a : Array Person := Array.mkEmpty personsMap.size
    for (_, v) in personsMap do a := a.push v
    return a

  let prodResults := prodTasks.map Task.get
  let mut nProducts : Nat := 0
  let mut productLabels : Std.HashMap Int String := {}
  for (_, lbls, cnt) in prodResults do
    nProducts := nProducts + cnt
    for (nr, lbl) in lbls do
      productLabels := productLabels.insert nr lbl

  let offerChunks := splitLineChunks offerText P
  let offerTasks := offerChunks.map fun (sPos, ePos) =>
    Task.spawn (prio := .default) fun _ =>
      forEachLineInRange offerText sPos ePos
        (init := (Array.replicate P (#[] : Array OfferMV),
                  Array.replicate P (#[] : Array OfferMV), 0, (0 : Int)))
        fun line (byNrB, byProdB, cnt, maxTs) =>
          match parseOfferLine line with
          | some raw =>
            let mv := materializeOffer vendorsMap productLabels raw
            let sidNr := shardIdx mv.nr P
            let sidProd := shardIdx mv.product P
            let byNrB := byNrB.modify sidNr (fun a => a.push mv)
            let byProdB := byProdB.modify sidProd (fun a => a.push mv)
            let maxTs' := if raw.validFromMs > maxTs then raw.validFromMs else maxTs
            (byNrB, byProdB, cnt + 1, maxTs')
          | none => (byNrB, byProdB, cnt, maxTs)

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
            let mv := materializeReview personsMap raw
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

  -- Assemble per-shard payloads and send `ingestBatch` in parallel over TCP to all P workers!
  let mut sendTasks : Array (Task (Except IO.Error WorkerResp)) := Array.mkEmpty P
  for sid in [:P] do
    let fd := conns[sid]!
    let t ← IO.asTask (prio := .dedicated) do
      let mut prodMap : Std.HashMap Int ProductMV := {}
      for (buckets, _, _) in prodResults do
        for p in buckets[sid]! do
          prodMap := prodMap.insert p.nr p

      let mut featPairs : Array (Int × Int) := #[]
      for (buckets, _) in pfpResults do
        for (pnr, feat) in buckets[sid]! do
          if let some p := prodMap[pnr]? then
            prodMap := prodMap.insert pnr { p with features := p.features.push feat }
          -- PosixGin expects `(token, docId)` = `(feat, pnr)`
          featPairs := featPairs.push (feat, pnr)

      let mut typePairs : Array (Int × Int) := #[]
      for (buckets, _) in ptpResults do
        for (pnr, ptype) in buckets[sid]! do
          if let some p := prodMap[pnr]? then
            prodMap := prodMap.insert pnr { p with types := p.types.push ptype }
          -- PosixGin expects `(token, docId)` = `(ptype, pnr)`
          typePairs := typePairs.push (ptype, pnr)

      let mut productsArr : Array ProductMV := Array.mkEmpty prodMap.size
      for (_, p) in prodMap do
        productsArr := productsArr.push p

      let mut offersByNrArr : Array OfferMV := #[]
      let mut offersByProdMap : Std.HashMap Int (Array OfferMV) := {}
      for (byNrB, byProdB, _, _) in offerResults do
        for o in byNrB[sid]! do
          offersByNrArr := offersByNrArr.push o
        for o in byProdB[sid]! do
          let arr := offersByProdMap[o.product]?.getD #[]
          offersByProdMap := offersByProdMap.insert o.product (arr.push o)
      let mut offersByProdArr : Array (Int × Array OfferMV) := Array.mkEmpty offersByProdMap.size
      for (k, v) in offersByProdMap do
        offersByProdArr := offersByProdArr.push (k, v)

      let mut reviewsByNrArr : Array ReviewMV := #[]
      let mut reviewsByPersMap : Std.HashMap Int (Array ReviewMV) := {}
      let mut reviewsByProdMap : Std.HashMap Int (Array ReviewMV) := {}
      for (byNrB, byPersB, byProdB, _) in reviewResults do
        for r in byNrB[sid]! do
          reviewsByNrArr := reviewsByNrArr.push r
        for r in byPersB[sid]! do
          let arr := reviewsByPersMap[r.person]?.getD #[]
          reviewsByPersMap := reviewsByPersMap.insert r.person (arr.push r)
        for r in byProdB[sid]! do
          let arr := reviewsByProdMap[r.product]?.getD #[]
          reviewsByProdMap := reviewsByProdMap.insert r.product (arr.push r)
      let mut reviewsByPersArr : Array (Int × Array ReviewMV) := Array.mkEmpty reviewsByPersMap.size
      for (k, v) in reviewsByPersMap do
        reviewsByPersArr := reviewsByPersArr.push (k, v)
      let mut reviewsByProdArr : Array (Int × Array ReviewMV) := Array.mkEmpty reviewsByProdMap.size
      for (k, v) in reviewsByProdMap do
        reviewsByProdArr := reviewsByProdArr.push (k, v)

      let req := WorkerReq.ingestBatch
        1 initWm producersArr vendorsArr personsArr
        productsArr typePairs featPairs
        offersByNrArr offersByProdArr
        reviewsByNrArr reviewsByPersArr reviewsByProdArr
      rpcCall fd req
    sendTasks := sendTasks.push t

  for t in sendTasks do
    match ← IO.wait t with
    | .ok (.ack _ _ _ _) => pure ()
    | .ok _ => throw (IO.userError "unexpected response to ingestBatch")
    | .error e => throw e

  let t1 ← IO.monoNanosNow
  let ingestMs := (t1 - t0).toFloat / 1000000.0
  let totalRows := nProducers + nVendors + nPersons + nProducts + nPfp + nPtp + nOffers + nReviews

  -- Query stats from all P workers for exact on-disk bytes & B+Tree page count
  let statsResps ← scatterGatherRpc conns .stats
  let mut diskBytes : Nat := 0
  let mut btreePages : Nat := 0
  for r in statsResps do
    match r with
    | .statsResp _ _ _ db pg =>
      diskBytes := diskBytes + db
      btreePages := btreePages + pg
    | _ => throw (IO.userError "unexpected response to stats")

  return {
    vendors := vendorsMap
    productLabels
    ingestRows := totalRows
    ingestMs
    diskBytes
    btreePages
  }

/-! ## Multi-Client Concurrent TCP Client Worker -/

private def runTcpClientLoop (basePort : UInt32) (numShards : Nat) (params : BsbmParams)
    (startIdx : Nat) (deadlineNs : Nat) : IO (Nat × Nat) := do
  let mut conns : Array UInt32 := Array.mkEmpty numShards
  for i in [:numShards] do
    let fd ← connectWithRetry "127.0.0.1" (basePort + UInt32.ofNat i)
    conns := conns.push fd
  let mixLen := exploreMix.size
  let mut idx := startIdx % mixLen
  let mut count : Nat := 0
  let mut checksum : Nat := 0
  try
    while true do
      let now ← IO.monoNanosNow
      if now >= deadlineNs then
        break
      for _ in [:4] do
        let qid := exploreMix[idx]!
        let rows ← execDistQuery conns params qid
        checksum := checksum + rows
        count := count + 1
        idx := idx + 1
        if idx >= mixLen then idx := 0
  finally
    for fd in conns do
      Posix.tcpClose fd
  return (count, checksum)

/-! ## Main Coordinator Entry Point -/

def main (args : List String) : IO UInt32 := do
  let cfg ← match parseCoordArgs args with
    | .ok c => pure c
    | .error err =>
      IO.eprintln s!"dist-coord error: {err}"
      return 1

  let P := cfg.shards

  -- 1. Clean & create <cluster-dir>/shard_0 .. shard_{P-1}
  IO.FS.createDirAll cfg.clusterDir
  let mut shardDirs : Array System.FilePath := Array.mkEmpty P
  for i in [:P] do
    let sDir := cfg.clusterDir / s!"shard_{i}"
    if ← sDir.pathExists then
      IO.FS.removeDirAll sDir
    IO.FS.createDirAll sDir
    shardDirs := shardDirs.push sDir

  -- 2. Spawn P real `dist-worker` OS processes
  let mut children : Array WorkerChild := Array.mkEmpty P
  for i in [:P] do
    let port := cfg.basePort + UInt32.ofNat i
    let child ← spawnWorker cfg.workerBin i P port shardDirs[i]!
    children := children.push child

  -- 3. Connect TCP sockets to all P workers and verify liveness with `ping`
  let mut conns : Array UInt32 := Array.mkEmpty P
  let mut workerPids : Array UInt32 := Array.mkEmpty P
  for i in [:P] do
    let port := cfg.basePort + UInt32.ofNat i
    let fd ← connectWithRetry "127.0.0.1" port
    match ← rpcCall fd .ping with
    | .pong pid _ =>
      conns := conns.push fd
      workerPids := workerPids.push (UInt32.ofNat pid)
    | _ => throw (IO.userError s!"worker {i} failed ping check")

  -- 4. Distributed MV Ingest + Real On-Disk B+Tree/GIN Build
  let ingCtx ← runDistributedIngest cfg.dataDir conns
  let ingestRps :=
    if ingCtx.ingestMs > 0.0 then ingCtx.ingestRows.toFloat / (ingCtx.ingestMs / 1000.0) else 0.0

  -- 5. Single-Client Median Query Latency (Q1..Q12, 2 warmup + `runs` timed)
  let queryList : Array (String × Nat) := #[
    ("Q1", 1), ("Q2", 2), ("Q3", 3), ("Q4", 4), ("Q5", 5),
    ("Q7", 7), ("Q8", 8), ("Q9", 9), ("Q10", 10), ("Q12", 12)
  ]
  let mut qResults : Array (String × Float × Nat) := Array.mkEmpty queryList.size
  let mut preCrashRows : Array (String × Nat × Nat) := Array.mkEmpty queryList.size
  for (qName, qid) in queryList do
    for _ in [:2] do
      let _ ← execDistQuery conns cfg.params qid
    let mut times : Array Float := Array.mkEmpty cfg.runs
    let mut lastRows : Nat := 0
    for _ in [:cfg.runs] do
      let t0 ← IO.monoNanosNow
      let r ← execDistQuery conns cfg.params qid
      let t1 ← IO.monoNanosNow
      lastRows := r
      times := times.push ((t1 - t0).toFloat / 1000000.0)
    let med := medianFloat times
    qResults := qResults.push (qName, med, lastRows)
    preCrashRows := preCrashRows.push (qName, qid, lastRows)

  -- 6. Real SIGKILL Worker Crash & POSIX Recovery Test
  let worker0Pid := workerPids[0]!
  Posix.tcpClose conns[0]!
  let tRec0 ← IO.monoNanosNow
  Posix.kill worker0Pid 9
  if let some c0 := children[0]? then
    let _ ← c0.wait
  IO.sleep 100
  let newChild0 ← spawnWorker cfg.workerBin 0 P cfg.basePort shardDirs[0]!
  children := children.set! 0 newChild0
  let newConn0 ← connectWithRetry "127.0.0.1" cfg.basePort
  conns := conns.set! 0 newConn0
  let recoveredEpoch ← match ← rpcCall newConn0 .stats with
    | .statsResp _ ep _ _ _ => pure ep
    | _ => pure 0
  let mut allRowsMatch := recoveredEpoch == 1
  for (_, qid, expectedRows) in preCrashRows do
    let r ← execDistQuery conns cfg.params qid
    if r != expectedRows then
      allRowsMatch := false
  let tRec1 ← IO.monoNanosNow
  let sigkillRecoveryMs := (tRec1 - tRec0).toFloat / 1000000.0
  let sigkillRecoveryOk := allRowsMatch

  -- 7. Multi-Client Concurrent Query Throughput (QPS)
  let tConc0 ← IO.monoNanosNow
  let deadlineNs := tConc0 + cfg.durationMs * 1000000
  let mut clientTasks : Array (Task (Except IO.Error (Nat × Nat))) := Array.mkEmpty cfg.clients
  for cid in [:cfg.clients] do
    let t ← IO.asTask (prio := .dedicated)
      (runTcpClientLoop cfg.basePort P cfg.params cid deadlineNs)
    clientTasks := clientTasks.push t
  let mut totalQueries : Nat := 0
  let mut totalChecksum : Nat := 0
  for t in clientTasks do
    match ← IO.wait t with
    | .ok (cnt, chk) =>
      totalQueries := totalQueries + cnt
      totalChecksum := totalChecksum + chk
    | .error err =>
      IO.eprintln s!"Client worker error: {err}"
  let tConc1 ← IO.monoNanosNow
  let concElapsedMs := (tConc1 - tConc0).toFloat / 1000000.0
  let concQps := if concElapsedMs > 0.0 then totalQueries.toFloat / (concElapsedMs / 1000.0) else 0.0

  -- 8. Live Streaming CDC Delta Batch (`cdc_offers.tsv`) over TCP
  let cdcPath := cfg.dataDir / "cdc_offers.tsv"
  let (cdcMs, cdcRows, cdcDiskBytes) ←
    if ← cdcPath.pathExists then
      let tCdc0 ← IO.monoNanosNow
      let content ← IO.FS.readFile cdcPath
      let (buckets, nCdc, maxWm) :=
        forEachLineInRange content 0 content.endPos
          (init := (Array.replicate P (#[] : Array OfferMV), 0, (0 : Int)))
          fun line (bs, cnt, wm) =>
            match parseOfferLine line with
            | some raw =>
              let mv := materializeOffer ingCtx.vendors ingCtx.productLabels raw
              let sid := shardIdx mv.nr P
              let wm' := if raw.validFromMs > wm then raw.validFromMs else wm
              (bs.modify sid (fun a => a.push mv), cnt + 1, wm')
            | none => (bs, cnt, wm)
      let mut cdcTasks : Array (Task (Except IO.Error WorkerResp)) := Array.mkEmpty P
      for sid in [:P] do
        let fd := conns[sid]!
        let batch := buckets[sid]!
        let t ← IO.asTask (prio := .dedicated) (rpcCall fd (.cdcOffers 2 maxWm batch))
        cdcTasks := cdcTasks.push t
      let mut totalCdcDisk : Nat := 0
      for t in cdcTasks do
        match ← IO.wait t with
        | .ok (.ack _ _ _ db) => totalCdcDisk := totalCdcDisk + db
        | .ok _ => throw (IO.userError "unexpected response to cdcOffers")
        | .error e => throw e
      let tCdc1 ← IO.monoNanosNow
      pure ((tCdc1 - tCdc0).toFloat / 1000000.0, nCdc, totalCdcDisk)
    else
      pure (0.0, 0, ingCtx.diskBytes)
  let cdcRps := if cdcMs > 0.0 then cdcRows.toFloat / (cdcMs / 1000.0) else 0.0

  -- 9. Clean Shutdown of all P worker OS processes
  for i in [:P] do
    try
      let _ ← rpcCall conns[i]! .shutdown
    catch _ =>
      pure ()
    Posix.tcpClose conns[i]!
  for child in children do
    let _ ← child.wait

  -- Human-readable summary
  IO.println s!"=== dist-coord (shards={P}, workers={P}, clients={cfg.clients}, runs={cfg.runs}) ==="
  IO.println s!"Ingest:     {ingCtx.ingestRows} rows in {fmtFloat4 ingCtx.ingestMs} ms ({fmtFloat4 ingestRps} rows/s), disk={ingCtx.diskBytes} bytes, pages={ingCtx.btreePages}"
  IO.println s!"SIGKILL:    recovery_ok={sigkillRecoveryOk}, recovery_ms={fmtFloat4 sigkillRecoveryMs} ms (pid={worker0Pid}, epoch={recoveredEpoch})"
  IO.println s!"CDC Stream: {cdcRows} rows in {fmtFloat4 cdcMs} ms ({fmtFloat4 cdcRps} rows/s), disk={cdcDiskBytes} bytes"
  IO.println "Queries (median ms / rows):"
  for (qName, med, rows) in qResults do
    IO.println s!"  {qName}: {fmtFloat4 med} ms ({rows} rows)"
  IO.println s!"Concurrent: {totalQueries} queries in {fmtFloat4 concElapsedMs} ms ({fmtFloat4 concQps} QPS, checksum={totalChecksum})"

  -- Machine-parseable RESULT_JSON line
  let mut qJsonParts : Array String := Array.mkEmpty qResults.size
  for (qName, med, rows) in qResults do
    qJsonParts := qJsonParts.push s!"\"{qName}\":\{\"median_ms\":{fmtFloat4 med},\"rows\":{rows}}"
  let qJson := String.intercalate "," qJsonParts.toList
  let recStr := if sigkillRecoveryOk then "true" else "false"
  let resultJson :=
    s!"\{" ++
    s!"\"shards\":{P}," ++
    s!"\"worker_processes\":{P}," ++
    s!"\"ingest_ms\":{fmtFloat4 ingCtx.ingestMs}," ++
    s!"\"ingest_rows\":{ingCtx.ingestRows}," ++
    s!"\"ingest_rows_per_sec\":{fmtFloat4 ingestRps}," ++
    s!"\"disk_bytes\":{ingCtx.diskBytes}," ++
    s!"\"btree_pages\":{ingCtx.btreePages}," ++
    s!"\"cdc_ms\":{fmtFloat4 cdcMs}," ++
    s!"\"cdc_rows\":{cdcRows}," ++
    s!"\"cdc_rows_per_sec\":{fmtFloat4 cdcRps}," ++
    s!"\"cdc_disk_bytes\":{cdcDiskBytes}," ++
    s!"\"sigkill_recovery_ok\":{recStr}," ++
    s!"\"sigkill_recovery_ms\":{fmtFloat4 sigkillRecoveryMs}," ++
    s!"\"queries\":\{{qJson}}," ++
    s!"\"concurrent\":\{\"clients\":{cfg.clients},\"total_queries\":{totalQueries},\"elapsed_ms\":{fmtFloat4 concElapsedMs},\"qps\":{fmtFloat4 concQps}}" ++
    s!"}"
  IO.println s!"RESULT_JSON:{resultJson}"
  return 0
