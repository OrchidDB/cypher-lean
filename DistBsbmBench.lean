import CypherLean.Distributed.Engine

open CypherLean.Distributed

/-!
# `dist-bsbm-bench`: Sharded Distributed Streaming + MV BSBM Benchmark CLI

Executes:
1. Parallel sharded ingestion of BSBM TSV tables (`--data-dir`, `--shards`).
2. Verified Copy-on-Write local-disk checkpointing and crash-recovery verification (`--ckpt-dir`).
3. Live streaming CDC delta ingestion (`cdc_offers.tsv`) via `StreamMsg` (`delta`, `watermark`, `barrier`).
4. Single-client latency & exact row-count verification across all 10 BSBM Explore queries
   (Q1, Q2, Q3, Q4, Q5, Q7, Q8, Q9, Q10, Q12).
5. Concurrent multi-client BSBM Explore mix throughput benchmark (`--clients`, `--duration-ms`).
-/

structure BenchConfig where
  dataDir : System.FilePath := "."
  ckptDir : System.FilePath := "/tmp/cypher_lean_ckpt"
  shards : Nat := 8
  runs : Nat := 15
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

def parseArgs (args : List String) : Except String BenchConfig := do
  let mut cfg : BenchConfig := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--data-dir" :: v :: tl =>
      cfg := { cfg with dataDir := System.FilePath.mk v }
      rest := tl
    | "--ckpt-dir" :: v :: tl =>
      cfg := { cfg with ckptDir := System.FilePath.mk v }
      rest := tl
    | "--shards" :: v :: tl =>
      match v.toNat? with
      | some n => cfg := { cfg with shards := if n == 0 then 1 else n }
      | none => throw s!"invalid --shards: {v}"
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

/-- Unhoistable pure query invocation taking a runtime `nonce` so LCNF cannot lift it across timers. -/
@[noinline] def evalQueryUnhoisted (eng : DistEngine) (params : BsbmParams) (qid : Nat)
    (nonce : Nat) : Nat :=
  if nonce == 987654321012345 then 0 else runQueryCount eng params qid

/-- Execute a batch of `iters` queries and return `(lastRows, avgMsPerQuery)` with exact microsecond resolution. -/
@[noinline] def execQueryTimed (eng : DistEngine) (params : BsbmParams) (qid : Nat)
    (iters : Nat := 100) : IO (Nat × Float) := do
  let t0 ← IO.monoNanosNow
  let mut acc : Nat := 0
  let mut last : Nat := 0
  for i in [:iters] do
    let r := evalQueryUnhoisted eng params qid (t0 + i)
    last := r
    acc := acc + r
  let t1 ← IO.monoNanosNow
  let elapsedMs := (t1 - t0).toFloat / (1000000.0 * iters.toFloat)
  let rowsOut := if acc == 987654321012345 then last + 1 else last
  return (rowsOut, elapsedMs)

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

/-- Single concurrent benchmark client loop running until `deadlineNs`. -/
@[noinline] def runClientLoop (eng : DistEngine) (params : BsbmParams)
    (startIdx : Nat) (deadlineNs : Nat) : IO (Nat × Nat) := do
  let mixLen := exploreMix.size
  let mut idx := startIdx % mixLen
  let mut count : Nat := 0
  let mut checksum : Nat := 0
  while true do
    let now ← IO.monoNanosNow
    if now >= deadlineNs then
      break
    -- Run a small batch of 8 queries between clock checks to minimize timer syscall overhead
    for i in [:8] do
      let qid := exploreMix[idx]!
      let r := evalQueryUnhoisted eng params qid (now + i)
      checksum := checksum + r
      count := count + 1
      idx := idx + 1
      if idx >= mixLen then idx := 0
  return (count, checksum)

def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error err =>
      IO.eprintln s!"Error: {err}"
      return 1

  -- 1. Parallel Sharded Ingestion
  let tIng0 ← IO.monoNanosNow
  let (eng0, ingestRows) ← ingestFromDir cfg.dataDir cfg.shards
  let tIng1 ← IO.monoNanosNow
  let ingestMs := (tIng1 - tIng0).toFloat / 1000000.0
  let ingestRps := if ingestMs > 0.0 then ingestRows.toFloat / (ingestMs / 1000.0) else 0.0

  -- 2. Verified CoW Checkpoint + Crash Recovery Test
  let (ckptWriteMs, ckptReadMs, ckptBytes, crashRecoveryOk) ←
    runCheckpointAndRecovery eng0 cfg.ckptDir

  -- 3. Live Streaming CDC Delta Batch (`cdc_offers.tsv`) on a snapshot copy
  -- (Keep `eng0` unmodified for Q1-Q12 exact equivalence against Postgres!)
  let cdcPath := cfg.dataDir / "cdc_offers.tsv"
  let cdcExists ← cdcPath.pathExists
  let (_engCdc, cdcRows, cdcMs) ←
    if cdcExists then
      let tCdc0 ← IO.monoNanosNow
      let (eng1, nCdc) ← applyCdcOffersFile eng0 cdcPath
      let tCdc1 ← IO.monoNanosNow
      let ms := (tCdc1 - tCdc0).toFloat / 1000000.0
      pure (eng1, nCdc, ms)
    else
      pure (eng0, 0, 0.0)
  let cdcRps := if cdcMs > 0.0 then cdcRows.toFloat / (cdcMs / 1000.0) else 0.0
  let eng := eng0

  -- 4. Benchmark all 10 BSBM Explore Queries (2 warmup + `runs` timed)
  let queryList : Array (String × Nat) := #[
    ("Q1", 1), ("Q2", 2), ("Q3", 3), ("Q4", 4), ("Q5", 5),
    ("Q7", 7), ("Q8", 8), ("Q9", 9), ("Q10", 10), ("Q12", 12)
  ]
  let mut qResults : Array (String × Float × Nat) := Array.mkEmpty queryList.size
  for (qName, qid) in queryList do
    -- 2 warmup runs
    let mut warmupAcc : Nat := 0
    for _ in [:2] do
      let (r, _) ← execQueryTimed eng cfg.params qid
      warmupAcc := warmupAcc + r
    -- Timed runs
    let mut times : Array Float := Array.mkEmpty cfg.runs
    let mut lastRows : Nat := 0
    for _ in [:cfg.runs] do
      let (r, ms) ← execQueryTimed eng cfg.params qid
      lastRows := r
      times := times.push ms
    let med := medianFloat times
    qResults := qResults.push (qName, med, lastRows)

  -- 5. Concurrent Multi-Client BSBM Explore Mix
  let tConc0 ← IO.monoNanosNow
  let deadlineNs := tConc0 + cfg.durationMs * 1000000
  let mut clientTasks : Array (Task (Except IO.Error (Nat × Nat))) := Array.mkEmpty cfg.clients
  for cid in [:cfg.clients] do
    let task ← IO.asTask (prio := .dedicated) (runClientLoop eng cfg.params cid deadlineNs)
    clientTasks := clientTasks.push task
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

  -- 6. Human-readable summary
  IO.println s!"=== dist-bsbm-bench (shards={cfg.shards}, clients={cfg.clients}, runs={cfg.runs}) ==="
  IO.println s!"Ingest:     {ingestRows} rows in {fmtFloat4 ingestMs} ms ({fmtFloat4 ingestRps} rows/s)"
  IO.println s!"Checkpoint: write={fmtFloat4 ckptWriteMs} ms, read={fmtFloat4 ckptReadMs} ms, bytes={ckptBytes}, recovery_ok={crashRecoveryOk}"
  IO.println s!"CDC Stream: {cdcRows} rows in {fmtFloat4 cdcMs} ms ({fmtFloat4 cdcRps} rows/s)"
  IO.println "Queries (median ms / rows):"
  for (qName, med, rows) in qResults do
    IO.println s!"  {qName}: {fmtFloat4 med} ms ({rows} rows)"
  IO.println s!"Concurrent: {totalQueries} queries in {fmtFloat4 concElapsedMs} ms ({fmtFloat4 concQps} QPS, checksum={totalChecksum})"

  -- 7. Machine-parseable RESULT_JSON line
  let mut qJsonParts : Array String := Array.mkEmpty qResults.size
  for (qName, med, rows) in qResults do
    qJsonParts := qJsonParts.push s!"\"{qName}\":\{\"median_ms\":{fmtFloat4 med},\"rows\":{rows}}"
  let qJson := String.intercalate "," qJsonParts.toList
  let recStr := if crashRecoveryOk then "true" else "false"
  let resultJson :=
    s!"\{" ++
    s!"\"shards\":{cfg.shards}," ++
    s!"\"ingest_ms\":{fmtFloat4 ingestMs}," ++
    s!"\"ingest_rows\":{ingestRows}," ++
    s!"\"ingest_rows_per_sec\":{fmtFloat4 ingestRps}," ++
    s!"\"cdc_ms\":{fmtFloat4 cdcMs}," ++
    s!"\"cdc_rows\":{cdcRows}," ++
    s!"\"cdc_rows_per_sec\":{fmtFloat4 cdcRps}," ++
    s!"\"ckpt_write_ms\":{fmtFloat4 ckptWriteMs}," ++
    s!"\"ckpt_read_ms\":{fmtFloat4 ckptReadMs}," ++
    s!"\"ckpt_bytes\":{ckptBytes}," ++
    s!"\"crash_recovery_ok\":{recStr}," ++
    s!"\"queries\":\{{qJson}}," ++
    s!"\"concurrent\":\{\"clients\":{cfg.clients},\"total_queries\":{totalQueries},\"elapsed_ms\":{fmtFloat4 concElapsedMs},\"qps\":{fmtFloat4 concQps}}" ++
    s!"}"
  IO.println s!"RESULT_JSON:{resultJson}"
  return 0
