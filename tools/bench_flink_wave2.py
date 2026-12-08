#!/usr/bin/env python3
"""Live Apache Flink 2.2.1 benchmark for Wave 2 streaming optimizations:
BOTH Mini-Batch AND Non-Mini-Batch passes!

  [Mini-Batch]
    1. Salted GROUP BY + Mini-Batch Co-Optimization (`stream.skew-salted-minibatch`)
  [Non-Mini-Batch — `table.exec.mini-batch.enabled = false`]
    2. Streaming Join State-Width Pruning + Filter Pushdown (`stream.join-state-prune`)
    3. Regular Stream Join -> Watermark-Bounded Interval Join (`stream.interval-join-convert`)
    4. Retraction-Free Keep-First Deduplication (`stream.dedup-append-fast`)

All rewritten SQL & mini-batch SET configs are emitted directly by `cypher-lean --flink-skew-plan`.
"""

from __future__ import annotations

import csv
import json
import shutil
import subprocess
import sys
import time
import urllib.request
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import sexp  # noqa: E402

WORK_DIR = ROOT / "bench" / "flink" / "work" / "wave2_bench"
CONTAINER_DIR = "/work/wave2_bench"
FLINK_REST = "http://127.0.0.1:18081"
JM_CONTAINER = "flink-plan-bench-jobmanager-1"
BIN = ROOT / ".lake" / "build" / "bin" / "cypher-lean"


def flink_get(path: str) -> Any:
    with urllib.request.urlopen(f"{FLINK_REST}{path}", timeout=10) as resp:
        return json.loads(resp.read().decode("utf-8"))


def emit_plan(req: dict[str, Any]) -> dict[str, Any]:
    proc = subprocess.run(
        [str(BIN), "--flink-skew-plan"],
        input=sexp.dumps(req),
        capture_output=True,
        text=True,
        check=True,
    )
    return sexp.loads(proc.stdout)


def generate_data() -> None:
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    print(f"Generating Wave 2 datasets in {WORK_DIR}...")

    # 1. Skewed events (1.5M rows) for mini-batch salted GROUP BY & keep-first dedup
    with open(WORK_DIR / "events.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["id", "event_type", "user_id"])
        for i in range(1, 1_500_001):
            if i <= 1_125_000:
                et = "page_view"
            elif i <= 1_350_000:
                et = "click"
            elif i <= 1_485_000:
                et = f"custom_{(i * 31) % 2000}"
            else:
                et = ""
            w.writerow([i, et, 1 + (i % 50000)])

    # 2. Wide orders (400k rows, 20% paid, 200-byte payload) + wide tenants (10k rows)
    pad_o = "x" * 180
    pad_t = "y" * 180
    with open(WORK_DIR / "orders_wide.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["id", "tenant_id", "status", "payload"])
        for i in range(1, 400_001):
            status = "paid" if (i % 5 == 0) else "draft"
            w.writerow([i, 1 + (i % 10000), status, pad_o])

    with open(WORK_DIR / "tenants_wide.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["id", "name", "profile_json"])
        for i in range(1, 10_001):
            w.writerow([i, f"tenant_{i}", pad_t])

    # 3. Timestamped clicks & impressions (250k each, no header row so WATERMARK sees no NULL ts!)
    with open(WORK_DIR / "impressions.csv", "w", newline="") as f:
        w = csv.writer(f)
        for i in range(1, 250_001):
            sec = i % 3600
            mm, ss = divmod(sec, 60)
            w.writerow([i, 1 + (i % 50000), f"2026-01-01 00:{mm:02d}:{ss:02d}"])

    with open(WORK_DIR / "clicks.csv", "w", newline="") as f:
        w = csv.writer(f)
        for i in range(1, 250_001):
            sec = (i + 30) % 3600
            mm, ss = divmod(sec, 60)
            w.writerow([i, 1 + (i % 50000), f"2026-01-01 00:{mm:02d}:{ss:02d}"])


def run_job(name: str, ddl_and_sets: str, select_sql: str, sink_ddl: str) -> dict[str, Any]:
    before_jobs = {j["id"] for j in flink_get("/jobs")["jobs"]}
    script = (
        ddl_and_sets
        + f"\nSET 'pipeline.name' = '{name}';\n"
        + sink_ddl
        + f"\nINSERT INTO sink_out\n{select_sql};\n"
    )
    (WORK_DIR / "job.sql").write_text(script, encoding="utf-8")

    t0 = time.perf_counter()
    proc = subprocess.run(
        ["docker", "exec", JM_CONTAINER, "/opt/flink/bin/sql-client.sh", "-f", f"{CONTAINER_DIR}/job.sql"],
        capture_output=True,
        text=True,
    )
    wall_ms = (time.perf_counter() - t0) * 1000.0
    if proc.returncode != 0:
        raise RuntimeError(f"Flink job {name} failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")

    after_jobs = flink_get("/jobs")["jobs"]
    new_jobs = [j for j in after_jobs if j["id"] not in before_jobs]
    if not new_jobs:
        return {"duration_ms": int(wall_ms), "vertices": []}

    jid = new_jobs[0]["id"]
    detail = flink_get(f"/jobs/{jid}")
    verts = []
    for v in detail.get("vertices", []):
        vname = v["name"]
        if any(k in vname for k in ("Join", "Aggregate", "Deduplicate", "Rank", "IntervalJoin")):
            vdet = flink_get(f"/jobs/{jid}/vertices/{v['id']}")
            subs = [st["metrics"]["read-records"] for st in vdet.get("subtasks", [])]
            if subs and sum(subs) > 0:
                verts.append((vname[:65], subs))
    return {"duration_ms": detail.get("duration", int(wall_ms)), "vertices": verts}


def base_ddl(extra_sets: list[str]) -> str:
    sets = [
        "SET 'execution.runtime-mode' = 'streaming';",
        "SET 'parallelism.default' = '4';",
        "SET 'table.dml-sync' = 'true';",
        "SET 'restart-strategy.type' = 'none';",
    ] + extra_sets
    return "\n".join(sets) + f"""
CREATE TABLE events (
  id BIGINT,
  event_type STRING,
  user_id BIGINT,
  proc_time AS PROCTIME()
) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/events.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE orders_wide (
  id BIGINT,
  tenant_id BIGINT,
  status STRING,
  payload STRING
) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/orders_wide.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE tenants_wide (
  id BIGINT,
  name STRING,
  profile_json STRING
) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/tenants_wide.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE impressions (
  id BIGINT,
  user_id BIGINT,
  ts TIMESTAMP(3),
  WATERMARK FOR ts AS ts - INTERVAL '5' SECOND
) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/impressions.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE clicks (
  id BIGINT,
  user_id BIGINT,
  ts TIMESTAMP(3),
  WATERMARK FOR ts AS ts - INTERVAL '5' SECOND
) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/clicks.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
"""


def main() -> int:
    try:
        generate_data()

        # Gather skew stats for events
        stats_path = WORK_DIR / "stats.sexp"
        subprocess.run(
            [
                sys.executable,
                str(ROOT / "tools" / "gather_skew_stats.py"),
                "--csv", f"events={WORK_DIR / 'events.csv'}",
                "--format", "sexpr",
                "--out", str(stats_path),
            ],
            check=True,
        )
        stats_obj = sexp.loads(stats_path.read_text(encoding="utf-8"))

        # Emit plans from cypher-lean --flink-skew-plan
        p_mb = emit_plan({
            "statistics": stats_obj,
            "mode": "salted_agg",
            "table": "events",
            "column": "event_type",
            "saltColumn": "id",
            "buckets": 4,
        })
        p_prune = emit_plan({
            "statistics": stats_obj,
            "mode": "join_state_prune",
            "table": "orders_wide",
            "column": "tenant_id",
            "rightTable": "tenants_wide",
            "rightKey": "id",
            "leftCols": ["id", "tenant_id"],
            "rightCols": ["id", "name"],
            "selectCols": "l.id, r.name",
            "leftFilter": "status = 'paid'",
        })
        p_interval = emit_plan({
            "statistics": stats_obj,
            "mode": "interval_join",
            "table": "clicks",
            "column": "user_id",
            "rightTable": "impressions",
            "rightKey": "user_id",
            "leftTs": "ts",
            "rightTs": "ts",
            "loInterval": "'5' MINUTE",
            "hiInterval": "'5' MINUTE",
            "selectCols": "l.id, r.id AS imp_id",
        })
        p_dedup = emit_plan({
            "statistics": stats_obj,
            "mode": "keep_first_dedup",
            "table": "events",
            "column": "user_id",
            "orderColumn": "proc_time",
            "selectCols": "user_id, event_type",
        })

        no_mb = ["SET 'table.exec.mini-batch.enabled' = 'false';"]
        mb_sets = list(p_mb["miniBatchSets"])

        print("\n=== Live Apache Flink 2.2.1 Wave 2 Benchmarks (Mini-Batch + Non-Mini-Batch, p=4) ===\n")
        summary = []

        # 1. [MINI-BATCH] Salted GROUP BY + Mini-Batch Co-Optimization
        rb = run_job(
            "w2_mb_before",
            base_ddl(no_mb + ["SET 'table.optimizer.agg-phase-strategy' = 'ONE_PHASE';"]),
            "SELECT event_type, COUNT(*) AS cnt FROM events GROUP BY event_type",
            "CREATE TABLE sink_out (event_type STRING, cnt BIGINT) WITH ('connector' = 'blackhole');",
        )
        ra = run_job(
            "w2_mb_after",
            base_ddl(mb_sets),
            p_mb["sql"],
            "CREATE TABLE sink_out (event_type STRING, cnt BIGINT) WITH ('connector' = 'blackhole');",
        )
        summary.append(("[Mini-Batch] Salted GROUP BY + Mini-Batch", rb, ra))

        # 2. [NON-MINI-BATCH] Join State-Width Pruning + Early Filter Pushdown
        rb = run_job(
            "w2_prune_before",
            base_ddl(no_mb),
            "SELECT l.id, r.name FROM orders_wide l JOIN tenants_wide r ON l.tenant_id = r.id WHERE l.status = 'paid'",
            "CREATE TABLE sink_out (id BIGINT, name STRING) WITH ('connector' = 'blackhole');",
        )
        ra = run_job(
            "w2_prune_after",
            base_ddl(no_mb),
            p_prune["sql"],
            "CREATE TABLE sink_out (id BIGINT, name STRING) WITH ('connector' = 'blackhole');",
        )
        summary.append(("[Non-Mini-Batch] Join State-Width Pruning", rb, ra))

        # 3. [NON-MINI-BATCH] Regular Join -> Watermark-Bounded Interval Join
        rb = run_job(
            "w2_int_before",
            base_ddl(no_mb),
            "SELECT l.id, r.id AS imp_id FROM clicks l JOIN impressions r ON l.user_id = r.user_id",
            "CREATE TABLE sink_out (id BIGINT, imp_id BIGINT) WITH ('connector' = 'blackhole');",
        )
        ra = run_job(
            "w2_int_after",
            base_ddl(no_mb),
            p_interval["sql"],
            "CREATE TABLE sink_out (id BIGINT, imp_id BIGINT) WITH ('connector' = 'blackhole');",
        )
        summary.append(("[Non-Mini-Batch] Regular -> Interval Join", rb, ra))

        # 4. [NON-MINI-BATCH] Retraction-Free Keep-First Deduplication
        rb = run_job(
            "w2_dedup_before",
            base_ddl(no_mb + ["SET 'table.optimizer.agg-phase-strategy' = 'ONE_PHASE';"]),
            "SELECT user_id, MIN(event_type) AS event_type FROM events GROUP BY user_id",
            "CREATE TABLE sink_out (user_id BIGINT, event_type STRING) WITH ('connector' = 'blackhole');",
        )
        ra = run_job(
            "w2_dedup_after",
            base_ddl(no_mb),
            p_dedup["sql"],
            "CREATE TABLE sink_out (user_id BIGINT, event_type STRING) WITH ('connector' = 'blackhole');",
        )
        summary.append(("[Non-Mini-Batch] Append-Only Keep-First Dedup", rb, ra))

        for title, b, a in summary:
            delta = a["duration_ms"] - b["duration_ms"]
            sp = b["duration_ms"] / a["duration_ms"] if a["duration_ms"] > 0 else 1.0
            print(f"### {title}")
            print(f"  BEFORE: {b['duration_ms']} ms")
            for vn, subs in b["vertices"]:
                print(f"    subtasks [{vn}]: {subs}")
            print(f"  AFTER:  {a['duration_ms']} ms  (delta={delta:+d} ms, {sp:.2f}x)")
            for vn, subs in a["vertices"]:
                print(f"    subtasks [{vn}]: {subs}")
            print()

        print("=== Live Flink 2.2.1 Wave 2 Summary (parallelism=4) ===")
        for title, b, a in summary:
            delta = a["duration_ms"] - b["duration_ms"]
            sp = b["duration_ms"] / a["duration_ms"] if a["duration_ms"] > 0 else 1.0
            print(f"  {title:<46} | {b['duration_ms']:>6} ms -> {a['duration_ms']:>6} ms ({delta:+d} ms, {sp:.2f}x)")
    finally:
        if WORK_DIR.exists():
            shutil.rmtree(WORK_DIR)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
