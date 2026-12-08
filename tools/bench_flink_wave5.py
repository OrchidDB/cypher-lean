#!/usr/bin/env python3
"""Live Apache Flink 2.2.1 benchmark for Wave 5 (Windowing, Anti-Join, Set-Op & OR-Join):

  1. Window TVF Pane Sharing: legacy HOP vs. Window TVF HOP (`stream.window-tvf-pane-share`)
  2. Correlated NOT EXISTS -> Keyed Zero-Count LEFT JOIN (`stream.anti-join-zero-count`)
  3. UNION DISTINCT -> Keep-First Deduplicate (`stream.union-distinct-dedup`)
  4. OR-Predicate Join -> Parallel UNION ALL Equi-Joins (`stream.or-join-to-union`)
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

WORK_DIR = ROOT / "bench" / "flink" / "work" / "wave5_bench"
CONTAINER_DIR = "/work/wave5_bench"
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
    print(f"Generating Wave 5 datasets in {WORK_DIR}...")

    # 1. Monotonic timestamped events (300k rows over 1 hour, no header for WATERMARK safety)
    with open(WORK_DIR / "events_ts.csv", "w", newline="") as f:
        w = csv.writer(f)
        for i in range(300_000):
            sec = (i * 3600) // 300_000
            mm, ss = divmod(sec, 60)
            w.writerow([i + 1, 1 + (i % 100), f"2026-01-01 00:{mm:02d}:{ss:02d}"])

    # 2. Parents (10k) & children (300k) for NOT EXISTS
    with open(WORK_DIR / "tenants.csv", "w", newline="") as f:
        w = csv.writer(f)
        for i in range(1, 10_001):
            w.writerow([i, f"tenant_{i}"])
    with open(WORK_DIR / "orders.csv", "w", newline="") as f:
        w = csv.writer(f)
        for i in range(1, 300_001):
            w.writerow([i, 1 + (i % 8000)])  # 2000 tenants have 0 orders

    # 3. Stream A & B (250k each, 50% overlap, wide payload) for UNION DISTINCT vs Dedup
    pad = "p" * 120
    with open(WORK_DIR / "stream_a.csv", "w", newline="") as f:
        w = csv.writer(f)
        for i in range(1, 250_001):
            w.writerow([i, pad])
    with open(WORK_DIR / "stream_b.csv", "w", newline="") as f:
        w = csv.writer(f)
        for i in range(125_001, 375_001):
            w.writerow([i, pad])

    # 4. OR-join tables (4,000 x 4,000 = 16M probes for O(N^2) nested-loop vs 8k for hash equi-join!)
    with open(WORK_DIR / "left_or.csv", "w", newline="") as f:
        w = csv.writer(f)
        for i in range(1, 4_001):
            w.writerow([i, i, 100_000 + i])
    with open(WORK_DIR / "right_or.csv", "w", newline="") as f:
        w = csv.writer(f)
        for i in range(1, 4_001):
            w.writerow([i, 200_000 + i, 100_000 + i])


def base_ddl() -> str:
    return f"""
SET 'execution.runtime-mode' = 'streaming';
SET 'parallelism.default' = '4';
SET 'table.dml-sync' = 'true';
SET 'restart-strategy.type' = 'none';
CREATE TABLE events_ts (
  id BIGINT, tenant_id BIGINT, ts TIMESTAMP(3),
  WATERMARK FOR ts AS ts - INTERVAL '5' SECOND
) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/events_ts.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE tenants (id BIGINT, name STRING) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/tenants.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE orders (id BIGINT, tenant_id BIGINT) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/orders.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE stream_a (id BIGINT, payload STRING, proc_time AS PROCTIME()) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/stream_a.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE stream_b (id BIGINT, payload STRING, proc_time AS PROCTIME()) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/stream_b.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE left_or (id BIGINT, k1 BIGINT, k2 BIGINT) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/left_or.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE right_or (id BIGINT, k1 BIGINT, k2 BIGINT) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/right_or.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
"""


def run_job(name: str, sink_ddl: str, select_sql: str) -> int:
    before_jobs = {j["id"] for j in flink_get("/jobs")["jobs"]}
    script = base_ddl() + f"\nSET 'pipeline.name' = '{name}';\n" + sink_ddl + f"\nINSERT INTO sink_out\n{select_sql};\n"
    (WORK_DIR / "job.sql").write_text(script, encoding="utf-8")
    t0 = time.perf_counter()
    proc = subprocess.run(
        ["docker", "exec", JM_CONTAINER, "/opt/flink/bin/sql-client.sh", "-f", f"{CONTAINER_DIR}/job.sql"],
        capture_output=True,
        text=True,
    )
    wall_ms = int((time.perf_counter() - t0) * 1000.0)
    if proc.returncode != 0:
        raise RuntimeError(f"Flink job {name} failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
    after_jobs = flink_get("/jobs")["jobs"]
    new_jobs = [j for j in after_jobs if j["id"] not in before_jobs]
    if not new_jobs:
        return wall_ms
    return flink_get(f"/jobs/{new_jobs[0]['id']}").get("duration", wall_ms)


def main() -> int:
    try:
        generate_data()
        stats_obj = {"tables": []}

        p_hop = emit_plan({
            "statistics": stats_obj,
            "mode": "window_tvf_hop",
            "table": "events_ts",
            "column": "tenant_id",
            "tsColumn": "ts",
            "slideInterval": "'10' SECOND",
            "sizeInterval": "'10' MINUTE",
        })
        p_notex = emit_plan({
            "statistics": stats_obj,
            "mode": "not_exists_zero_count",
            "table": "tenants",
            "column": "id",
            "childTable": "orders",
            "childKey": "tenant_id",
            "selectCols": "p.id, p.name",
        })
        p_union = emit_plan({
            "statistics": stats_obj,
            "mode": "union_distinct_dedup",
            "table": "stream_a",
            "column": "id",
            "tableB": "stream_b",
            "orderColumn": "proc_time",
            "selectCols": "id, payload",
        })
        p_orjoin = emit_plan({
            "statistics": stats_obj,
            "mode": "or_join_split",
            "table": "left_or",
            "column": "k1",
            "rightTable": "right_or",
            "k1R": "k1",
            "k2L": "k2",
            "k2R": "k2",
            "selectCols": "l.id, r.id AS rid",
        })

        print("\n=== Live Apache Flink 2.2.1 Wave 5 Benchmarks (p=4) ===\n")
        summary = []

        # 1. Window TVF Pane Sharing
        s_hop = "CREATE TABLE sink_out (tenant_id BIGINT, ws TIMESTAMP(3), we TIMESTAMP(3), cnt BIGINT) WITH ('connector' = 'blackhole');"
        b1 = run_job(
            "w5_hop_before", s_hop,
            "SELECT tenant_id, HOP_START(ts, INTERVAL '10' SECOND, INTERVAL '10' MINUTE), HOP_END(ts, INTERVAL '10' SECOND, INTERVAL '10' MINUTE), COUNT(*) FROM events_ts GROUP BY tenant_id, HOP(ts, INTERVAL '10' SECOND, INTERVAL '10' MINUTE)",
        )
        a1 = run_job("w5_hop_after", s_hop, p_hop["sql"])
        summary.append(("1. Window TVF Pane Sharing (legacy HOP -> TVF HOP)", b1, a1))

        # 2. NOT EXISTS -> Keyed Zero-Count LEFT JOIN
        s_ne = "CREATE TABLE sink_out (id BIGINT, name STRING) WITH ('connector' = 'blackhole');"
        b2 = run_job(
            "w5_ne_before", s_ne,
            "SELECT p.id, p.name FROM tenants p WHERE NOT EXISTS (SELECT 1 FROM orders c WHERE c.tenant_id = p.id)",
        )
        a2 = run_job("w5_ne_after", s_ne, p_notex["sql"])
        summary.append(("2. NOT EXISTS -> Keyed Zero-Count LEFT JOIN", b2, a2))

        # 3. UNION DISTINCT -> Keep-First Deduplicate
        s_un = "CREATE TABLE sink_out (id BIGINT, payload STRING) WITH ('connector' = 'blackhole');"
        b3 = run_job(
            "w5_un_before", s_un,
            "SELECT id, payload FROM stream_a UNION SELECT id, payload FROM stream_b",
        )
        a3 = run_job("w5_un_after", s_un, p_union["sql"])
        summary.append(("3. UNION DISTINCT -> Keep-First Deduplicate", b3, a3))

        # 4. OR-Join -> Parallel UNION ALL Equi-Joins
        s_or = "CREATE TABLE sink_out (id BIGINT, rid BIGINT) WITH ('connector' = 'blackhole');"
        b4 = run_job(
            "w5_or_before", s_or,
            "SELECT l.id, r.id AS rid FROM left_or l JOIN right_or r ON l.k1 = r.k1 OR l.k2 = r.k2",
        )
        a4 = run_job("w5_or_after", s_or, p_orjoin["sql"])
        summary.append(("4. OR-Join -> Parallel UNION ALL Equi-Joins", b4, a4))

        print("=== Live Flink 2.2.1 Wave 5 Summary (parallelism=4) ===")
        for title, bms, ams in summary:
            delta = ams - bms
            sp = bms / ams if ams > 0 else 1.0
            print(f"  {title:<52} | {bms:>6} ms -> {ams:>6} ms ({delta:+d} ms, {sp:.2f}x)")
    finally:
        if WORK_DIR.exists():
            shutil.rmtree(WORK_DIR)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
