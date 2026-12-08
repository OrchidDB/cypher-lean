#!/usr/bin/env python3
"""Live Apache Flink 2.2.1 benchmark for cypher-lean skew statistics + skew-aware rewrites.

Uses the running Flink 2.2.1 cluster (`flink-plan-bench-jobmanager-1`, REST at :18081)
with `parallelism.default = 4` (leaving existing jobs untouched).

Steps:
  1. Generates skewed CSV datasets in `bench/flink/work/skew_bench/` (mounted at `/work/skew_bench/`).
  2. Runs `tools/gather_skew_stats.py --csv ...` to gather real skew statistics.
  3. Rewrites SQL queries via `cypher-lean --pg-opt` with `(skewRewrite true)`.
  4. Submits BEFORE and AFTER SQL jobs to Flink 2.2.1 (`sql-client.sh`), queries Flink's REST API
     for exact job duration (ms) and per-subtask record distribution, and cleans up temp files.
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

WORK_DIR = ROOT / "bench" / "flink" / "work" / "skew_bench"
CONTAINER_DIR = "/work/skew_bench"
FLINK_REST = "http://127.0.0.1:18081"
JM_CONTAINER = "flink-plan-bench-jobmanager-1"
BIN = ROOT / ".lake" / "build" / "bin" / "cypher-lean"


def flink_get(path: str) -> Any:
    with urllib.request.urlopen(f"{FLINK_REST}{path}", timeout=10) as resp:
        return json.loads(resp.read().decode("utf-8"))


def generate_csvs(n_orders: int = 1_000_000, n_events: int = 1_500_000) -> None:
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    print(f"Generating skewed CSVs ({n_orders:,} orders, {n_events:,} events) in {WORK_DIR}...")

    with open(WORK_DIR / "tenants.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["id", "name"])
        for i in range(1, 10001):
            w.writerow([i, f"tenant_{i}"])

    with open(WORK_DIR / "coupons.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["id", "code"])
        for i in range(1, 5001):
            w.writerow([i, f"PROMO_{i}"])

    # Orders: 60% tenant_id=1, 10% tenant_id=2, 30% across 3..10000; 90% coupon_id NULL
    with open(WORK_DIR / "orders.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["id", "tenant_id", "coupon_id", "amount"])
        p1 = int(n_orders * 0.60)
        p2 = int(n_orders * 0.70)
        for i in range(1, n_orders + 1):
            if i <= p1:
                tid = 1
            elif i <= p2:
                tid = 2
            else:
                tid = 3 + ((i * 7919) % 9998)
            cid = (1 + ((i // 10) % 5000)) if (i % 10 == 0) else ""
            w.writerow([i, tid, cid, 10 + (i % 500)])

    # Events: 75% 'page_view', 15% 'click', 9% across 2000 cold types, 1% NULL
    with open(WORK_DIR / "events.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["id", "event_type", "user_id"])
        e1 = int(n_events * 0.75)
        e2 = int(n_events * 0.90)
        e3 = int(n_events * 0.99)
        for i in range(1, n_events + 1):
            if i <= e1:
                et = "page_view"
            elif i <= e2:
                et = "click"
            elif i <= e3:
                et = f"custom_{(i * 31) % 2000}"
            else:
                et = ""
            w.writerow([i, et, 1 + (i % 50000)])


def mapping_doc() -> dict[str, Any]:
    return {
        "tables": [
            {
                "name": "tenants",
                "columns": [
                    {"name": "id", "type": "int64", "nullable": False},
                    {"name": "name", "type": "text", "nullable": False},
                ],
                "primaryKey": ["id"],
            },
            {
                "name": "coupons",
                "columns": [
                    {"name": "id", "type": "int64", "nullable": False},
                    {"name": "code", "type": "text", "nullable": False},
                ],
                "primaryKey": ["id"],
            },
            {
                "name": "orders",
                "columns": [
                    {"name": "id", "type": "int64", "nullable": False},
                    {"name": "tenant_id", "type": "int64", "nullable": True},
                    {"name": "coupon_id", "type": "int64", "nullable": True},
                    {"name": "amount", "type": "int64", "nullable": False},
                ],
                "primaryKey": ["id"],
            },
            {
                "name": "events",
                "columns": [
                    {"name": "id", "type": "int64", "nullable": False},
                    {"name": "event_type", "type": "text", "nullable": True},
                    {"name": "user_id", "type": "int64", "nullable": False},
                ],
                "primaryKey": ["id"],
            },
        ],
        "nodes": [],
        "edges": [],
    }


def flink_ddl(runtime_mode: str = "streaming", parallelism: int = 4, extra_sets: list[str] | None = None) -> str:
    sets = [
        f"SET 'execution.runtime-mode' = '{runtime_mode}';",
        f"SET 'parallelism.default' = '{parallelism}';",
        "SET 'table.dml-sync' = 'true';",
    ]
    if extra_sets:
        sets.extend(extra_sets)
    return "\n".join(sets) + f"""
CREATE TABLE tenants (
  id BIGINT,
  name STRING
) WITH (
  'connector' = 'filesystem',
  'path' = '{CONTAINER_DIR}/tenants.csv',
  'format' = 'csv',
  'csv.ignore-parse-errors' = 'true',
  'csv.allow-comments' = 'false',
  'csv.field-delimiter' = ',',
  'csv.null-literal' = ''
);
CREATE TABLE coupons (
  id BIGINT,
  code STRING
) WITH (
  'connector' = 'filesystem',
  'path' = '{CONTAINER_DIR}/coupons.csv',
  'format' = 'csv',
  'csv.ignore-parse-errors' = 'true',
  'csv.null-literal' = ''
);
CREATE TABLE orders (
  id BIGINT,
  tenant_id BIGINT,
  coupon_id BIGINT,
  amount INT
) WITH (
  'connector' = 'filesystem',
  'path' = '{CONTAINER_DIR}/orders.csv',
  'format' = 'csv',
  'csv.ignore-parse-errors' = 'true',
  'csv.null-literal' = ''
);
CREATE TABLE events (
  id BIGINT,
  event_type STRING,
  user_id BIGINT
) WITH (
  'connector' = 'filesystem',
  'path' = '{CONTAINER_DIR}/events.csv',
  'format' = 'csv',
  'csv.ignore-parse-errors' = 'true',
  'csv.null-literal' = ''
);
"""


def run_flink_job(
    name: str,
    select_sql: str,
    sink_ddl: str,
    runtime_mode: str = "streaming",
    parallelism: int = 4,
    extra_sets: list[str] | None = None,
) -> dict[str, Any]:
    """Run one Flink SQL job via sql-client.sh and return REST metrics (duration ms + subtask loads)."""
    before_jobs = {j["id"] for j in flink_get("/jobs")["jobs"]}

    sql_script = (
        flink_ddl(runtime_mode=runtime_mode, parallelism=parallelism, extra_sets=extra_sets)
        + f"\nSET 'pipeline.name' = '{name}';\n"
        + sink_ddl
        + f"\nINSERT INTO sink_out\n{select_sql};\n"
    )
    script_host = WORK_DIR / "job.sql"
    script_host.write_text(sql_script, encoding="utf-8")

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
        return {"duration_ms": round(wall_ms, 1), "subtask_loads": [], "vertex": "unknown"}

    jid = new_jobs[0]["id"]
    detail = flink_get(f"/jobs/{jid}")
    duration_ms = detail.get("duration", int(wall_ms))

    # Inspect vertices to find the Join or Aggregate vertex and its per-subtask read-records!
    vertex_reports = []
    for v in detail.get("vertices", []):
        vname = v["name"]
        if any(k in vname for k in ("Join", "Aggregate", "GroupAggregate", "HashAggregate", "LocalGroupAggregate")):
            vdet = flink_get(f"/jobs/{jid}/vertices/{v['id']}")
            subs = [st["metrics"]["read-records"] for st in vdet.get("subtasks", [])]
            if subs and sum(subs) > 0:
                vertex_reports.append((vname[:65], subs))

    return {
        "job_id": jid,
        "duration_ms": duration_ms,
        "wall_ms": round(wall_ms, 1),
        "vertices": vertex_reports,
    }


def main() -> int:
    try:
        generate_csvs(n_orders=1_000_000, n_events=1_500_000)

        # 1. Gather skew stats from the actual CSVs using gather_skew_stats.py
        stats_path = WORK_DIR / "stats.sexp"
        print("\n=== Step 1: Gathering Skew Statistics from CSVs ===")
        gather = subprocess.run(
            [
                sys.executable,
                str(ROOT / "tools" / "gather_skew_stats.py"),
                "--csv", f"tenants={WORK_DIR / 'tenants.csv'}",
                "--csv", f"coupons={WORK_DIR / 'coupons.csv'}",
                "--csv", f"orders={WORK_DIR / 'orders.csv'}",
                "--csv", f"events={WORK_DIR / 'events.csv'}",
                "--format", "sexpr",
                "--out", str(stats_path),
                "--report",
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        print(gather.stderr)
        stats_obj = sexp.loads(stats_path.read_text(encoding="utf-8"))

        # 2. Rewrite queries with cypher-lean --pg-opt (skewRewrite=true)
        queries = [
            (
                "NULL-Skewed Join (90% NULLs)",
                "SELECT o.id, c.code FROM orders o JOIN coupons c ON o.coupon_id = c.id",
                "CREATE TABLE sink_out (id BIGINT, code STRING) WITH ('connector' = 'blackhole');",
                "streaming",
                [],
            ),
            (
                "Skewed Multi-Tenant Join (60% tenant=1, 10% tenant=2)",
                "SELECT o.id, t.name FROM orders o JOIN tenants t ON o.tenant_id = t.id",
                "CREATE TABLE sink_out (id BIGINT, name STRING) WITH ('connector' = 'blackhole');",
                "batch",
                ["SET 'table.optimizer.join.broadcast-threshold' = '1048576';"],
            ),
            (
                "Skewed Event GROUP BY (75% page_view, 15% click) [Streaming]",
                "SELECT e.event_type, COUNT(*) AS cnt FROM events e GROUP BY e.event_type",
                "CREATE TABLE sink_out (event_type STRING, cnt BIGINT) WITH ('connector' = 'blackhole');",
                "streaming",
                ["SET 'table.optimizer.agg-phase-strategy' = 'ONE_PHASE';"],
            ),
        ]

        req = {
            "mapping": mapping_doc(),
            "statistics": stats_obj,
            "skewRewrite": True,
            "queries": [q[1] for q in queries],
        }
        proc = subprocess.run(
            [str(BIN), "--pg-opt"],
            input=sexp.dumps(req),
            capture_output=True,
            text=True,
            check=True,
        )
        rewritten_list = [r["sql"] for r in sexp.loads(proc.stdout)["results"]]

        print("=== Step 2: Running BEFORE vs. AFTER on Live Apache Flink 2.2.1 (parallelism=4) ===\n")
        summary = []
        for (title, orig_sql, sink_ddl, mode, extra), rew_sql in zip(queries, rewritten_list):
            # Flink SQL doesn't like outer parens around UNION ALL branches when they contain no ORDER BY
            flink_rew = rew_sql
            if "\nUNION ALL\n" in rew_sql:
                a, b = rew_sql.split("\nUNION ALL\n", 1)
                flink_rew = a.strip()[1:-1] + "\nUNION ALL\n" + b.strip()[1:-1]

            print(f"### {title} (mode={mode})")
            res_b = run_flink_job(f"before_{title[:20]}", orig_sql, sink_ddl, runtime_mode=mode, extra_sets=extra)
            res_a = run_flink_job(f"after_{title[:20]}", flink_rew, sink_ddl, runtime_mode=mode, extra_sets=extra)

            # For batch skewed join, also test with Flink's BROADCAST hint on the hot branch (which skewJoinSplit unlocks!)
            res_a_bcast = None
            if "Multi-Tenant Join" in title and "UNION ALL" in flink_rew:
                parts = flink_rew.split("\nUNION ALL\n")
                hot_bcast = parts[0].replace(
                    "SELECT t0_0.id AS id,",
                    "SELECT /*+ BROADCAST(t0_1) */ t0_0.id AS id,",
                )
                flink_rew_bcast = hot_bcast + "\nUNION ALL\n" + parts[1]
                res_a_bcast = run_flink_job(
                    f"after_bcast_{title[:16]}", flink_rew_bcast, sink_ddl, runtime_mode=mode, extra_sets=extra
                )

            sp = res_b["duration_ms"] / res_a["duration_ms"] if res_a["duration_ms"] > 0 else 1.0
            print(f"  BEFORE: {res_b['duration_ms']} ms")
            for vn, subs in res_b["vertices"]:
                print(f"    subtasks [{vn}]: {subs}  (max={max(subs):,})")
            print(f"  AFTER:  {res_a['duration_ms']} ms  (delta={res_a['duration_ms'] - res_b['duration_ms']:+d} ms, {sp:.2f}x)")
            for vn, subs in res_a["vertices"]:
                print(f"    subtasks [{vn}]: {subs}  (max={max(subs):,})")
            if res_a_bcast is not None:
                sp_b = res_b["duration_ms"] / res_a_bcast["duration_ms"] if res_a_bcast["duration_ms"] > 0 else 1.0
                print(
                    f"  AFTER (+BROADCAST hot branch): {res_a_bcast['duration_ms']} ms  "
                    f"(delta={res_a_bcast['duration_ms'] - res_b['duration_ms']:+d} ms, {sp_b:.2f}x)"
                )
                for vn, subs in res_a_bcast["vertices"]:
                    print(f"    subtasks [{vn}]: {subs}  (max={max(subs):,})")
            print()
            summary.append((title, res_b, res_a, res_a_bcast))

        print("=== Live Flink 2.2.1 Summary (parallelism=4) ===")
        for title, rb, ra, rab in summary:
            best = rab if (rab is not None and rab["duration_ms"] < ra["duration_ms"]) else ra
            tag = " (+BROADCAST hot)" if best is rab else ""
            delta = best["duration_ms"] - rb["duration_ms"]
            sp = rb["duration_ms"] / best["duration_ms"] if best["duration_ms"] > 0 else 1.0
            print(f"  {title:<55} | {rb['duration_ms']:>6} ms -> {best['duration_ms']:>6} ms ({delta:+d} ms, {sp:.2f}x){tag}")
    finally:
        if WORK_DIR.exists():
            shutil.rmtree(WORK_DIR)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
