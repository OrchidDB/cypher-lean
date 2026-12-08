#!/usr/bin/env python3
"""Live Apache Flink 2.2.1 streaming benchmark for ALL 3 salted skew optimizations:

  1. Hot-branch key salting for streaming GROUP BY (`stream.skew-salted-agg`)
  2. Salted + replicated streaming join (`stream.skew-salted-join`)
  3. Hot-branch salted COUNT(DISTINCT) (`stream.skew-salted-distinct`)
  + Live Flink REST skew feedback inspection (`tools/flink_skew_feedback.py`).

All rewritten SQL is emitted directly by `cypher-lean --flink-skew-plan` from
statistics gathered by `tools/gather_skew_stats.py`.
"""

from __future__ import annotations

import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import sexp  # noqa: E402
from bench_flink_skew import (  # noqa: E402
    BIN,
    WORK_DIR,
    generate_csvs,
    run_flink_job,
)


def emit_salted_plan(req: dict[str, Any]) -> dict[str, Any]:
    proc = subprocess.run(
        [str(BIN), "--flink-skew-plan"],
        input=sexp.dumps(req),
        capture_output=True,
        text=True,
        check=True,
    )
    return sexp.loads(proc.stdout)


def main() -> int:
    try:
        generate_csvs(n_orders=1_000_000, n_events=1_500_000)

        stats_path = WORK_DIR / "stats.sexp"
        subprocess.run(
            [
                sys.executable,
                str(ROOT / "tools" / "gather_skew_stats.py"),
                "--csv", f"tenants={WORK_DIR / 'tenants.csv'}",
                "--csv", f"orders={WORK_DIR / 'orders.csv'}",
                "--csv", f"events={WORK_DIR / 'events.csv'}",
                "--format", "sexpr",
                "--out", str(stats_path),
            ],
            check=True,
        )
        stats_obj = sexp.loads(stats_path.read_text(encoding="utf-8"))

        # Generate all 3 salted Flink SQL plans directly from `cypher-lean --flink-skew-plan`
        p_agg = emit_salted_plan({
            "statistics": stats_obj,
            "mode": "salted_agg",
            "table": "events",
            "column": "event_type",
            "saltColumn": "id",
            "buckets": 4,
        })
        p_distinct = emit_salted_plan({
            "statistics": stats_obj,
            "mode": "salted_distinct",
            "table": "events",
            "column": "event_type",
            "distinctColumn": "user_id",
            "buckets": 4,
        })
        p_join = emit_salted_plan({
            "statistics": stats_obj,
            "mode": "salted_join",
            "table": "orders",
            "column": "tenant_id",
            "rightTable": "tenants",
            "rightKey": "id",
            "saltColumn": "id",
            "selectCols": "l.id, r.name",
            "buckets": 4,
        })

        cases = [
            (
                "1. Salted Streaming GROUP BY (75% page_view, 15% click)",
                "SELECT event_type, COUNT(*) AS cnt FROM events GROUP BY event_type",
                p_agg["sql"],
                "CREATE TABLE sink_out (event_type STRING, cnt BIGINT) WITH ('connector' = 'blackhole');",
                ["SET 'table.optimizer.agg-phase-strategy' = 'ONE_PHASE';"],
            ),
            (
                "2. Salted Streaming COUNT(DISTINCT user_id) (75% page_view)",
                "SELECT event_type, COUNT(DISTINCT user_id) AS dcnt FROM events GROUP BY event_type",
                p_distinct["sql"],
                "CREATE TABLE sink_out (event_type STRING, dcnt BIGINT) WITH ('connector' = 'blackhole');",
                ["SET 'table.optimizer.agg-phase-strategy' = 'ONE_PHASE';"],
            ),
            (
                "3. Salted + Replicated Streaming Join (60% tenant=1, 10% tenant=2)",
                "SELECT l.id, r.name FROM orders l JOIN tenants r ON l.tenant_id = r.id",
                p_join["sql"],
                "CREATE TABLE sink_out (id BIGINT, name STRING) WITH ('connector' = 'blackhole');",
                [],
            ),
        ]

        print("\n=== Live Apache Flink 2.2.1 Streaming Salted Skew Benchmarks (p=4) ===\n")
        summary = []
        for title, before_sql, after_sql, sink_ddl, extra in cases:
            print(f"### {title}")
            rb = run_flink_job(f"before_{title[:18]}", before_sql, sink_ddl, runtime_mode="streaming", extra_sets=extra)
            ra = run_flink_job(f"salted_{title[:18]}", after_sql, sink_ddl, runtime_mode="streaming", extra_sets=extra)
            delta = ra["duration_ms"] - rb["duration_ms"]
            sp = rb["duration_ms"] / ra["duration_ms"] if ra["duration_ms"] > 0 else 1.0
            print(f"  BEFORE: {rb['duration_ms']} ms")
            for vn, subs in rb["vertices"]:
                print(f"    subtasks [{vn}]: {subs}  (max={max(subs):,})")
            print(f"  AFTER (salted): {ra['duration_ms']} ms  (delta={delta:+d} ms, {sp:.2f}x)")
            for vn, subs in ra["vertices"]:
                print(f"    subtasks [{vn}]: {subs}  (max={max(subs):,})")
            print()
            summary.append((title, rb["duration_ms"], ra["duration_ms"], delta, sp))

        # Test live Flink feedback inspection against the cluster
        print("=== Testing Live Flink Skew Feedback Inspector ===")
        fb = subprocess.run(
            [
                sys.executable,
                str(ROOT / "tools" / "flink_skew_feedback.py"),
                "--flink-rest", "http://127.0.0.1:18081",
                "--inspect",
                "--threshold", "2.0",
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        print(fb.stderr.strip()[:800])

        print("\n=== Live Flink 2.2.1 Salted Streaming Summary (parallelism=4) ===")
        for title, bms, ams, delta, sp in summary:
            print(f"  {title:<66} | {bms:>6} ms -> {ams:>6} ms ({delta:+d} ms, {sp:.2f}x)")
    finally:
        if WORK_DIR.exists():
            shutil.rmtree(WORK_DIR)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
