#!/usr/bin/env python3
"""Live Apache Flink 2.2.1 benchmark for Wave 3 (100% Statistics-Driven Streaming Optimizations):

  1. [Non-Mini-Batch] Statistics-Driven 3-Way Join Ordering (`stream.stat-join-order`)
  2. [Non-Mini-Batch] Statistics-Driven Two-Stage Salted Top-N (`stream.stat-window-topn`)
  3. [Mini-Batch]     Statistics-Driven Pre-Agg Pushdown Before Lookup Join (`stream.stat-preagg-lookup`)
  4. [Non-Mini-Batch] Statistics-Driven Asymmetric Join STATE_TTL (`stream.stat-join-ttl`)
  5. [Non-Mini-Batch] Statistics-Driven COUNT(DISTINCT) Strategy Selector (`stream.stat-distinct-strategy`)

Every rewritten query is generated directly by `cypher-lean --flink-skew-plan` from
statistics gathered by `tools/gather_skew_stats.py`.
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

WORK_DIR = ROOT / "bench" / "flink" / "work" / "wave3_bench"
CONTAINER_DIR = "/work/wave3_bench"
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
    print(f"Generating Wave 3 datasets in {WORK_DIR}...")

    # 1. 3-way join: orders (300k), items (300k), categories (50, only 5 active in items!)
    with open(WORK_DIR / "orders.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["id", "item_id", "tenant_id"])
        for i in range(1, 300_001):
            w.writerow([i, 1 + (i % 50000), 1 + (i % 2000)])

    with open(WORK_DIR / "items.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["id", "cat_id", "price"])
        for i in range(1, 50_001):
            w.writerow([i, 1 + (i % 500), 10 + (i % 100)])

    with open(WORK_DIR / "categories.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["id", "name"])
        for i in range(1, 26):  # selective dimension: only 25 of 500 categories!
            w.writerow([i, f"cat_{i}"])

    # 2. Scores (1M rows) for Top-10
    with open(WORK_DIR / "scores.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["id", "bucket", "score"])
        for i in range(1, 1_000_001):
            w.writerow([i, "global", (i * 2654435761) % 10_000_000])

    # 3. Fact events (1M rows, 2000 distinct tenant_ids => 500x reductionRatio) + tenants (2000)
    with open(WORK_DIR / "fact_events.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["id", "tenant_id", "user_id"])
        for i in range(1, 1_000_001):
            uid = (1 + (i % 20000)) if (i % 5 == 0) else ""  # 80% NULL user_id!
            w.writerow([i, 1 + (i % 2000), uid])

    with open(WORK_DIR / "tenants.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["id", "name"])
        for i in range(1, 2001):
            w.writerow([i, f"tenant_{i}"])


def base_ddl(extra_sets: list[str]) -> str:
    sets = [
        "SET 'execution.runtime-mode' = 'streaming';",
        "SET 'parallelism.default' = '4';",
        "SET 'table.dml-sync' = 'true';",
        "SET 'restart-strategy.type' = 'none';",
    ] + extra_sets
    return "\n".join(sets) + f"""
CREATE TABLE orders (id BIGINT, item_id BIGINT, tenant_id BIGINT) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/orders.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE items (id BIGINT, cat_id BIGINT, price INT) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/items.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE categories (id BIGINT, name STRING) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/categories.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE scores (id BIGINT, bucket STRING, score BIGINT) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/scores.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE fact_events (id BIGINT, tenant_id BIGINT, user_id BIGINT) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/fact_events.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE tenants (id BIGINT, name STRING) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/tenants.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
"""


def run_job(name: str, ddl: str, sql: str, sink_ddl: str) -> dict[str, Any]:
    before_jobs = {j["id"] for j in flink_get("/jobs")["jobs"]}
    script = ddl + f"\nSET 'pipeline.name' = '{name}';\n" + sink_ddl + f"\nINSERT INTO sink_out\n{sql};\n"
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
        return {"duration_ms": int(wall_ms)}
    jid = new_jobs[0]["id"]
    detail = flink_get(f"/jobs/{jid}")
    return {"duration_ms": detail.get("duration", int(wall_ms))}


def main() -> int:
    try:
        generate_data()

        stats_path = WORK_DIR / "stats.sexp"
        subprocess.run(
            [
                sys.executable,
                str(ROOT / "tools" / "gather_skew_stats.py"),
                "--csv", f"orders={WORK_DIR / 'orders.csv'}",
                "--csv", f"items={WORK_DIR / 'items.csv'}",
                "--csv", f"categories={WORK_DIR / 'categories.csv'}",
                "--csv", f"scores={WORK_DIR / 'scores.csv'}",
                "--csv", f"fact_events={WORK_DIR / 'fact_events.csv'}",
                "--csv", f"tenants={WORK_DIR / 'tenants.csv'}",
                "--format", "sexpr",
                "--out", str(stats_path),
            ],
            check=True,
        )
        stats_obj = sexp.loads(stats_path.read_text(encoding="utf-8"))
        # Annotate realistic write rates for orders (high churn) vs categories/tenants (slow dim)
        for t in stats_obj["tables"]:
            if t["name"] in ("orders", "fact_events"):
                t["writeRatePerSec"] = 8000.0
                t["updateRatio"] = 0.4
            elif t["name"] in ("categories", "tenants"):
                t["writeRatePerSec"] = 5.0
                t["updateRatio"] = 0.05

        p_order = emit_plan({
            "statistics": stats_obj,
            "mode": "stat_join_order",
            "table": "orders",
            "column": "item_id",
            "tableB": "items",
            "tableC": "categories",
            "bKeyL": "id",
            "bKeyR": "cat_id",
            "cKey": "id",
            "selectCols": "a.id, c.name",
        })
        p_topn = emit_plan({
            "statistics": stats_obj,
            "mode": "stat_window_topn",
            "table": "scores",
            "column": "bucket",
            "partCols": "bucket",
            "orderColumn": "score",
            "saltColumn": "id",
            "k": 10,
            "buckets": 4,
            "selectCols": "id, score",
        })
        p_preagg = emit_plan({
            "statistics": stats_obj,
            "mode": "stat_preagg_lookup",
            "table": "fact_events",
            "column": "tenant_id",
            "dimTable": "tenants",
            "dimKey": "id",
            "dimAttr": "name",
        })
        # Remove LOOKUP hint on filesystem CSV (LOOKUP hint applies to JDBC/HBase lookup tables)
        preagg_sql = p_preagg["sql"].replace(
            p_preagg["sql"][p_preagg["sql"].find("/*+"):p_preagg["sql"].find("*/") + 3], ""
        )
        p_ttl = emit_plan({
            "statistics": stats_obj,
            "mode": "stat_join_ttl",
            "table": "orders",
            "column": "tenant_id",
            "rightTable": "tenants",
            "rightKey": "id",
            "selectCols": "l.id, r.name",
        })
        p_dist = emit_plan({
            "statistics": stats_obj,
            "mode": "stat_distinct_strategy",
            "table": "fact_events",
            "column": "tenant_id",
            "distinctColumn": "user_id",
            "buckets": 4,
        })

        no_mb = ["SET 'table.exec.mini-batch.enabled' = 'false';"]
        mb_sets = list(p_preagg["miniBatchSets"]) or [
            "SET 'table.exec.mini-batch.enabled' = 'true';",
            "SET 'table.exec.mini-batch.allow-latency' = '500 ms';",
            "SET 'table.exec.mini-batch.size' = '50000';",
            "SET 'table.optimizer.agg-phase-strategy' = 'TWO_PHASE';",
        ]

        print("\n=== Live Apache Flink 2.2.1 Wave 3 Statistics-Driven Benchmarks (p=4) ===\n")
        results = []

        # 1. 3-way join order
        rb = run_job(
            "w3_ord_before", base_ddl(no_mb),
            "SELECT a.id, c.name FROM (orders AS a JOIN items AS b ON a.item_id = b.id) JOIN categories AS c ON b.cat_id = c.id",
            "CREATE TABLE sink_out (id BIGINT, name STRING) WITH ('connector' = 'blackhole');",
        )
        ra = run_job(
            "w3_ord_after", base_ddl(no_mb), p_order["sql"],
            "CREATE TABLE sink_out (id BIGINT, name STRING) WITH ('connector' = 'blackhole');",
        )
        results.append(("[Non-Mini-Batch] Stat 3-Way Join Order", rb, ra))

        # 2. Two-stage salted Top-N
        rb = run_job(
            "w3_topn_before", base_ddl(no_mb),
            "SELECT id, score FROM (SELECT *, ROW_NUMBER() OVER (PARTITION BY bucket ORDER BY score DESC) AS __rn FROM scores) WHERE __rn <= 10",
            "CREATE TABLE sink_out (id BIGINT, score BIGINT) WITH ('connector' = 'blackhole');",
        )
        ra = run_job(
            "w3_topn_after", base_ddl(no_mb), p_topn["sql"],
            "CREATE TABLE sink_out (id BIGINT, score BIGINT) WITH ('connector' = 'blackhole');",
        )
        results.append(("[Non-Mini-Batch] Stat 2-Stage Salted Top-10", rb, ra))

        # 3. Pre-Agg Pushdown Before Dimension Join (+ Mini-Batch)
        rb = run_job(
            "w3_preagg_before", base_ddl(no_mb),
            "SELECT f.tenant_id, d.name, COUNT(*) AS cnt FROM fact_events AS f JOIN tenants AS d ON f.tenant_id = d.id GROUP BY f.tenant_id, d.name",
            "CREATE TABLE sink_out (tenant_id BIGINT, name STRING, cnt BIGINT) WITH ('connector' = 'blackhole');",
        )
        ra = run_job(
            "w3_preagg_after", base_ddl(mb_sets), preagg_sql,
            "CREATE TABLE sink_out (tenant_id BIGINT, name STRING, cnt BIGINT) WITH ('connector' = 'blackhole');",
        )
        results.append(("[Mini-Batch] Stat Pre-Agg Before Dim Join", rb, ra))

        # 4. Asymmetric STATE_TTL Join Hint
        rb = run_job(
            "w3_ttl_before", base_ddl(no_mb),
            "SELECT l.id, r.name FROM orders AS l JOIN tenants AS r ON l.tenant_id = r.id",
            "CREATE TABLE sink_out (id BIGINT, name STRING) WITH ('connector' = 'blackhole');",
        )
        ra = run_job(
            "w3_ttl_after", base_ddl(no_mb), p_ttl["sql"],
            "CREATE TABLE sink_out (id BIGINT, name STRING) WITH ('connector' = 'blackhole');",
        )
        results.append(("[Non-Mini-Batch] Stat Asymmetric STATE_TTL", rb, ra))

        # 5. Stat COUNT(DISTINCT) Strategy Selector (80% NULL user_id)
        rb = run_job(
            "w3_dist_before", base_ddl(no_mb),
            "SELECT tenant_id, COUNT(DISTINCT user_id) AS dcnt FROM fact_events GROUP BY tenant_id",
            "CREATE TABLE sink_out (tenant_id BIGINT, dcnt BIGINT) WITH ('connector' = 'blackhole');",
        )
        ra = run_job(
            "w3_dist_after", base_ddl(no_mb), p_dist["sql"],
            "CREATE TABLE sink_out (tenant_id BIGINT, dcnt BIGINT) WITH ('connector' = 'blackhole');",
        )
        results.append(("[Non-Mini-Batch] Stat COUNT(DISTINCT) Selector", rb, ra))

        print("=== Live Flink 2.2.1 Wave 3 Summary (parallelism=4) ===")
        for title, b, a in results:
            delta = a["duration_ms"] - b["duration_ms"]
            sp = b["duration_ms"] / a["duration_ms"] if a["duration_ms"] > 0 else 1.0
            print(f"  {title:<48} | {b['duration_ms']:>6} ms -> {a['duration_ms']:>6} ms ({delta:+d} ms, {sp:.2f}x)")
    finally:
        if WORK_DIR.exists():
            shutil.rmtree(WORK_DIR)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
