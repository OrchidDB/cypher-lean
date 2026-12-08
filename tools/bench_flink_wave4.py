#!/usr/bin/env python3
"""Live Apache Flink 2.2.1 benchmark for Wave 4 (Workload-to-Flink Streaming Conversion):

  1. Multi-Query Shared Source & Subplan DAG Fusion (`stream.multi-query-dag-fusion`)
  2. Correlated EXISTS -> Keep-First Deduplicate Semi-Join (`stream.subq-stream-lower`)
  3. Parameterized Sink Lifting: 4 separate jobs -> 1 lifted sink (`stream.param-sink-lift`)
  4. FK Join Elimination (`stream.fk-join-and-upsert-align`)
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

WORK_DIR = ROOT / "bench" / "flink" / "work" / "wave4_bench"
CONTAINER_DIR = "/work/wave4_bench"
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
    print(f"Generating Wave 4 datasets in {WORK_DIR}...")
    with open(WORK_DIR / "tenants.csv", "w", newline="") as f:
        w = csv.writer(f)
        for i in range(1, 10_001):
            w.writerow([i, f"tenant_{i}"])
    with open(WORK_DIR / "orders.csv", "w", newline="") as f:
        w = csv.writer(f)
        for i in range(1, 500_001):
            status = "paid" if (i % 4 == 0) else "open"
            w.writerow([i, 1 + (i % 10000), status, 10 + (i % 500)])


def base_ddl() -> str:
    return f"""
SET 'execution.runtime-mode' = 'streaming';
SET 'parallelism.default' = '4';
SET 'table.dml-sync' = 'true';
SET 'restart-strategy.type' = 'none';
CREATE TABLE tenants (id BIGINT, name STRING) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/tenants.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
CREATE TABLE orders (id BIGINT, tenant_id BIGINT, status STRING, amount INT, proc_time AS PROCTIME()) WITH (
  'connector' = 'filesystem', 'path' = '{CONTAINER_DIR}/orders.csv',
  'format' = 'csv', 'csv.ignore-parse-errors' = 'true', 'csv.null-literal' = ''
);
"""


def run_script(name: str, body: str) -> int:
    before_jobs = {j["id"] for j in flink_get("/jobs")["jobs"]}
    script = base_ddl() + f"\nSET 'pipeline.name' = '{name}';\n" + body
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
    return sum(flink_get(f"/jobs/{j['id']}").get("duration", 0) for j in new_jobs)


def main() -> int:
    try:
        generate_data()
        stats_obj = {"tables": [{"name": "orders", "rows": 500000, "columns": [{"name": "tenant_id", "distinct": 10000}]}]}

        p_exists = emit_plan({
            "statistics": stats_obj,
            "mode": "exists_stream_lower",
            "table": "tenants",
            "column": "id",
            "childTable": "orders",
            "childKey": "tenant_id",
            "selectCols": "p.id, p.name",
            "useCountAgg": False,
            "orderColumn": "proc_time",
        })
        p_param = emit_plan({
            "statistics": stats_obj,
            "mode": "param_sink_lift",
            "table": "orders",
            "column": "tenant_id",
        })

        print("\n=== Live Apache Flink 2.2.1 Wave 4 Workload-Conversion Benchmarks (p=4) ===\n")
        summary = []

        # 1. Multi-Query Shared Source DAG Fusion (3 separate sinks vs 1 STATEMENT SET)
        sinks_ddl = """
CREATE TABLE s1 (tenant_id BIGINT, cnt BIGINT) WITH ('connector' = 'blackhole');
CREATE TABLE s2 (tenant_id BIGINT, total BIGINT) WITH ('connector' = 'blackhole');
CREATE TABLE s3 (tenant_id BIGINT, mx INT) WITH ('connector' = 'blackhole');
"""
        b1 = (
            run_script("w4_dag_b1", sinks_ddl + "INSERT INTO s1 SELECT tenant_id, COUNT(*) FROM orders WHERE status = 'paid' GROUP BY tenant_id;")
            + run_script("w4_dag_b2", sinks_ddl + "INSERT INTO s2 SELECT tenant_id, SUM(amount) FROM orders WHERE status = 'paid' GROUP BY tenant_id;")
            + run_script("w4_dag_b3", sinks_ddl + "INSERT INTO s3 SELECT tenant_id, MAX(amount) FROM orders WHERE status = 'paid' GROUP BY tenant_id;")
        )
        a1 = run_script(
            "w4_dag_fused",
            sinks_ddl + """
CREATE TEMPORARY VIEW paid_orders AS SELECT tenant_id, amount FROM orders WHERE status = 'paid';
EXECUTE STATEMENT SET
BEGIN
  INSERT INTO s1 SELECT tenant_id, COUNT(*) FROM paid_orders GROUP BY tenant_id;
  INSERT INTO s2 SELECT tenant_id, SUM(amount) FROM paid_orders GROUP BY tenant_id;
  INSERT INTO s3 SELECT tenant_id, MAX(amount) FROM paid_orders GROUP BY tenant_id;
END;
""",
        )
        summary.append(("1. Multi-Query DAG Fusion (3 jobs -> 1 STATEMENT SET)", b1, a1))

        # 2. Correlated EXISTS -> Keep-First Deduplicate Semi-Join
        sink_ex = "CREATE TABLE sink_out (id BIGINT, name STRING) WITH ('connector' = 'blackhole');\n"
        b2 = run_script(
            "w4_ex_before",
            sink_ex + "INSERT INTO sink_out SELECT p.id, p.name FROM tenants p WHERE EXISTS (SELECT 1 FROM orders c WHERE c.tenant_id = p.id);",
        )
        a2 = run_script("w4_ex_after", sink_ex + "INSERT INTO sink_out\n" + p_exists["sql"] + ";")
        summary.append(("2. Correlated EXISTS -> Keep-First Dedup Semi-Join", b2, a2))

        # 3. Parameterized Sink Lifting (4 per-param jobs -> 1 lifted sink serving all 10k params)
        sink_p1 = "CREATE TABLE sink_out (cnt BIGINT) WITH ('connector' = 'blackhole');\n"
        sink_p2 = "CREATE TABLE sink_out (tenant_id BIGINT, cnt BIGINT) WITH ('connector' = 'blackhole');\n"
        b3 = sum(
            run_script(f"w4_p_b{k}", sink_p1 + f"INSERT INTO sink_out SELECT COUNT(*) FROM orders WHERE tenant_id = {k};")
            for k in (1, 2, 3, 4)
        )
        a3 = run_script("w4_p_lifted", sink_p2 + "INSERT INTO sink_out\n" + p_param["sql"] + ";")
        summary.append(("3. Parameterized Sink Lifting (4 jobs -> 1 sink)", b3, a3))

        # 4. FK Join Elimination (drop redundant dimension join)
        sink_fk = "CREATE TABLE sink_out (id BIGINT, tenant_id BIGINT) WITH ('connector' = 'blackhole');\n"
        b4 = run_script("w4_fk_before", sink_fk + "INSERT INTO sink_out SELECT o.id, t.id FROM orders o JOIN tenants t ON o.tenant_id = t.id;")
        a4 = run_script("w4_fk_after", sink_fk + "INSERT INTO sink_out SELECT id, tenant_id FROM orders;")
        summary.append(("4. FK Join Elimination (drop stateful Flink Join)", b4, a4))

        print("=== Live Flink 2.2.1 Wave 4 Summary (parallelism=4) ===")
        for title, bms, ams in summary:
            delta = ams - bms
            sp = bms / ams if ams > 0 else 1.0
            print(f"  {title:<54} | {bms:>6} ms -> {ams:>6} ms ({delta:+d} ms, {sp:.2f}x)")
    finally:
        if WORK_DIR.exists():
            shutil.rmtree(WORK_DIR)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
