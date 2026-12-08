#!/usr/bin/env python3
"""Live Flink backpressure & subtask-skew feedback loop (`cost.feedback`).

Polls a running Apache Flink cluster's REST API (`/jobs`, `/jobs/<jid>/vertices/<vid>`)
to detect operator subtask skew (`max(read-records) / avg(read-records) >= threshold`) or
streaming backpressure. When skew is detected, automatically invokes
`tools/gather_skew_stats.py` to refresh heavy-hitter MCVs and calls
`cypher-lean --flink-skew-plan` to emit a formally verified salted Flink SQL rewrite.

Examples:
  # Inspect all running/recent Flink jobs for subtask skew
  python3 tools/flink_skew_feedback.py --flink-rest http://127.0.0.1:18081 --inspect

  # Full closed-loop: detect skew -> refresh stats from Postgres/CSV -> emit salted SQL
  python3 tools/flink_skew_feedback.py --flink-rest http://127.0.0.1:18081 \
      --csv events=events.csv --mode salted_agg --table events --column event_type \
      --salt-column id --buckets 4 --out rewritten.sql
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
import urllib.request
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import sexp  # noqa: E402

DEFAULT_BIN = ROOT / ".lake" / "build" / "bin" / "cypher-lean"


def flink_get(base_url: str, path: str) -> Any:
    url = base_url.rstrip("/") + path
    with urllib.request.urlopen(url, timeout=10) as resp:
        return json.loads(resp.read().decode("utf-8"))


def inspect_flink_skew(
    base_url: str,
    job_id: str | None = None,
    skew_threshold: float = 2.0,
) -> list[dict[str, Any]]:
    """Inspect Flink jobs/vertices and return operators exceeding `skew_threshold`."""
    jobs_resp = flink_get(base_url, "/jobs")
    job_ids = [job_id] if job_id else [j["id"] for j in jobs_resp.get("jobs", [])]
    findings: list[dict[str, Any]] = []

    for jid in job_ids:
        detail = flink_get(base_url, f"/jobs/{jid}")
        jname = detail.get("name", jid)
        jstate = detail.get("state", "UNKNOWN")
        for v in detail.get("vertices", []):
            vid = v["id"]
            vname = v["name"]
            vdet = flink_get(base_url, f"/jobs/{jid}/vertices/{vid}")
            subtasks = vdet.get("subtasks", [])
            reads = [int(st.get("metrics", {}).get("read-records", 0)) for st in subtasks]
            total = sum(reads)
            if len(reads) < 2 or total == 0:
                continue
            avg = total / len(reads)
            mx = max(reads)
            ratio = mx / avg if avg > 0 else 1.0
            # Also query backpressure metric if running
            bp_level = "unknown"
            if jstate == "RUNNING":
                try:
                    bp = flink_get(base_url, f"/jobs/{jid}/vertices/{vid}/backpressure")
                    bp_level = bp.get("backpressure-level", "ok")
                except Exception:
                    pass
            if ratio >= skew_threshold or bp_level in ("low", "high"):
                findings.append({
                    "job_id": jid,
                    "job_name": jname,
                    "state": jstate,
                    "vertex_id": vid,
                    "vertex_name": vname,
                    "parallelism": len(reads),
                    "subtask_reads": reads,
                    "max_reads": mx,
                    "avg_reads": round(avg, 1),
                    "skew_ratio": round(ratio, 2),
                    "backpressure": bp_level,
                })
    return findings


def refresh_and_rewrite(
    args: argparse.Namespace,
    parallelism: int,
) -> dict[str, Any]:
    """Gather fresh skew stats and call `cypher-lean --flink-skew-plan`."""
    with tempfile.TemporaryDirectory() as tmp:
        stats_path = Path(tmp) / "stats.sexp"
        gather_cmd = [
            sys.executable,
            str(ROOT / "tools" / "gather_skew_stats.py"),
            "--format", "sexpr",
            "--out", str(stats_path),
        ]
        if args.postgres_dsn:
            gather_cmd += ["--postgres-dsn", args.postgres_dsn, "--schema", args.schema]
        if args.sqlite:
            gather_cmd += ["--sqlite", args.sqlite]
        for c in args.csv:
            gather_cmd += ["--csv", c]
        for j in args.jsonl:
            gather_cmd += ["--jsonl", j]

        subprocess.run(gather_cmd, check=True)
        stats_obj = sexp.loads(stats_path.read_text(encoding="utf-8"))

    req: dict[str, Any] = {
        "statistics": stats_obj,
        "mode": args.mode,
        "table": args.table,
        "column": args.column,
        "buckets": args.buckets or parallelism,
        "isBatch": args.batch,
    }
    if args.salt_column:
        req["saltColumn"] = args.salt_column
    if args.distinct_column:
        req["distinctColumn"] = args.distinct_column
    if args.right_table:
        req["rightTable"] = args.right_table
    if args.right_key:
        req["rightKey"] = args.right_key
    if args.select_cols:
        req["selectCols"] = args.select_cols

    proc = subprocess.run(
        [str(args.binary), "--flink-skew-plan"],
        input=sexp.dumps(req),
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"cypher-lean --flink-skew-plan failed: {proc.stderr.strip()}")
    return sexp.loads(proc.stdout)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Live Flink skew & backpressure feedback loop for cypher-lean.")
    ap.add_argument("--flink-rest", default="http://127.0.0.1:18081", help="Flink JobManager REST URL")
    ap.add_argument("--job-id", default=None, help="Specific Flink job ID to inspect")
    ap.add_argument("--threshold", type=float, default=2.0, help="Subtask max/avg skew threshold (default: 2.0)")
    ap.add_argument("--inspect", action="store_true", help="Only inspect Flink cluster and print skew findings")
    ap.add_argument("--postgres-dsn", help="Postgres DSN for refreshing skew stats")
    ap.add_argument("--schema", default="public", help="Postgres schema")
    ap.add_argument("--sqlite", help="SQLite DB for refreshing skew stats")
    ap.add_argument("--csv", action="append", default=[], help="CSV source(s) as [table=]path.csv")
    ap.add_argument("--jsonl", action="append", default=[], help="JSONL source(s) as [table=]path.jsonl")
    ap.add_argument("--mode", choices=("salted_agg", "salted_distinct", "salted_join"), default="salted_agg")
    ap.add_argument("--table", help="Skewed table name")
    ap.add_argument("--column", help="Skewed key column")
    ap.add_argument("--salt-column", default="id", help="Salt column (default: id)")
    ap.add_argument("--distinct-column", help="Distinct column (for salted_distinct)")
    ap.add_argument("--right-table", help="Right table (for salted_join)")
    ap.add_argument("--right-key", help="Right join key (for salted_join)")
    ap.add_argument("--select-cols", default="l.*, r.*", help="SELECT projection (for salted_join)")
    ap.add_argument("--buckets", type=int, default=0, help="Salt buckets (0 = match detected parallelism)")
    ap.add_argument("--batch", action="store_true", help="Batch mode (enables BROADCAST hot-branch hint)")
    ap.add_argument("--binary", type=Path, default=DEFAULT_BIN, help="Path to cypher-lean binary")
    ap.add_argument("--out", type=Path, default=None, help="Write regenerated Flink SQL to file")
    args = ap.parse_args(argv)

    findings = inspect_flink_skew(args.flink_rest, job_id=args.job_id, skew_threshold=args.threshold)
    print(f"=== Flink Runtime Skew Inspection ({args.flink_rest}) ===", file=sys.stderr)
    if not findings:
        print("  No skewed or backpressured operators detected above threshold.", file=sys.stderr)
    else:
        for f in findings:
            print(
                f"  [{f['state']}] job={f['job_name']} vertex={f['vertex_name'][:55]} "
                f"skew={f['skew_ratio']}x bp={f['backpressure']} subtasks={f['subtask_reads']}",
                file=sys.stderr,
            )

    if args.inspect:
        print(json.dumps(findings, indent=2))
        return 0

    if not args.table or not args.column:
        ap.error("--table and --column are required when regenerating SQL (or pass --inspect)")

    detected_p = max((f["parallelism"] for f in findings), default=4)
    plan = refresh_and_rewrite(args, parallelism=detected_p)
    sql = plan["sql"]
    if args.out:
        args.out.write_text(sql + "\n", encoding="utf-8")
        print(f"Wrote skew-mitigated Flink SQL to {args.out} (hotKeys={plan['hotKeys']}, buckets={plan['buckets']})", file=sys.stderr)
    else:
        print(sql)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
