#!/usr/bin/env python3
"""Live PostgreSQL 16 result-equivalence checker for all changed sqlc queries.

Extracts every modified `-- name: ...` query between `--base` and HEAD in a
sqlc repository, expands sqlc macros (`sqlc.embed`, `sqlc.arg`, `sqlc.narg`,
`@param`, `$N`) into valid PostgreSQL 16 SQL using real sample IDs from the
database, and executes both `before` and `after` inside a rolled-back
transaction to verify exact row-for-row equivalence (`old_rows == new_rows`).
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
import time
from pathlib import Path

import psycopg

ZERO_UUID = "00000000-0000-0000-0000-000000000000"


def parse_named_queries(txt: str) -> dict[str, str]:
    qs: dict[str, str] = {}
    cur: str | None = None
    lines: list[str] = []
    for line in txt.splitlines():
        m = re.match(r"^--\s*name:\s*(\S+)\s*:(one|many|exec|execrows|execresult)", line)
        if m:
            if cur:
                qs[cur] = "\n".join(lines).strip()
            cur = m.group(1)
            lines = []
        elif cur is not None:
            if not line.lstrip().startswith("--"):
                lines.append(line)
    if cur:
        qs[cur] = "\n".join(lines).strip()
    return qs


def collect_sample_ids(cur: psycopg.Cursor) -> dict[str, str]:
    samples: dict[str, str] = {}
    tables = [
        "actor", "customer", "customer_order", "flow", "mfg_order", "nc",
        "part", "primitive", "primitive_instance", "process", "product",
        "purchase_order", "receipt", "shipment", "station", "step",
        "supplier", "task", "thing", "workcell",
    ]
    for tbl in tables:
        try:
            cur.execute(f"SELECT id FROM {tbl} LIMIT 1")
            row = cur.fetchone()
            if row:
                samples[tbl] = str(row[0])
        except Exception:
            cur.connection.rollback()
    return samples


def param_value_for_name(name: str, samples: dict[str, str], nullable: bool) -> str:
    low = name.lower()
    if nullable:
        return "NULL"
    if low in ("days",):
        return "90"
    if low in ("limit", "page_limit", "page_size", "max_results", "row_limit", "result_limit"):
        return "50"
    if low in ("offset", "page_offset"):
        return "0"
    if low in ("since", "stuck_before", "after", "before"):
        return "'2020-01-01T00:00:00Z'::timestamptz"
    if low.startswith("include_") or low.startswith("is_"):
        return "true"
    if low == "module":
        return "'tasks'"
    if low in ("pattern", "query", "q", "search", "prefix", "label_name"):
        return "'%a%'" if low == "pattern" else "'a'"
    if low.endswith("_ids") or low in ("task_ids", "thing_ids", "part_ids", "ids"):
        base = low[:-4] if low.endswith("_ids") else "task"
        uid = samples.get(base, samples.get("task", ZERO_UUID))
        return f"ARRAY['{uid}'::uuid]"
    if low.endswith("_id"):
        base = low[:-3]
        uid = samples.get(base, samples.get("task", ZERO_UUID))
        return f"'{uid}'::uuid"
    if low == "id":
        return f"'{samples.get('task', ZERO_UUID)}'::uuid"
    return f"'{samples.get('task', ZERO_UUID)}'"


def expand_sqlc_to_pg(sql: str, fname: str, qname: str, samples: dict[str, str]) -> str:
    # 1. sqlc.embed(alias) -> alias.*
    sql = re.sub(r"sqlc\.embed\(\s*(\w+)\s*\)", r"\1.*", sql)

    # 2. sqlc.narg(...) / sqlc.arg(...)
    def repl_sqlc(m: re.Match) -> str:
        kind = m.group(1)
        name = m.group(2).strip("'\"")
        return param_value_for_name(name, samples, nullable=(kind == "narg"))

    sql = re.sub(r"sqlc\.(n?arg)\(([^)]+)\)", repl_sqlc, sql)

    # 3. @named_param
    def repl_at(m: re.Match) -> str:
        return param_value_for_name(m.group(1), samples, nullable=False)

    sql = re.sub(r"@([a-zA-Z_][a-zA-Z0-9_]*)", repl_at, sql)

    # 4. Positional $1..$N (infer types from context!)
    base_tbl = fname.replace(".sql", "")
    default_uid = samples.get(base_tbl, samples.get("task", ZERO_UUID))

    # Query-specific positional overrides for multi-type positional queries
    overrides: dict[str, dict[int, str]] = {
        "ListAssetsByStep": {1: f"'{samples.get('step', ZERO_UUID)}'::uuid", 2: "50", 3: "0"},
        "ListMfgOrdersForCustomerOrder": {1: f"'{samples.get('customer_order', ZERO_UUID)}'::uuid", 2: "50", 3: "0"},
        "ListProcesses": {1: "NULL", 2: "50", 3: "0"},
        "GetReceipt": {1: f"'{samples.get('receipt', ZERO_UUID)}'::uuid"},
        "ListReceipts": {1: "NULL", 2: "NULL", 3: "NULL", 4: "NULL", 5: "NULL", 6: "50", 7: "0"},
        "GetTaskByProcessAndName": {1: f"'{samples.get('process', ZERO_UUID)}'::uuid", 2: "'test'"},
        "ListTasks": {1: "NULL", 2: "50", 3: "0"},
        "ListTaskParams": {1: "NULL", 2: "50", 3: "0"},
    }
    ov = overrides.get(qname, {})

    def repl_pos(m: re.Match) -> str:
        idx = int(m.group(1))
        if idx in ov:
            return ov[idx]
        # Check if inside ANY($N)
        start = max(0, m.start() - 10)
        before = sql[start:m.start()]
        if re.search(r"ANY\s*\(\s*$", before, re.I):
            return f"ARRAY['{default_uid}'::uuid]"
        if idx == 1:
            return f"'{default_uid}'"
        return "NULL"

    sql = re.sub(r"\$(\d+)\b", repl_pos, sql)
    return sql.strip().rstrip(";")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True)
    ap.add_argument("--base", default="origin/main")
    ap.add_argument("--queries-dir", default="cloud/api/internal/store/queries")
    ap.add_argument("--dsn", default="postgresql://postgres:postgres@127.0.0.1:15440/factoryos")
    ap.add_argument("--dedup-primitive-version", action="store_true", default=True)
    args = ap.parse_args()

    files = subprocess.check_output(
        ["git", "-C", args.repo, "diff", "--name-only", args.base, "--", args.queries_dir],
        text=True,
    ).strip().splitlines()

    with psycopg.connect(args.dsn) as conn:
        with conn.cursor() as cur:
            samples = collect_sample_ids(cur)

            if args.dedup_primitive_version:
                # Match production migration constraint UNIQUE (primitive_id, version)
                cur.execute(
                    "DELETE FROM primitive_version WHERE ctid NOT IN "
                    "(SELECT min(ctid) FROM primitive_version GROUP BY primitive_id, version)"
                )

            passed = 0
            failed: list[tuple[str, str]] = []
            errored: list[tuple[str, str]] = []

            for rel in files:
                old_txt = subprocess.check_output(
                    ["git", "-C", args.repo, "show", f"{args.base}:{rel}"], text=True
                )
                new_txt = (Path(args.repo) / rel).read_text()
                old_qs = parse_named_queries(old_txt)
                new_qs = parse_named_queries(new_txt)
                fname = Path(rel).name

                for name, new_body in new_qs.items():
                    old_body = old_qs.get(name)
                    if old_body is None or old_body == new_body:
                        continue
                    q_old = expand_sqlc_to_pg(old_body, fname, name, samples)
                    q_new = expand_sqlc_to_pg(new_body, fname, name, samples)
                    try:
                        cur.execute("SAVEPOINT sp_equiv")
                        t0 = time.perf_counter()
                        cur.execute(q_old)
                        r_old = cur.fetchall()
                        t_old = (time.perf_counter() - t0) * 1000

                        t0 = time.perf_counter()
                        cur.execute(q_new)
                        r_new = cur.fetchall()
                        t_new = (time.perf_counter() - t0) * 1000
                        cur.execute("RELEASE SAVEPOINT sp_equiv")

                        if r_old == r_new:
                            passed += 1
                            print(f"  [PASS] {fname}:{name:<42s} rows={len(r_new):<5d} old={t_old:7.2f}ms  new={t_new:7.2f}ms")
                        else:
                            failed.append((f"{fname}:{name}", f"old_rows={len(r_old)} new_rows={len(r_new)}"))
                            print(f"  [FAIL] {fname}:{name:<42s} old_rows={len(r_old)} new_rows={len(r_new)}")
                    except Exception as e:
                        cur.execute("ROLLBACK TO SAVEPOINT sp_equiv")
                        msg = str(e).splitlines()[0][:140]
                        errored.append((f"{fname}:{name}", msg))
                        print(f"  [ERR ] {fname}:{name:<42s} {msg}")

            conn.rollback()

    total = passed + len(failed) + len(errored)
    print(f"\nSUMMARY: {passed}/{total} PASSED, {len(failed)} FAILED, {len(errored)} ERRORED")
    return 0 if (len(failed) == 0 and len(errored) == 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
