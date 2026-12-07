#!/usr/bin/env python3
"""Live PostgreSQL 16 result-equivalence checker for changed sqlc queries.

Extracts every modified `-- name: ...` query between `--base` and HEAD in a
sqlc repository, expands sqlc macros (`sqlc.embed`, `sqlc.arg`, `sqlc.narg`,
`@param`, `$N`) into valid PostgreSQL 16 SQL using sample IDs discovered from
`information_schema`, and executes both `before` and `after` inside a
rolled-back transaction to verify exact row-for-row equivalence.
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
    cur.execute(
        "SELECT table_name FROM information_schema.columns "
        "WHERE table_schema = 'public' AND column_name = 'id'"
    )
    tables = [row[0] for row in cur.fetchall()]
    for tbl in tables:
        try:
            cur.execute(f'SELECT id FROM "{tbl}" LIMIT 1')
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
    if low in ("pattern", "query", "q", "search", "prefix", "label_name", "module"):
        return "'%a%'" if low == "pattern" else "'a'"
    if low.endswith("_ids") or low == "ids":
        base = low[:-4] if low.endswith("_ids") else ""
        uid = samples.get(base, ZERO_UUID)
        return f"ARRAY['{uid}'::uuid]"
    if low.endswith("_id"):
        base = low[:-3]
        uid = samples.get(base, ZERO_UUID)
        return f"'{uid}'::uuid"
    if low == "id":
        return f"'{ZERO_UUID}'::uuid"
    return f"'{ZERO_UUID}'"


def expand_sqlc_to_pg(sql: str, fname: str, samples: dict[str, str]) -> str:
    sql = re.sub(r"sqlc\.embed\(\s*(\w+)\s*\)", r"\1.*", sql)

    def repl_sqlc(m: re.Match) -> str:
        kind = m.group(1)
        name = m.group(2).strip("'\"")
        return param_value_for_name(name, samples, nullable=(kind == "narg"))

    sql = re.sub(r"sqlc\.(n?arg)\(([^)]+)\)", repl_sqlc, sql)

    def repl_at(m: re.Match) -> str:
        return param_value_for_name(m.group(1), samples, nullable=False)

    sql = re.sub(r"@([a-zA-Z_][a-zA-Z0-9_]*)", repl_at, sql)

    base_tbl = fname.replace(".sql", "")
    default_uid = samples.get(base_tbl, ZERO_UUID)

    def repl_pos(m: re.Match) -> str:
        idx = int(m.group(1))
        start = max(0, m.start() - 16)
        before = sql[start:m.start()]
        if re.search(r"\bLIMIT\s+$", before, re.I):
            return "50"
        if re.search(r"\bOFFSET\s+$", before, re.I):
            return "0"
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
    ap.add_argument("--queries-dir", required=True)
    ap.add_argument("--dsn", required=True)
    ap.add_argument(
        "--dedup-table",
        action="append",
        default=[],
        help="Optional table:col1,col2 to deduplicate inside the rolled-back tx",
    )
    args = ap.parse_args()

    files = subprocess.check_output(
        ["git", "-C", args.repo, "diff", "--name-only", args.base, "--", args.queries_dir],
        text=True,
    ).strip().splitlines()

    with psycopg.connect(args.dsn) as conn:
        with conn.cursor() as cur:
            samples = collect_sample_ids(cur)

            for spec in args.dedup_table:
                tbl, cols = spec.split(":", 1)
                col_list = ", ".join(c.strip() for c in cols.split(","))
                cur.execute(
                    f'DELETE FROM "{tbl}" WHERE ctid NOT IN '
                    f'(SELECT min(ctid) FROM "{tbl}" GROUP BY {col_list})'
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
                    q_old = expand_sqlc_to_pg(old_body, fname, samples)
                    q_new = expand_sqlc_to_pg(new_body, fname, samples)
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
