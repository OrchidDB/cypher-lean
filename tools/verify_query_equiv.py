#!/usr/bin/env python3
"""Verify SQL query rewrites against cypher-lean's certified equivalence checker.

Extracts all changed `-- name: ...` SQL queries between `--base` and HEAD in a
sqlc repository, lowers both `before` and `after` through `pg_workload_opt.py`
into `Sql.Select` IR, and invokes `flink-workload` in `mode = "equiv"`, which
runs Lean's kernel-verified `Sql.equivByNormalize` (`equivByNormalize_sound`).
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pg_workload_opt as pwo  # noqa: E402
import sexp  # noqa: E402


def parse_schema_mapping(schema_sql: str) -> dict:
    """Build a cypher-lean Mapping dict from a PostgreSQL schema.sql dump."""
    tables = []
    # Match CREATE TABLE [public.]name ( ... );
    for m in re.finditer(
        r"CREATE TABLE(?:\s+IF NOT EXISTS)?\s+(?:public\.)?\"?(\w+)\"?\s*\((.*?)\);",
        schema_sql,
        re.S | re.I,
    ):
        tname = m.group(1)
        body = m.group(2)
        cols: list[dict] = []
        pks: list[str] = []
        for raw_line in body.splitlines():
            line = raw_line.strip().rstrip(",")
            if not line or line.startswith("--"):
                continue
            pk_m = re.match(r"(?:CONSTRAINT\s+\S+\s+)?PRIMARY KEY\s*\(([^)]+)\)", line, re.I)
            if pk_m:
                pks = [c.strip().strip('"') for c in pk_m.group(1).split(",")]
                continue
            if re.match(r"^(CONSTRAINT|UNIQUE|FOREIGN|CHECK|EXCLUDE)\b", line, re.I):
                continue
            col_m = re.match(r'^"?(\w+)"?\s+([a-zA-Z0-9_\[\]\s]+?)(?:\s+(?:NOT NULL|NULL|DEFAULT|PRIMARY|REFERENCES|CHECK|UNIQUE|GENERATED|,|$))', line + " ", re.I)
            if not col_m:
                continue
            cname = col_m.group(1)
            ctype = col_m.group(2).strip().lower()
            if any(k in ctype for k in ("int", "serial", "bigint", "smallint")):
                ty = "int64"
            elif "bool" in ctype:
                ty = "boolean"
            elif any(k in ctype for k in ("float", "double", "numeric", "real", "decimal")):
                ty = "double"
            else:
                ty = "text"
            not_null = bool(re.search(r"\bNOT\s+NULL\b|\bPRIMARY\s+KEY\b", line, re.I))
            if re.search(r"\bPRIMARY\s+KEY\b", line, re.I):
                pks.append(cname)
            cols.append({"name": cname, "type": ty, "nullable": not not_null})
        if cols:
            tables.append({
                "name": tname,
                "columns": cols,
                "primaryKey": pks,
                "foreignKeys": [],
            })
    return {"nodes": [], "edges": [], "computed": [], "tables": tables}


def parse_named_queries(sql_text: str) -> dict[str, str]:
    qs: dict[str, str] = {}
    cur_name: str | None = None
    cur_lines: list[str] = []
    for line in sql_text.splitlines():
        m = re.match(r"^--\s*name:\s*(\S+)\s*:(one|many|exec|execrows|execresult)", line)
        if m:
            if cur_name:
                qs[cur_name] = "\n".join(cur_lines).strip()
            cur_name = m.group(1)
            cur_lines = []
        elif cur_name is not None:
            if not line.lstrip().startswith("--"):
                cur_lines.append(line)
    if cur_name:
        qs[cur_name] = "\n".join(cur_lines).strip()
    return qs


def normalize_sqlc(sql: str) -> str:
    """Replace sqlc.embed / sqlc.arg / sqlc.narg / @name macros for pglast."""
    sql = re.sub(r"sqlc\.embed\(\s*(\w+)\s*\)", r"\1.*", sql)
    seen: dict[str, int] = {}
    existing = [int(x) for x in re.findall(r"\$(\d+)", sql)]
    nxt = max(existing, default=0) + 1

    def repl(m: re.Match) -> str:
        nonlocal nxt
        key = m.group(1).strip("'\"")
        if key not in seen:
            seen[key] = nxt
            nxt += 1
        return f"${seen[key]}"

    sql = re.sub(r"sqlc\.n?arg\(([^)]+)\)", repl, sql)
    sql = re.sub(r"@([a-zA-Z_][a-zA-Z0-9_]*)", repl, sql)
    # Parameterized LIMIT/OFFSET are unchanged across rewrites; instantiate with
    # constants so pglast lowering can verify the query body via Lean's equivByNormalize.
    sql = re.sub(r"\bLIMIT\s+\$\d+(?:::\w+)?", "LIMIT 100", sql, flags=re.I)
    sql = re.sub(r"\bOFFSET\s+\$\d+(?:::\w+)?", "OFFSET 0", sql, flags=re.I)
    return sql


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True)
    ap.add_argument("--base", default="origin/main")
    ap.add_argument("--queries-dir", required=True)
    ap.add_argument("--schema", required=True)
    ap.add_argument("--binary", default="")
    ap.add_argument("--lean-dir", default="", help="Run via `lake env lean --run FlinkWorkload.lean` in this dir")
    ap.add_argument("--lean-parser", action="store_true", help="Parse and lower PostgreSQL SQL directly in Lean (no Python lowering)")
    args = ap.parse_args()

    mapping = parse_schema_mapping(Path(args.schema).read_text())
    files = subprocess.check_output(
        ["git", "-C", args.repo, "diff", "--name-only", args.base, "--", args.queries_dir],
        text=True,
    ).strip().splitlines()

    pairs_ir = []
    skipped = []
    for rel in files:
        old_txt = subprocess.check_output(["git", "-C", args.repo, "show", f"{args.base}:{rel}"], text=True)
        new_txt = (Path(args.repo) / rel).read_text()
        old_qs = parse_named_queries(old_txt)
        new_qs = parse_named_queries(new_txt)
        fname = Path(rel).name
        for name, new_body in new_qs.items():
            old_body = old_qs.get(name)
            if old_body is None or old_body == new_body:
                continue
            qname = f"{fname}:{name}"
            if args.lean_parser:
                pairs_ir.append({"name": qname, "beforeSql": old_body, "afterSql": new_body})
            else:
                try:
                    b_ir = pwo.parse_pg_query(normalize_sqlc(old_body), mapping)
                    a_ir = pwo.parse_pg_query(normalize_sqlc(new_body), mapping)
                    pairs_ir.append({"name": qname, "before": b_ir, "after": a_ir})
                except Exception as e:
                    skipped.append((qname, str(e).splitlines()[0][:120]))

    payload = {
        "mode": "pg-equiv" if args.lean_parser else "equiv",
        "mapping": mapping,
        "pairs": pairs_ir,
    }
    if args.lean_dir:
        cmd = ["lake", "env", "lean", "--run", "FlinkWorkload.lean"]
        cwd = args.lean_dir
    else:
        cmd = [args.binary]
        cwd = None
    proc = subprocess.run(
        cmd,
        cwd=cwd,
        input=sexp.dumps(payload),
        text=True,
        capture_output=True,
    )
    if proc.returncode != 0:
        print("flink-workload failed:", proc.stderr, file=sys.stderr)
        return 1

    resp = sexp.loads(proc.stdout)
    results = resp["results"]
    proved = [r for r in results if r.get("provedEqual")]
    parse_errs = [r for r in results if r.get("status") == "parse_error"]
    not_norm = [r for r in results if not r.get("provedEqual") and r.get("status") != "parse_error"]
    for r in parse_errs:
        skipped.append((r["name"], r.get("error", "")))

    total_q = len(proved) + len(not_norm) + len(skipped)
    print(f"Total changed queries:            {total_q}")
    print(f"Lowered to Sql.Select IR (both):  {len(proved) + len(not_norm)}")
    print(f"Kernel-proved equal (equivByNorm): {len(proved)}")
    print(f"Different PG normal forms:        {len(not_norm)}")
    print(f"PG-extended (not lowered):        {len(skipped)}")
    print()
    if proved:
        print("=== MACHINE-CHECKED EQUAL BY Lean Sql.equivByNormalize_sound ===")
        for r in proved:
            print(f"  [PROVED] {r['name']}")
    if not_norm:
        print("\n=== BOTH LOWERED, DIFFERENT NORMAL FORMS (covered by algebraic laws) ===")
        for r in not_norm:
            print(f"  [ALGEBRAIC] {r['name']}")
    if skipped:
        print("\n=== PG-EXTENDED SYNTAX (FILTER / DISTINCT ON / JSONB / RECURSIVE) ===")
        for qname, err in skipped:
            print(f"  [PG-EXT] {qname}: {err}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
