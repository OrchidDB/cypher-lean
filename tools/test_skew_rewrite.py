#!/usr/bin/env python3
"""End-to-end test: gather data-skew statistics -> rewrite queries via cypher-lean -> verify SQL equivalence."""

from __future__ import annotations

import collections
import sqlite3
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import sexp  # noqa: E402


def build_skewed_sqlite(db_path: Path) -> None:
    conn = sqlite3.connect(db_path)
    cur = conn.cursor()
    cur.executescript("""
        CREATE TABLE tenants (id INTEGER PRIMARY KEY, name TEXT);
        CREATE TABLE coupons (id INTEGER PRIMARY KEY, code TEXT);
        CREATE TABLE orders (id INTEGER PRIMARY KEY, tenant_id INTEGER, coupon_id INTEGER, amount INTEGER);
    """)
    cur.executemany("INSERT INTO tenants VALUES (?, ?)", [(i, f"tenant_{i}") for i in range(1, 201)])
    cur.executemany("INSERT INTO coupons VALUES (?, ?)", [(i, f"CODE{i}") for i in range(1, 51)])

    orders = []
    oid = 1
    # Heavy hitter #1: tenant_id = 1 (2500 rows = 50%)
    for i in range(2500):
        coupon = None if i % 5 < 3 else ((i % 50) + 1)  # 60% NULL
        orders.append((oid, 1, coupon, 100 + (i % 20)))
        oid += 1
    # Heavy hitter #2: tenant_id = 2 (500 rows = 10%)
    for i in range(500):
        coupon = None if i % 5 < 3 else ((i % 50) + 1)
        orders.append((oid, 2, coupon, 200 + (i % 20)))
        oid += 1
    # Uniform cold tail: tenant_id 3..200 (1950 rows)
    for i in range(1950):
        tid = 3 + (i % 198)
        coupon = None if i % 5 < 3 else ((i % 50) + 1)
        orders.append((oid, tid, coupon, 50 + (i % 10)))
        oid += 1
    # 50 NULL tenant_id rows to verify 3VL NULL-group preservation!
    for i in range(50):
        orders.append((oid, None, None, 10))
        oid += 1

    cur.executemany("INSERT INTO orders VALUES (?, ?, ?, ?)", orders)
    conn.commit()
    conn.close()


def mapping_doc() -> dict:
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
        ],
        "nodes": [
            {"label": "Tenant", "table": "tenants", "key": ["id"], "properties": [["id", "id"], ["name", "name"]]},
            {"label": "Order", "table": "orders", "key": ["id"], "properties": [["id", "id"], ["tenant_id", "tenant_id"], ["amount", "amount"]]},
        ],
        "edges": [],
    }


def main() -> int:
    bin_path = ROOT / ".lake" / "build" / "bin" / "cypher-lean"
    if not bin_path.exists():
        raise RuntimeError(f"missing binary {bin_path}; run `make build` first")

    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        db_path = tmp_dir / "skew.db"
        stats_path = tmp_dir / "stats.sexp"
        build_skewed_sqlite(db_path)

        # 1. Gather skew statistics from SQLite
        gather = subprocess.run(
            [
                sys.executable,
                str(ROOT / "tools" / "gather_skew_stats.py"),
                "--sqlite",
                str(db_path),
                "--format",
                "sexpr",
                "--out",
                str(stats_path),
                "--report",
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        print(gather.stderr)
        assert "orders.tenant_id" in gather.stderr, "Expected orders.tenant_id in skew report"
        assert "orders.coupon_id" in gather.stderr, "Expected orders.coupon_id in skew report"
        assert "skewJoinSplit / skewAggSplit" in gather.stderr
        assert "nullSkewJoinFilter" in gather.stderr

        stats_obj = sexp.loads(stats_path.read_text(encoding="utf-8"))

        # 2. Rewrite SQL queries via `cypher-lean --pg-opt` with statistics + skewRewrite=true
        queries = [
            ("skewJoinSplit", "SELECT o.id, t.name FROM orders o JOIN tenants t ON o.tenant_id = t.id"),
            ("skewAggSplit", "SELECT o.tenant_id, COUNT(*) AS cnt FROM orders o GROUP BY o.tenant_id"),
            ("nullSkewJoinFilter", "SELECT o.id, c.code FROM orders o JOIN coupons c ON o.coupon_id = c.id"),
        ]
        req = {
            "mapping": mapping_doc(),
            "statistics": stats_obj,
            "skewRewrite": True,
            "queries": [sql for _, sql in queries],
        }
        proc = subprocess.run(
            [str(bin_path), "--pg-opt"],
            input=sexp.dumps(req),
            capture_output=True,
            text=True,
            check=True,
        )
        resp = sexp.loads(proc.stdout)
        results = resp["results"]
        assert len(results) == len(queries)

        conn = sqlite3.connect(db_path)
        for (label, orig_sql), res in zip(queries, results):
            assert res["ok"], f"{label} failed: {res}"
            rewritten = res["sql"]
            print(f"--- {label} ---")
            print(f"BEFORE: {orig_sql}")
            print(f"AFTER:  {rewritten}\n")

            if label == "skewJoinSplit":
                assert "UNION ALL" in rewritten, f"Expected UNION ALL in {label}: {rewritten}"
                assert "= 1" in rewritten and "= 2" in rewritten, f"Expected hot keys 1 & 2: {rewritten}"
            elif label == "skewAggSplit":
                assert "UNION ALL" in rewritten, f"Expected UNION ALL in {label}: {rewritten}"
                assert "IS NULL" in rewritten, f"Expected 3VL IS NULL guard in cold agg branch: {rewritten}"
            elif label == "nullSkewJoinFilter":
                assert "IS NOT NULL" in rewritten, f"Expected IS NOT NULL pre-filter: {rewritten}"

            # Execute BOTH queries against SQLite and verify exact multiset equality!
            # (PlainPg wraps UNION ALL branches in `(SELECT ...) UNION ALL (SELECT ...)`;
            # SQLite prefers `SELECT * FROM (SELECT ...) UNION ALL SELECT * FROM (SELECT ...)`.)
            sqlite_rewritten = rewritten
            if "\nUNION ALL\n" in rewritten:
                a, b = rewritten.split("\nUNION ALL\n", 1)
                sqlite_rewritten = f"SELECT * FROM {a}\nUNION ALL\nSELECT * FROM {b}"
            orig_rows = collections.Counter(conn.execute(orig_sql).fetchall())
            rewritten_rows = collections.Counter(conn.execute(sqlite_rewritten).fetchall())
            assert orig_rows == rewritten_rows, (
                f"{label} multiset mismatch! orig={len(orig_rows)} rewritten={len(rewritten_rows)}"
            )
            print(f"  [VERIFIED] Exact multiset match on SQLite ({sum(orig_rows.values())} rows)\n")

        # 3. Also test Cypher CLI with `--statistics ... --skew-rewrite --emit sql`
        mapping_path = tmp_dir / "mapping.sexp"
        mapping_path.write_text(sexp.dumps(mapping_doc()), encoding="utf-8")
        cypher_q = "MATCH (o:Order), (t:Tenant) WHERE o.tenant_id = t.id RETURN o.id, t.name"
        cproc = subprocess.run(
            [
                str(bin_path),
                str(mapping_path),
                "--statistics",
                str(stats_path),
                "--skew-rewrite",
                "--emit",
                "sql",
            ],
            input=cypher_q,
            capture_output=True,
            text=True,
            check=True,
        )
        print("--- Cypher CLI --statistics --skew-rewrite ---")
        print(f"CYPHER: {cypher_q}")
        print(f"SQL:    {cproc.stdout.strip()}\n")
        assert "UNION ALL" in cproc.stdout, f"Expected UNION ALL in Cypher skew rewrite: {cproc.stdout}"
        conn.close()

    print("ALL SKEW GATHERING & REWRITE TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
