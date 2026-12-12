#!/usr/bin/env python3
"""End-to-end BEFORE vs AFTER benchmark for BSBM Explore queries:
  - Copies a real slice of BSBM 100M (product.nr <= max_products) from localhost:5433/bsbm_100m
    into isolated Docker Postgres (127.0.0.1:15441/bsbm_flink) — never modifies bsbm_100m.
  - Compiles all 10 joined BSBM Explore queries through `flink-workload`.
  - Creates indexed base tables (BEFORE) and Flink-materialized sink tables + backfill (AFTER).
  - Verifies exact row-count equivalence and benchmarks median EXPLAIN (ANALYZE, BUFFERS)
    latency & shared buffer hits across 20 runs per query.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import statistics
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(REPO_ROOT / "tools"))

import compile_bsbm_flink as cbf  # noqa: E402
import pg_workload_opt as pwo  # noqa: E402
import run_e2e_test as e2e  # noqa: E402

DST_ENV = {**os.environ, "PGPASSWORD": "postgres"}
DST_ARGS = ["-h", "127.0.0.1", "-p", "15441", "-U", "postgres", "-d", "bsbm_flink"]


def psql(sql: str) -> str:
    p = subprocess.run(
        ["psql", *DST_ARGS, "-v", "ON_ERROR_STOP=1", "-At", "-c", sql],
        env=DST_ENV, text=True, capture_output=True, check=True,
    )
    return p.stdout.strip()


def psql_exec(sql: str) -> None:
    p = subprocess.run(
        ["psql", *DST_ARGS, "-v", "ON_ERROR_STOP=1"],
        input=sql, env=DST_ENV, text=True, capture_output=True,
    )
    if p.returncode != 0:
        raise RuntimeError(f"psql failed (rc={p.returncode}):\nSTDERR: {p.stderr}\nSQL:\n{sql}")


def explain_analyze_ms(sql: str, runs: int = 15) -> tuple[float, int, int]:
    """Run EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) `runs` times; return (median_ms, median_bufs, actual_rows)."""
    # Warmup
    psql(f"EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) {sql}")
    times, bufs, rows = [], [], 0
    for _ in range(runs):
        raw = psql(f"EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) {sql}")
        plan = json.loads(raw)[0]
        times.append(float(plan["Execution Time"]))
        pnode = plan["Plan"]
        rows = int(pnode.get("Actual Rows", 0))
        bufs.append(int(pnode.get("Shared Hit Blocks", 0)) + int(pnode.get("Shared Read Blocks", 0)))
    return statistics.median(times), int(statistics.median(bufs)), rows


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-products", type=int, default=1000)
    ap.add_argument("--runs", type=int, default=15)
    ap.add_argument("--event-time", action="store_true", help="Enable appendStream + event-time temporal joins (FOR SYSTEM_TIME AS OF)")
    args = ap.parse_args()

    # 1. Seed real BSBM slice into isolated Docker Postgres + standard base indexes
    e2e.copy_bsbm_slice(args.max_products)
    if args.event_time:
        # Align historical BSBM event times (validfrom / reviewdate) with dimension publishdate
        # so event-time temporal joins `FOR SYSTEM_TIME AS OF` match every dimension version!
        print("[event-time] Aligning offer.validfrom & review.reviewdate >= dimension publishdate (event-time compliant)...")
        psql_exec("""
UPDATE offer SET validfrom = GREATEST(validfrom, TIMESTAMP '2008-01-01 00:00:00');
UPDATE review SET reviewdate = GREATEST(reviewdate, TIMESTAMP '2008-01-01 00:00:00');
""")
    print("[index] Creating standard B-tree indexes on base BSBM tables (fair BEFORE baseline)...")
    psql_exec("""
CREATE INDEX idx_pfp_feat_prod ON productfeatureproduct (productfeature, product);
CREATE INDEX idx_ptp_type_prod ON producttypeproduct (producttype, product);
CREATE INDEX idx_prod_pnum1 ON product (propertynum1);
CREATE INDEX idx_prod_pnum2 ON product (propertynum2);
CREATE INDEX idx_offer_prod_validto ON offer (product, validto);
CREATE INDEX idx_offer_vendor ON offer (vendor);
CREATE INDEX idx_review_prod_lang_date ON review (product, language, reviewdate DESC);
CREATE INDEX idx_review_person ON review (person);
ANALYZE;
""")

    # 2. Pick real, populated BSBM parameter values from the seeded slice
    pt_row = psql("""
SELECT ptp.producttype, pfp1.productfeature, pfp2.productfeature
FROM producttypeproduct ptp
JOIN productfeatureproduct pfp1 ON pfp1.product = ptp.product
JOIN productfeatureproduct pfp2 ON pfp2.product = ptp.product AND pfp2.productfeature <> pfp1.productfeature
GROUP BY ptp.producttype, pfp1.productfeature, pfp2.productfeature
HAVING count(*) >= 5
ORDER BY count(*) DESC LIMIT 1""")
    pt_id, pf1_id, pf2_id = [int(x) for x in pt_row.split("|")]
    pf3_id = int(psql(f"SELECT productfeature FROM productfeatureproduct WHERE productfeature NOT IN ({pf1_id}, {pf2_id}) LIMIT 1"))
    prod_id = int(psql("SELECT r.product FROM review r WHERE r.language = 'en' GROUP BY r.product HAVING count(*) >= 5 ORDER BY count(*) DESC LIMIT 1"))
    offer_prod_id = int(psql("SELECT o.product FROM offer o JOIN vendor v ON o.vendor = v.nr WHERE v.country = 'US' AND o.deliverydays <= 3 GROUP BY o.product ORDER BY count(*) DESC LIMIT 1"))
    review_id = int(psql("SELECT nr FROM review LIMIT 1"))
    offer_id = int(psql("SELECT nr FROM offer LIMIT 1"))
    print(f"[params] pt={pt_id}, pf1={pf1_id}, pf2={pf2_id}, pf3={pf3_id}, prod={prod_id}, offer_prod={offer_prod_id}, review={review_id}, offer={offer_id}")

    # 3. Compile raw BSBM Explore stock-sql queries via `flink-workload`
    q_nrs = [1, 2, 3, 4, 5, 7, 8, 9, 10, 12]
    raw_sqls, param_sqls, names = {}, [], []
    for nr in q_nrs:
        raw = (REPO_ROOT / f"bench/bsbm-vertx/queries/stock-sql/query{nr}.txt").read_text().strip()
        seen = {}
        def repl(m):
            k = m.group(1)
            if k not in seen:
                seen[k] = f"${len(seen) + 1}"
            return seen[k]
        psql_txt = re.sub(r"\$\$@([^@]+)@\$\$", repl, raw)
        names.append(f"Q{nr}")
        param_sqls.append(psql_txt)
        raw_sqls[f"Q{nr}"] = psql_txt

    mapping = cbf.build_bsbm_streaming_mapping(
        offer_append=args.event_time,
        review_append=args.event_time,
    )
    config = {
        "sinkPrefix": "bsbm_mat_", "allowUpsertAgg": True, "allowStreamToStreamJoin": True,
        "allowMutableDrive": True, "exactCurrentState": False, "mergeDisjunctiveFilters": True,
        "pushTopN": True, "source": "postgres-cdc", "pgHost": "postgres", "pgPort": 5432,
        "pgUser": "postgres", "pgPassword": "postgres", "pgDatabase": "bsbm_flink", "pgSchema": "public",
        "postgresCdc": {"slotPrefix": "bsbm_cdc_", "publication": "bsbm_pub", "changelogMode": "all"},
        "jdbc": {"url": "jdbc:postgresql://postgres:5432/bsbm_flink", "properties": {"username": "postgres", "password": "postgres"}},
        "residualDialect": "plain", "target": "postgres",
    }
    res = cbf.invoke_flink_workload({"mapping": mapping, "sqlQueries": param_sqls, "config": config, "queryNames": names})
    print(f"\n[flink-workload] mode={'EVENT-TIME TEMPORAL' if args.event_time else 'REGULAR STREAM JOIN'} | sinks={res.get('dagSinks')} | nodes={res.get('dagNodes')}")
    for s in res.get("sinkSummaries", []):
        print(f"  {s['tableName']:12s} | {s['stateClass']:22s} | changelog={s['changelog']:10s} | tempJoins={s['temporalJoins']} | regJoins={s['streamJoinCount']} | estStateRows={s['estimatedRegularJoinStateRows']:>10,d} | PK={s['primaryKey']}")

    # 4. Create materialized sink tables & backfill them with `backfillSqls`
    print(f"[mat] Creating {len(res['targetSinkDDLs'])} materialized sink tables and backfilling...")
    psql_exec("DROP TABLE IF EXISTS " + ", ".join(f"bsbm_mat_{i}" for i in range(12)) + " CASCADE;")
    for ddl in res["targetSinkDDLs"]:
        psql_exec(ddl)
    for bf in res["backfillSqls"]:
        psql_exec(bf + ";")
    # Add GIN indexes on generated array columns (standard PG indexing for ARRAY_AGG sinks)
    psql_exec("""
CREATE INDEX IF NOT EXISTS idx_mat0_feat_gin ON bsbm_mat_0 USING GIN (__arr_productfeatureproduct_productfeature);
CREATE INDEX IF NOT EXISTS idx_mat0_type_gin ON bsbm_mat_0 USING GIN (__arr_producttypeproduct_producttype);
CREATE INDEX IF NOT EXISTS idx_mat2_feat_gin ON bsbm_mat_2 USING GIN (__arr_productfeatureproduct_productfeature);
ANALYZE;
""")

    # Parameter substitutions per query
    param_bindings: dict[str, list[tuple[str, str]]] = {
        "Q1": [("$1", str(pt_id)), ("$2", "100"), ("$3", str(pf1_id)), ("$4", str(pf2_id))],
        "Q2": [("$1", str(prod_id))],
        "Q3": [("$1", str(pt_id)), ("$2", "100"), ("$3", "1500"), ("$4", str(pf1_id)), ("$5", str(pf2_id))],
        "Q4": [("$1", str(pt_id)), ("$2", str(pf1_id)), ("$3", "100"), ("$4", str(pf2_id)), ("$5", "100"), ("$6", str(pf3_id))],
        "Q5": [("$1", str(prod_id))],
        "Q7": [("$1", str(prod_id)), ("$2", "TIMESTAMP '2008-06-20 00:00:00'")],
        "Q8": [("$1", str(prod_id))],
        "Q9": [("$1", str(review_id))],
        "Q10": [("$1", str(offer_prod_id)), ("$2", "TIMESTAMP '2008-06-20 00:00:00'")],
        "Q12": [("$1", str(offer_id))],
    }

    def bind(sql: str, subs: list[tuple[str, str]]) -> str:
        # Replace highest $N first so $10 doesn't collide with $1
        out = sql
        for k, v in sorted(subs, key=lambda x: -len(x[0])):
            out = out.replace(k, v)
        return out

    print("\n" + "=" * 96)
    print(f"{'Query':6s} | {'BEFORE (ms)':>11s} | {'AFTER (ms)':>10s} | {'Speedup':>8s} | {'Bufs B->A':>15s} | {'Rows B==A':>10s}")
    print("-" * 96)
    tot_b, tot_a = 0.0, 0.0
    for nm, rq in zip(names, res["residualQueries"]):
        subs = param_bindings[nm]
        q_before = bind(raw_sqls[nm], subs)
        q_after = bind(rq, subs)
        tb, bb, rb = explain_analyze_ms(q_before, args.runs)
        ta, ba, ra = explain_analyze_ms(q_after, args.runs)
        tot_b += tb
        tot_a += ta
        match = f"{rb}=={ra}" if rb == ra else f"{rb}!={ra}"
        print(f"{nm:6s} | {tb:11.3f} | {ta:10.3f} | {tb/ta:7.2f}x | {bb:6d} -> {ba:<6d} | {match:>10s}")
    print("-" * 96)
    print(f"{'TOTAL':6s} | {tot_b:11.3f} | {tot_a:10.3f} | {tot_b/tot_a:7.2f}x |")
    print("=" * 96)


if __name__ == "__main__":
    main()
