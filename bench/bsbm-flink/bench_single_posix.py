#!/usr/bin/env python3
"""Head-to-head single-node local BSBM benchmark:
  1. Postgres Base Tables (indexed, stock BSBM SQL)
  2. Postgres + Flink Materialized Views (`flink-workload` compiled MVs + backfill + GIN/B-tree indexes + live CDC upserts)
  3. Single-Node Verified Multi-Layout POSIX Engine (`single-posix-bench`):
     - Clustered CoW B+Trees (`PosixBTree`, real `pwrite`/`pread`/`fsync`/atomic `.meta` rename)
     - 64-bit Roaring-Bitmap GIN Indexes (`PosixRoaringGin`)
     - Label-Pre-Sorted Hot Narrow Columnar Strip (`PosixColumnarStrip`)
     - Duplicated query-shaped covering projections (including pre-materialized Q5 Top-5, pre-sorted Q8/Q10)
     - Real cold-disk recovery verification (close all fds, drop caches, reopen from POSIX disk via `pread`)
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(REPO_ROOT / "tools"))

import bench_dist_lean as bdl  # noqa: E402
import compile_bsbm_flink as cbf  # noqa: E402


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src-db", default="bsbm_100m")
    ap.add_argument("--dst-db", default="bsbm_single_posix_bench")
    ap.add_argument("--port", type=int, default=5432)
    ap.add_argument("--max-products", type=int, default=2000)
    ap.add_argument("--cdc-offers", type=int, default=5000)
    ap.add_argument("--runs", type=int, default=15)
    ap.add_argument("--clients", type=int, default=8)
    ap.add_argument("--duration-ms", type=int, default=2000)
    args = ap.parse_args()

    lean_bin = REPO_ROOT / ".lake/build/bin/single-posix-bench"
    if not lean_bin.exists():
        raise FileNotFoundError(f"Build {lean_bin} first with lake build single-posix-bench")

    print(f"[1/6] Copying real BSBM slice (product.nr <= {args.max_products}) from {args.src_db} -> {args.dst_db}...")
    counts = bdl.copy_slice_to_local_db(args.src_db, args.dst_db, args.max_products, port=args.port)
    total_slice_rows = sum(counts.values())
    print(f"      Slice rows: {total_slice_rows:,}")

    pt_row = bdl.run_psql(args.dst_db, """
SELECT ptp.producttype, pfp1.productfeature, pfp2.productfeature
FROM producttypeproduct ptp
JOIN productfeatureproduct pfp1 ON pfp1.product = ptp.product
JOIN productfeatureproduct pfp2 ON pfp2.product = ptp.product AND pfp2.productfeature <> pfp1.productfeature
GROUP BY ptp.producttype, pfp1.productfeature, pfp2.productfeature
HAVING count(*) >= 5
ORDER BY count(*) DESC LIMIT 1;""", port=args.port)
    pt_id, pf1_id, pf2_id = [int(x) for x in pt_row.split("|")]
    pf3_id = int(bdl.run_psql(args.dst_db, f"SELECT productfeature FROM productfeatureproduct WHERE productfeature NOT IN ({pf1_id}, {pf2_id}) LIMIT 1;", port=args.port))
    prod_id = int(bdl.run_psql(args.dst_db, "SELECT r.product FROM review r WHERE r.language = 'en' GROUP BY r.product HAVING count(*) >= 5 ORDER BY count(*) DESC LIMIT 1;", port=args.port))
    offer_prod_id = int(bdl.run_psql(args.dst_db, "SELECT o.product FROM offer o JOIN vendor v ON o.vendor = v.nr WHERE v.country = 'US' AND o.deliverydays <= 3 GROUP BY o.product ORDER BY count(*) DESC LIMIT 1;", port=args.port))
    review_id = int(bdl.run_psql(args.dst_db, "SELECT nr FROM review LIMIT 1;", port=args.port))
    offer_id = int(bdl.run_psql(args.dst_db, "SELECT nr FROM offer LIMIT 1;", port=args.port))
    cutoff_ms = int(bdl.run_psql(args.dst_db, "SELECT (EXTRACT(EPOCH FROM TIMESTAMP '2008-06-20 00:00:00') * 1000)::bigint;", port=args.port))

    print("[2/6] Compiling BSBM Explore queries through `flink-workload`...")
    raw_sqls, param_sqls, names = {}, [], []
    for nr in bdl.Q_NRS:
        raw = (REPO_ROOT / f"bench/bsbm-vertx/queries/stock-sql/query{nr}.txt").read_text().strip()
        seen: dict[str, str] = {}
        def repl(m):
            k = m.group(1)
            if k not in seen:
                seen[k] = f"${len(seen) + 1}"
            return seen[k]
        psql_txt = re.sub(r"\$\$@([^@]+)@\$\$", repl, raw)
        names.append(f"Q{nr}")
        param_sqls.append(psql_txt)
        raw_sqls[f"Q{nr}"] = psql_txt

    mapping = cbf.build_bsbm_streaming_mapping(offer_append=False, review_append=False)
    config = {
        "sinkPrefix": "bsbm_mat_", "allowUpsertAgg": True, "allowStreamToStreamJoin": True,
        "allowMutableDrive": True, "exactCurrentState": False, "mergeDisjunctiveFilters": True,
        "pushTopN": True, "source": "postgres-cdc", "pgHost": "localhost", "pgPort": args.port,
        "pgUser": "postgres", "pgPassword": "", "pgDatabase": args.dst_db, "pgSchema": "public",
        "postgresCdc": {"slotPrefix": "bsbm_cdc_", "publication": "bsbm_pub", "changelogMode": "all"},
        "jdbc": {"url": f"jdbc:postgresql://localhost:{args.port}/{args.dst_db}", "properties": {"username": "postgres", "password": ""}},
        "residualDialect": "plain", "target": "postgres",
    }
    res = cbf.invoke_flink_workload({"mapping": mapping, "sqlQueries": param_sqls, "config": config, "queryNames": names})

    print("[3/6] Benchmarking Postgres Flink-MV backfill + BTree/GIN indexes + live CDC upserts...")
    bdl.run_psql(args.dst_db, "DROP TABLE IF EXISTS " + ", ".join(f"bsbm_mat_{i}" for i in range(12)) + " CASCADE;", port=args.port)
    t_mv0 = time.perf_counter()
    for ddl in res["targetSinkDDLs"]:
        bdl.run_psql(args.dst_db, ddl, port=args.port)
    for bf in res["backfillSqls"]:
        bdl.run_psql(args.dst_db, bf + ";", port=args.port)
    bdl.run_psql(args.dst_db, """
CREATE INDEX IF NOT EXISTS idx_mat0_feat_gin ON bsbm_mat_0 USING GIN (__arr_productfeatureproduct_productfeature);
CREATE INDEX IF NOT EXISTS idx_mat0_type_gin ON bsbm_mat_0 USING GIN (__arr_producttypeproduct_producttype);
CREATE INDEX IF NOT EXISTS idx_mat2_feat_gin ON bsbm_mat_2 USING GIN (__arr_productfeatureproduct_productfeature);
ANALYZE;
""", port=args.port)
    pg_mv_build_ms = (time.perf_counter() - t_mv0) * 1000.0

    cdc_upsert_sql = f"""
    INSERT INTO bsbm_mat_9 (nr, __t2_nr, __t1_nr, __t1_label, __t2_label, __t2_homepage, offerwebpage, price, deliverydays, validto)
    SELECT 900000000 + row_number() OVER (), v.nr, p.nr, p.label, v.label, v.homepage, o.offerwebpage, o.price, o.deliverydays, o.validto
    FROM (SELECT * FROM offer LIMIT {args.cdc_offers}) o
    JOIN product p ON o.product = p.nr
    JOIN vendor v ON o.vendor = v.nr
    ON CONFLICT (nr) DO UPDATE SET price = EXCLUDED.price, deliverydays = EXCLUDED.deliverydays;
    DELETE FROM bsbm_mat_9 WHERE nr >= 900000000;
    """
    t_cdc0 = time.perf_counter()
    bdl.run_psql(args.dst_db, cdc_upsert_sql, port=args.port)
    pg_cdc_ms = (time.perf_counter() - t_cdc0) * 1000.0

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
        out = sql
        for k, v in sorted(subs, key=lambda x: -len(x[0])):
            out = out.replace(k, v)
        return out

    pg_base_res: dict[str, tuple[float, int]] = {}
    pg_mv_res: dict[str, tuple[float, int]] = {}
    mv_queries_by_nr: dict[int, str] = {}
    print("[4/6] Benchmarking Postgres Base vs Postgres Flink-MV latency & concurrent QPS...")
    for nr, nm, rq in zip(bdl.Q_NRS, names, res["residualQueries"]):
        subs = param_bindings[nm]
        qb = bind(raw_sqls[nm], subs)
        qa = bind(rq, subs)
        mv_queries_by_nr[nr] = qa
        pg_base_res[nm] = bdl.explain_analyze_ms(args.dst_db, qb, args.runs, port=args.port)
        pg_mv_res[nm] = bdl.explain_analyze_ms(args.dst_db, qa, args.runs, port=args.port)

    pg_conc_total, pg_conc_ms, pg_conc_qps = bdl.bench_pg_concurrent_qps(
        args.dst_db, mv_queries_by_nr, args.clients, args.duration_ms / 1000.0, port=args.port
    )

    with tempfile.TemporaryDirectory(prefix="bsbm_single_posix_") as tmpdir:
        tmp = Path(tmpdir)
        data_dir = tmp / "data"
        store_dir = tmp / "store"
        store_dir.mkdir(parents=True, exist_ok=True)
        print("[5/6] Exporting slice to TSV and running Single-Node Multi-Layout POSIX Engine...")
        bdl.export_tsv_for_lean(args.dst_db, data_dir, args.cdc_offers, port=args.port)
        params_arg = f"{pt_id},{pf1_id},{pf2_id},{pf3_id},{prod_id},{offer_prod_id},{review_id},{offer_id},{cutoff_ms}"
        cmd = [
            str(lean_bin),
            "--data-dir", str(data_dir),
            "--store-dir", str(store_dir),
            "--runs", str(args.runs),
            "--clients", str(args.clients),
            "--duration-ms", str(args.duration_ms),
            "--params", params_arg,
        ]
        p = subprocess.run(cmd, text=True, capture_output=True)
        if p.returncode != 0:
            raise RuntimeError(f"single-posix-bench failed (rc={p.returncode}):\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}")
        lean_json = None
        for line in p.stdout.splitlines():
            if line.startswith("RESULT_JSON:"):
                lean_json = json.loads(line[len("RESULT_JSON:"):])
        if lean_json is None:
            raise RuntimeError(f"No RESULT_JSON line found:\n{p.stdout}")

    print("\n" + "=" * 118)
    print(f"SINGLE-NODE MULTI-LAYOUT POSIX BENCHMARK (product.nr <= {args.max_products}, {total_slice_rows:,} rows)")
    print("  Layouts: Clustered CoW B+Trees + 64-bit Roaring-Bitmap GIN + Label-Pre-Sorted Hot Columnar Strip + Q5 Top-5 MV")
    print("=" * 118)
    print("\n--- 1. Durable On-Disk MV Write (B+Trees + Roaring GIN + Columnar Strip + fsync) & Cold Disk Recovery ---")
    print(f"  Postgres Flink-MV Backfill + BTree/GIN : {pg_mv_build_ms:9.2f} ms  ({total_slice_rows / (pg_mv_build_ms / 1000.0):>11,.0f} rows/s)")
    print(f"  Lean POSIX Multi-Layout Build + fsync  : {lean_json['ingest_ms']:9.2f} ms  ({lean_json['ingest_rows_per_sec']:>11,.0f} rows/s)  [{pg_mv_build_ms / max(lean_json['ingest_ms'], 0.001):.2f}x vs PG]")
    print(f"    -> Real POSIX on-disk files          : {lean_json['disk_bytes']:,} bytes across {lean_json['btree_pages']:,} checksummed CoW pages")
    print(f"  Postgres Live CDC Upsert ({args.cdc_offers:,} rows)  : {pg_cdc_ms:9.2f} ms  ({args.cdc_offers / (pg_cdc_ms / 1000.0):>11,.0f} rows/s)")
    print(f"  Lean POSIX CoW BTree CDC ({args.cdc_offers:,} rows)  : {lean_json['cdc_ms']:9.2f} ms  ({lean_json['cdc_rows_per_sec']:>11,.0f} rows/s)  [{pg_cdc_ms / max(lean_json['cdc_ms'], 0.001):.2f}x vs PG]")
    print(f"  Cold POSIX Disk Reopen + Recovery Test : cold_recovery_ok={lean_json['cold_recovery_ok']}, reopen+verify={lean_json['cold_recovery_ms']:.2f} ms")

    print("\n--- 2. Single-Client Median Query Latency (ms) & Exact Row Equivalence ---")
    print(f"{'Query':6s} | {'PG Base (ms)':>12s} | {'PG FlinkMV':>11s} | {'Lean POSIX':>11s} | {'vs PG Base':>10s} | {'vs PG MV':>9s} | {'Rows (Base==MV==Lean)':>22s}")
    print("-" * 118)
    tot_base = tot_mv = tot_lean = 0.0
    all_match = True
    for nm in names:
        tb, rb = pg_base_res[nm]
        tm, rm = pg_mv_res[nm]
        tl = float(lean_json["queries"][nm]["median_ms"])
        rl = int(lean_json["queries"][nm]["rows"])
        tot_base += tb
        tot_mv += tm
        tot_lean += tl
        ok = (rb == rm == rl)
        all_match = all_match and ok
        tag = f"{rb}=={rm}=={rl}" if ok else f"MISMATCH {rb}/{rm}/{rl}"
        print(f"{nm:6s} | {tb:12.4f} | {tm:11.4f} | {tl:11.4f} | {tb / max(tl, 1e-6):9.1f}x | {tm / max(tl, 1e-6):8.1f}x | {tag:>22s}")
    print("-" * 118)
    print(f"{'TOTAL':6s} | {tot_base:12.4f} | {tot_mv:11.4f} | {tot_lean:11.4f} | {tot_base / max(tot_lean, 1e-6):9.1f}x | {tot_mv / max(tot_lean, 1e-6):8.1f}x | {'ALL MATCH' if all_match else 'CHECK MISMATCH':>22s}")

    print(f"\n--- 3. Multi-Client Concurrent Query Throughput ({args.clients} clients, BSBM Explore Mix) ---")
    lean_qps = float(lean_json["concurrent"]["qps"])
    print(f"  Postgres Flink-MV ({args.clients} clients)       : {pg_conc_qps:11,.1f} QPS  ({pg_conc_total:,} queries in {pg_conc_ms:.1f} ms)")
    print(f"  Lean POSIX Engine ({args.clients} clients)       : {lean_qps:11,.1f} QPS  ({lean_json['concurrent']['total_queries']:,} queries in {lean_json['concurrent']['elapsed_ms']:.1f} ms)  [{lean_qps / max(pg_conc_qps, 1e-6):.2f}x vs PG MV]")
    print("=" * 118)

    subprocess.run(["dropdb", "-p", str(args.port), "--if-exists", args.dst_db], check=False)


if __name__ == "__main__":
    main()
