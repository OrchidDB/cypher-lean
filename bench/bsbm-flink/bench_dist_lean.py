#!/usr/bin/env python3
"""Head-to-head local BSBM benchmark:
  1. Postgres Base Tables (indexed, stock BSBM SQL)
  2. Postgres + Flink Materialized Views (`flink-workload` compiled MVs + backfill + live CDC upserts)
  3. Verified Distributed Sharded Lean 4 Engine (`dist-bsbm-bench`, with real CoW disk checkpoints + crash recovery)

Uses an isolated local Postgres database (`bsbm_dist_bench`) populated from a real slice of `bsbm_100m`
(never modifies `bsbm_100m`). Compares:
  - MV write / ingestion throughput (initial MV build + live CDC delta updates + checkpointing)
  - Single-client median query latency across Q1, Q2, Q3, Q4, Q5, Q7, Q8, Q9, Q10, Q12
  - Exact row-count equivalence (`PG Base == PG Flink-MV == Lean Dist`)
  - Multi-client concurrent query throughput (QPS) on the BSBM Explore mix
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(REPO_ROOT / "tools"))

import compile_bsbm_flink as cbf  # noqa: E402

EXPLORE_MIX = [1, 2, 2, 3, 2, 2, 4, 2, 2, 5, 7, 7, 5, 7, 7, 8, 9, 9, 8, 9, 9, 10, 10, 12]
Q_NRS = [1, 2, 3, 4, 5, 7, 8, 9, 10, 12]

BASE_DDL = """
DROP TABLE IF EXISTS review, offer, productfeatureproduct, producttypeproduct,
  product, producer, vendor, person, productfeature, producttype CASCADE;

CREATE TABLE producer (
  nr INTEGER PRIMARY KEY, label VARCHAR(100), comment VARCHAR(2000),
  homepage VARCHAR(100), country CHAR(2), publisher INTEGER, publishdate DATE
);
CREATE TABLE product (
  nr INTEGER PRIMARY KEY, label VARCHAR(100), comment VARCHAR(2000),
  producer INTEGER, propertynum1 INTEGER, propertynum2 INTEGER, propertynum3 INTEGER,
  propertynum4 INTEGER, propertynum5 INTEGER, propertynum6 INTEGER,
  propertytex1 VARCHAR(250), propertytex2 VARCHAR(250), propertytex3 VARCHAR(250),
  propertytex4 VARCHAR(250), propertytex5 VARCHAR(250), propertytex6 VARCHAR(250),
  publisher INTEGER, publishdate DATE
);
CREATE TABLE productfeature (
  nr INTEGER PRIMARY KEY, label VARCHAR(100), comment VARCHAR(2000),
  publisher INTEGER, publishdate DATE
);
CREATE TABLE producttype (
  nr INTEGER PRIMARY KEY, label VARCHAR(100), comment VARCHAR(2000),
  parent INTEGER, publisher INTEGER, publishdate DATE
);
CREATE TABLE productfeatureproduct (
  product INTEGER NOT NULL, productfeature INTEGER NOT NULL,
  PRIMARY KEY (product, productfeature)
);
CREATE TABLE producttypeproduct (
  product INTEGER NOT NULL, producttype INTEGER NOT NULL,
  PRIMARY KEY (product, producttype)
);
CREATE TABLE vendor (
  nr INTEGER PRIMARY KEY, label VARCHAR(100), comment VARCHAR(2000),
  homepage VARCHAR(100), country CHAR(2), publisher INTEGER, publishdate DATE
);
CREATE TABLE offer (
  nr INTEGER PRIMARY KEY, product INTEGER, producer INTEGER, vendor INTEGER,
  price DOUBLE PRECISION, validfrom TIMESTAMP, validto TIMESTAMP,
  deliverydays INTEGER, offerwebpage VARCHAR(100), publisher INTEGER, publishdate DATE
);
CREATE TABLE person (
  nr INTEGER PRIMARY KEY, name VARCHAR(30), mbox_sha1sum CHAR(40),
  country CHAR(2), publisher INTEGER, publishdate DATE
);
CREATE TABLE review (
  nr INTEGER PRIMARY KEY, product INTEGER, producer INTEGER, person INTEGER,
  reviewdate TIMESTAMP, title VARCHAR(200), text TEXT, language CHAR(2),
  rating1 INTEGER, rating2 INTEGER, rating3 INTEGER, rating4 INTEGER,
  publisher INTEGER, publishdate DATE
);
"""


def run_psql(db: str, sql: str, port: int = 5432, tuples_only: bool = True) -> str:
    args = ["psql", "-p", str(port), "-d", db, "-v", "ON_ERROR_STOP=1"]
    if tuples_only:
        args.append("-At")
    p = subprocess.run(args, input=sql, text=True, capture_output=True)
    if p.returncode != 0:
        raise RuntimeError(f"psql failed on {db}:\nSTDERR: {p.stderr}\nSQL: {sql[:500]}")
    return p.stdout.strip()


def copy_slice_to_local_db(src_db: str, dst_db: str, max_products: int, port: int = 5432) -> dict[str, int]:
    subprocess.run(["dropdb", "-p", str(port), "--if-exists", dst_db], check=True)
    subprocess.run(["createdb", "-p", str(port), dst_db], check=True)
    run_psql(dst_db, BASE_DDL, port=port)

    copies = [
        ("producer", f"SELECT * FROM producer WHERE nr IN (SELECT DISTINCT producer FROM product WHERE nr <= {max_products})"),
        ("product", f"SELECT * FROM product WHERE nr <= {max_products}"),
        ("productfeature", f"SELECT * FROM productfeature WHERE nr IN (SELECT DISTINCT productfeature FROM productfeatureproduct WHERE product <= {max_products})"),
        ("producttype", f"SELECT * FROM producttype WHERE nr IN (SELECT DISTINCT producttype FROM producttypeproduct WHERE product <= {max_products})"),
        ("productfeatureproduct", f"SELECT * FROM productfeatureproduct WHERE product <= {max_products}"),
        ("producttypeproduct", f"SELECT * FROM producttypeproduct WHERE product <= {max_products}"),
        ("vendor", f"SELECT * FROM vendor WHERE nr IN (SELECT DISTINCT vendor FROM offer WHERE product <= {max_products})"),
        ("offer", f"SELECT * FROM offer WHERE product <= {max_products}"),
        ("person", f"SELECT * FROM person WHERE nr IN (SELECT DISTINCT person FROM review WHERE product <= {max_products})"),
        ("review", f"SELECT * FROM review WHERE product <= {max_products}"),
    ]
    counts: dict[str, int] = {}
    for tbl, query in copies:
        p1 = subprocess.Popen(
            ["psql", "-p", str(port), "-d", src_db, "-c", f"COPY ({query}) TO STDOUT"],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        p2 = subprocess.Popen(
            ["psql", "-p", str(port), "-d", dst_db, "-c", f"COPY {tbl} FROM STDIN"],
            stdin=p1.stdout, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        assert p1.stdout is not None
        p1.stdout.close()
        out2, err2 = p2.communicate()
        err1 = p1.stderr.read() if p1.stderr else b""
        p1.wait()
        if p1.returncode != 0 or p2.returncode != 0:
            raise RuntimeError(f"COPY failed for {tbl}: {err1.decode()} {err2.decode()}")
        counts[tbl] = int(run_psql(dst_db, f"SELECT count(*) FROM {tbl};", port=port))

    # Standard base indexes for fair Postgres BEFORE baseline
    run_psql(dst_db, """
CREATE INDEX idx_pfp_feat_prod ON productfeatureproduct (productfeature, product);
CREATE INDEX idx_ptp_type_prod ON producttypeproduct (producttype, product);
CREATE INDEX idx_prod_pnum1 ON product (propertynum1);
CREATE INDEX idx_prod_pnum2 ON product (propertynum2);
CREATE INDEX idx_offer_prod_validto ON offer (product, validto);
CREATE INDEX idx_offer_vendor ON offer (vendor);
CREATE INDEX idx_review_prod_lang_date ON review (product, language, reviewdate DESC);
CREATE INDEX idx_review_person ON review (person);
ANALYZE;
""", port=port)
    return counts


def export_tsv_for_lean(dst_db: str, data_dir: Path, cdc_offers: int, port: int = 5432) -> int:
    data_dir.mkdir(parents=True, exist_ok=True)
    exports = [
        ("product.tsv", """
            SELECT nr, COALESCE(replace(replace(label, E'\\t', ' '), E'\\n', ' '), ''),
                   COALESCE(replace(replace(comment, E'\\t', ' '), E'\\n', ' '), ''),
                   COALESCE(producer::text, '\\N'),
                   COALESCE(propertynum1::text, '\\N'), COALESCE(propertynum2::text, '\\N'),
                   COALESCE(propertynum3::text, '\\N'), COALESCE(propertynum4::text, '\\N'),
                   COALESCE(replace(replace(propertytex1, E'\\t', ' '), E'\\n', ' '), ''),
                   COALESCE(replace(replace(propertytex2, E'\\t', ' '), E'\\n', ' '), ''),
                   COALESCE(replace(replace(propertytex3, E'\\t', ' '), E'\\n', ' '), ''),
                   COALESCE(replace(replace(propertytex4, E'\\t', ' '), E'\\n', ' '), ''),
                   COALESCE(replace(replace(propertytex5, E'\\t', ' '), E'\\n', ' '), '')
            FROM product"""),
        ("producer.tsv", "SELECT nr, COALESCE(replace(label, E'\\t', ' '), '') FROM producer"),
        ("vendor.tsv", """
            SELECT nr, COALESCE(replace(label, E'\\t', ' '), ''),
                   COALESCE(replace(homepage, E'\\t', ' '), ''),
                   COALESCE(trim(country), '')
            FROM vendor"""),
        ("person.tsv", """
            SELECT nr, COALESCE(replace(name, E'\\t', ' '), ''),
                   COALESCE(trim(mbox_sha1sum), ''), COALESCE(trim(country), '')
            FROM person"""),
        ("productfeatureproduct.tsv", "SELECT product, productfeature FROM productfeatureproduct"),
        ("producttypeproduct.tsv", "SELECT product, producttype FROM producttypeproduct"),
        ("offer.tsv", """
            SELECT nr, product, vendor, ROUND(price * 100)::bigint,
                   (EXTRACT(EPOCH FROM validfrom) * 1000)::bigint,
                   (EXTRACT(EPOCH FROM validto) * 1000)::bigint,
                   deliverydays, COALESCE(replace(offerwebpage, E'\\t', ' '), '')
            FROM offer"""),
        ("review.tsv", """
            SELECT nr, product, person,
                   (EXTRACT(EPOCH FROM reviewdate) * 1000)::bigint,
                   COALESCE(replace(replace(title, E'\\t', ' '), E'\\n', ' '), ''),
                   COALESCE(replace(replace(text, E'\\t', ' '), E'\\n', ' '), ''),
                   COALESCE(trim(language), ''),
                   COALESCE(rating1::text, '\\N'), COALESCE(rating2::text, '\\N'),
                   COALESCE(rating3::text, '\\N'), COALESCE(rating4::text, '\\N')
            FROM review"""),
    ]
    total_rows = 0
    for fname, q in exports:
        out_path = data_dir / fname
        with out_path.open("w") as f:
            p = subprocess.run(
                ["psql", "-p", str(port), "-d", dst_db, "-c", f"COPY ({q}) TO STDOUT WITH (FORMAT text, NULL '\\N')"],
                stdout=f, stderr=subprocess.PIPE, text=True, check=True,
            )
        with out_path.open("r") as f:
            total_rows += sum(1 for _ in f)

    # Synthetic live CDC delta batch (derived from real offer rows with fresh nr >= 900_000_000)
    cdc_path = data_dir / "cdc_offers.tsv"
    cdc_q = f"""
        SELECT 900000000 + row_number() OVER () AS nr, product, vendor,
               ROUND(price * 100)::bigint,
               (EXTRACT(EPOCH FROM validfrom) * 1000)::bigint,
               (EXTRACT(EPOCH FROM validto) * 1000)::bigint,
               deliverydays, COALESCE(replace(offerwebpage, E'\\t', ' '), '')
        FROM offer
        LIMIT {cdc_offers}
    """
    with cdc_path.open("w") as f:
        subprocess.run(
            ["psql", "-p", str(port), "-d", dst_db, "-c", f"COPY ({cdc_q}) TO STDOUT WITH (FORMAT text, NULL '\\N')"],
            stdout=f, stderr=subprocess.PIPE, text=True, check=True,
        )
    return total_rows


def explain_analyze_ms(db: str, sql: str, runs: int, port: int = 5432) -> tuple[float, int]:
    run_psql(db, f"EXPLAIN (ANALYZE, FORMAT JSON) {sql}", port=port)
    times = []
    rows = 0
    for _ in range(runs):
        raw = run_psql(db, f"EXPLAIN (ANALYZE, FORMAT JSON) {sql}", port=port)
        plan = json.loads(raw)[0]
        times.append(float(plan["Execution Time"]))
        rows = int(plan["Plan"].get("Actual Rows", 0))
    return statistics.median(times), rows


def bench_pg_concurrent_qps(db: str, queries_by_nr: dict[int, str], clients: int, duration_s: float, port: int = 5432) -> tuple[int, float, float]:
    """Benchmark concurrent Postgres QPS using persistent psql worker sessions (pipelined queries)."""
    # Use psycopg2 if available, otherwise persistent psql subprocesses per client
    try:
        import psycopg2  # type: ignore

        def worker(wid: int) -> int:
            conn = psycopg2.connect(dbname=db, port=port)
            conn.autocommit = True
            cur = conn.cursor()
            deadline = time.perf_counter() + duration_s
            n = 0
            idx = wid
            mix_len = len(EXPLORE_MIX)
            while time.perf_counter() < deadline:
                qnr = EXPLORE_MIX[idx % mix_len]
                cur.execute(queries_by_nr[qnr])
                cur.fetchall()
                n += 1
                idx += 1
            cur.close()
            conn.close()
            return n
    except ImportError:
        def worker(wid: int) -> int:
            # Batch 25-query mixes over a single persistent psql connection
            mix_sql = "\n".join(queries_by_nr[qnr].rstrip(";") + ";" for qnr in EXPLORE_MIX)
            p = subprocess.Popen(
                ["psql", "-p", str(port), "-d", db, "-At", "-q"],
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
            )
            assert p.stdin is not None and p.stdout is not None
            deadline = time.perf_counter() + duration_s
            n = 0
            while time.perf_counter() < deadline:
                p.stdin.write(mix_sql + "\nSELECT '__SYNC__';\n")
                p.stdin.flush()
                for line in p.stdout:
                    if line.strip() == "__SYNC__":
                        break
                n += len(EXPLORE_MIX)
            p.stdin.close()
            p.wait()
            return n

    t0 = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=clients) as ex:
        futs = [ex.submit(worker, i) for i in range(clients)]
        total = sum(f.result() for f in futs)
    elapsed = time.perf_counter() - t0
    return total, elapsed * 1000.0, total / elapsed


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src-db", default="bsbm_100m")
    ap.add_argument("--dst-db", default="bsbm_dist_bench")
    ap.add_argument("--port", type=int, default=5432)
    ap.add_argument("--max-products", type=int, default=2000)
    ap.add_argument("--cdc-offers", type=int, default=5000)
    ap.add_argument("--shards", type=int, default=8)
    ap.add_argument("--runs", type=int, default=15)
    ap.add_argument("--clients", type=int, default=8)
    ap.add_argument("--duration-ms", type=int, default=2000)
    args = ap.parse_args()

    lean_bin = REPO_ROOT / ".lake/build/bin/dist-bsbm-bench"
    if not lean_bin.exists():
        raise FileNotFoundError(f"Build {lean_bin} first with: lake build dist-bsbm-bench")

    print(f"[1/6] Copying real BSBM slice (product.nr <= {args.max_products}) from {args.src_db} -> {args.dst_db}...")
    counts = copy_slice_to_local_db(args.src_db, args.dst_db, args.max_products, port=args.port)
    total_slice_rows = sum(counts.values())
    print(f"      Slice rows: {total_slice_rows:,} ({', '.join(f'{k}={v:,}' for k, v in counts.items())})")

    # Pick populated BSBM parameters
    pt_row = run_psql(args.dst_db, """
SELECT ptp.producttype, pfp1.productfeature, pfp2.productfeature
FROM producttypeproduct ptp
JOIN productfeatureproduct pfp1 ON pfp1.product = ptp.product
JOIN productfeatureproduct pfp2 ON pfp2.product = ptp.product AND pfp2.productfeature <> pfp1.productfeature
GROUP BY ptp.producttype, pfp1.productfeature, pfp2.productfeature
HAVING count(*) >= 5
ORDER BY count(*) DESC LIMIT 1;""", port=args.port)
    pt_id, pf1_id, pf2_id = [int(x) for x in pt_row.split("|")]
    pf3_id = int(run_psql(args.dst_db, f"SELECT productfeature FROM productfeatureproduct WHERE productfeature NOT IN ({pf1_id}, {pf2_id}) LIMIT 1;", port=args.port))
    prod_id = int(run_psql(args.dst_db, "SELECT r.product FROM review r WHERE r.language = 'en' GROUP BY r.product HAVING count(*) >= 5 ORDER BY count(*) DESC LIMIT 1;", port=args.port))
    offer_prod_id = int(run_psql(args.dst_db, "SELECT o.product FROM offer o JOIN vendor v ON o.vendor = v.nr WHERE v.country = 'US' AND o.deliverydays <= 3 GROUP BY o.product ORDER BY count(*) DESC LIMIT 1;", port=args.port))
    review_id = int(run_psql(args.dst_db, "SELECT nr FROM review LIMIT 1;", port=args.port))
    offer_id = int(run_psql(args.dst_db, "SELECT nr FROM offer LIMIT 1;", port=args.port))
    cutoff_ms = int(run_psql(args.dst_db, "SELECT (EXTRACT(EPOCH FROM TIMESTAMP '2008-06-20 00:00:00') * 1000)::bigint;", port=args.port))
    print(f"      Params: pt={pt_id}, pf1={pf1_id}, pf2={pf2_id}, pf3={pf3_id}, prod={prod_id}, offer_prod={offer_prod_id}, review={review_id}, offer={offer_id}")

    # Compile BSBM Explore queries through flink-workload
    print("[2/6] Compiling BSBM Explore queries through `flink-workload`...")
    raw_sqls, param_sqls, names = {}, [], []
    for nr in Q_NRS:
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

    # Benchmark Postgres MV Build (CREATE + Backfill + Indexes)
    print(f"[3/6] Benchmarking Postgres Flink-MV write/backfill ({len(res['targetSinkDDLs'])} sinks) + live CDC upserts...")
    run_psql(args.dst_db, "DROP TABLE IF EXISTS " + ", ".join(f"bsbm_mat_{i}" for i in range(12)) + " CASCADE;", port=args.port)
    t_mv0 = time.perf_counter()
    for ddl in res["targetSinkDDLs"]:
        run_psql(args.dst_db, ddl, port=args.port)
    for bf in res["backfillSqls"]:
        run_psql(args.dst_db, bf + ";", port=args.port)
    run_psql(args.dst_db, """
CREATE INDEX IF NOT EXISTS idx_mat0_feat_gin ON bsbm_mat_0 USING GIN (__arr_productfeatureproduct_productfeature);
CREATE INDEX IF NOT EXISTS idx_mat0_type_gin ON bsbm_mat_0 USING GIN (__arr_producttypeproduct_producttype);
CREATE INDEX IF NOT EXISTS idx_mat2_feat_gin ON bsbm_mat_2 USING GIN (__arr_productfeatureproduct_productfeature);
ANALYZE;
""", port=args.port)
    pg_mv_build_ms = (time.perf_counter() - t_mv0) * 1000.0

    # Benchmark Postgres live CDC upsert batch on offer MV (bsbm_mat_9)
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
    run_psql(args.dst_db, cdc_upsert_sql, port=args.port)
    pg_cdc_ms = (time.perf_counter() - t_cdc0) * 1000.0

    # Bind query parameters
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
    print("[4/6] Benchmarking Postgres Base vs Postgres Flink-MV single-client latency & concurrent QPS...")
    for nr, nm, rq in zip(Q_NRS, names, res["residualQueries"]):
        subs = param_bindings[nm]
        qb = bind(raw_sqls[nm], subs)
        qa = bind(rq, subs)
        mv_queries_by_nr[nr] = qa
        pg_base_res[nm] = explain_analyze_ms(args.dst_db, qb, args.runs, port=args.port)
        pg_mv_res[nm] = explain_analyze_ms(args.dst_db, qa, args.runs, port=args.port)

    pg_conc_total, pg_conc_ms, pg_conc_qps = bench_pg_concurrent_qps(
        args.dst_db, mv_queries_by_nr, args.clients, args.duration_ms / 1000.0, port=args.port
    )

    # Export slice to TSV and run Verified Sharded Lean 4 Engine
    with tempfile.TemporaryDirectory(prefix="bsbm_dist_lean_") as tmpdir:
        tmp = Path(tmpdir)
        data_dir = tmp / "data"
        ckpt_dir = tmp / "ckpt"
        ckpt_dir.mkdir(parents=True, exist_ok=True)
        print("[5/6] Exporting exact slice to TSV and running Verified Sharded Lean 4 Engine...")
        export_tsv_for_lean(args.dst_db, data_dir, args.cdc_offers, port=args.port)
        params_arg = f"{pt_id},{pf1_id},{pf2_id},{pf3_id},{prod_id},{offer_prod_id},{review_id},{offer_id},{cutoff_ms}"
        cmd = [
            str(lean_bin),
            "--data-dir", str(data_dir),
            "--ckpt-dir", str(ckpt_dir),
            "--shards", str(args.shards),
            "--runs", str(args.runs),
            "--clients", str(args.clients),
            "--duration-ms", str(args.duration_ms),
            "--params", params_arg,
        ]
        p = subprocess.run(cmd, text=True, capture_output=True)
        if p.returncode != 0:
            raise RuntimeError(f"dist-bsbm-bench failed (rc={p.returncode}):\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}")
        lean_json = None
        for line in p.stdout.splitlines():
            if line.startswith("RESULT_JSON:"):
                lean_json = json.loads(line[len("RESULT_JSON:"):])
        if lean_json is None:
            raise RuntimeError(f"No RESULT_JSON line found in output:\n{p.stdout}")

    # Print comparison report
    print("\n" + "=" * 110)
    print(f"LOCAL BSBM HEAD-TO-HEAD BENCHMARK (product.nr <= {args.max_products}, {total_slice_rows:,} rows, {args.shards} Lean shards)")
    print("=" * 110)
    print("\n--- 1. MV Write / Ingestion & Verified CoW Disk Checkpointing ---")
    print(f"  Postgres Flink-MV Backfill + Indexes : {pg_mv_build_ms:9.2f} ms  ({total_slice_rows / (pg_mv_build_ms / 1000.0):>11,.0f} rows/s)")
    print(f"  Lean 4 Sharded MV Stream Ingest      : {lean_json['ingest_ms']:9.2f} ms  ({lean_json['ingest_rows_per_sec']:>11,.0f} rows/s)  [{pg_mv_build_ms / max(lean_json['ingest_ms'], 0.001):.2f}x vs PG]")
    print(f"  Postgres Live CDC Upsert ({args.cdc_offers:,} rows) : {pg_cdc_ms:9.2f} ms  ({args.cdc_offers / (pg_cdc_ms / 1000.0):>11,.0f} rows/s)")
    print(f"  Lean 4 Live CDC Delta ({args.cdc_offers:,} rows)    : {lean_json['cdc_ms']:9.2f} ms  ({lean_json['cdc_rows_per_sec']:>11,.0f} rows/s)  [{pg_cdc_ms / max(lean_json['cdc_ms'], 0.001):.2f}x vs PG]")
    print(f"  Lean 4 Verified CoW Disk Checkpoint  : write={lean_json['ckpt_write_ms']:.2f} ms, read={lean_json['ckpt_read_ms']:.2f} ms, bytes={lean_json['ckpt_bytes']:,}, crash_recovery_ok={lean_json['crash_recovery_ok']}")

    print("\n--- 2. Single-Client Median Query Latency (ms) & Exact Row Equivalence ---")
    print(f"{'Query':6s} | {'PG Base (ms)':>12s} | {'PG FlinkMV':>11s} | {'Lean Dist':>11s} | {'vs PG Base':>10s} | {'vs PG MV':>9s} | {'Rows (Base==MV==Lean)':>22s}")
    print("-" * 110)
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
    print("-" * 110)
    print(f"{'TOTAL':6s} | {tot_base:12.4f} | {tot_mv:11.4f} | {tot_lean:11.4f} | {tot_base / max(tot_lean, 1e-6):9.1f}x | {tot_mv / max(tot_lean, 1e-6):8.1f}x | {'ALL MATCH' if all_match else 'CHECK MISMATCH':>22s}")

    print(f"\n--- 3. Multi-Client Concurrent Query Throughput ({args.clients} clients, BSBM Explore Mix) ---")
    lean_qps = float(lean_json["concurrent"]["qps"])
    print(f"  Postgres Flink-MV ({args.clients} clients) : {pg_conc_qps:11,.1f} QPS  ({pg_conc_total:,} queries in {pg_conc_ms:.1f} ms)")
    print(f"  Lean 4 Sharded    ({args.clients} clients) : {lean_qps:11,.1f} QPS  ({lean_json['concurrent']['total_queries']:,} queries in {lean_json['concurrent']['elapsed_ms']:.1f} ms)  [{lean_qps / max(pg_conc_qps, 1e-6):.2f}x vs PG MV]")
    print("=" * 110)

    # Clean up temporary benchmark DB
    subprocess.run(["dropdb", "-p", str(args.port), "--if-exists", args.dst_db], check=False)


if __name__ == "__main__":
    main()
