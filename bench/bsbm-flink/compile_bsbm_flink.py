#!/usr/bin/env python3
"""Compile BSBM Explore queries through `flink-workload` and `cypher-lean`
to inspect generated Flink SQL DDL, INSERT INTO ... SELECT, PostgreSQL sink DDL,
and residual PostgreSQL queries.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "tools"))

import pg_workload_opt as pwo  # noqa: E402
import sexp  # noqa: E402

OUT_DIR = Path(__file__).resolve().parent / "generated"
OUT_DIR.mkdir(parents=True, exist_ok=True)

CYPHER_LEAN_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "cypher-lean"
FLINK_WORKLOAD_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "flink-workload"


def build_bsbm_streaming_mapping(
    *,
    offer_append: bool = True,
    review_append: bool = True,
) -> dict:
    """Load bench/bsbm-vertx/bsbm_mapping.sexp and attach StreamMeta to BSBM tables."""
    mapping = sexp.loads((REPO_ROOT / "bench" / "bsbm-vertx" / "bsbm_mapping.sexp").read_text())

    stream_meta = {
        "offer": {
            "kind": "appendStream" if offer_append else "versionedTable",
            "primaryKey": ["nr"],
            "watermark": {"column": "validfrom", "outOfOrdernessMs": 5000},
            "mutableColumns": [] if offer_append else None,
            "hardDeletes": False if offer_append else True,
            "estimatedRows": 5696494,
            "indexes": [["nr"], ["product", "validto"], ["product"], ["vendor"]],
        },
        "review": {
            "kind": "appendStream" if review_append else "versionedTable",
            "primaryKey": ["nr"],
            "watermark": {"column": "reviewdate", "outOfOrdernessMs": 5000},
            "mutableColumns": [] if review_append else None,
            "hardDeletes": False if review_append else True,
            "estimatedRows": 2850827,
            "indexes": [["nr"], ["product", "language", "reviewdate"], ["product"], ["person"]],
        },
        "product": {
            "kind": "versionedTable",
            "primaryKey": ["nr"],
            "watermark": {"column": "op_ts", "outOfOrdernessMs": 5000, "metadata": "op_ts"},
            "estimatedRows": 284656,
            "indexes": [["nr"], ["producer"], ["propertynum1", "propertynum2"]],
        },
        "vendor": {
            "kind": "versionedTable",
            "primaryKey": ["nr"],
            "watermark": {"column": "op_ts", "outOfOrdernessMs": 5000, "metadata": "op_ts"},
            "estimatedRows": 2896,
            "indexes": [["nr"]],
        },
        "person": {
            "kind": "versionedTable",
            "primaryKey": ["nr"],
            "watermark": {"column": "op_ts", "outOfOrdernessMs": 5000, "metadata": "op_ts"},
            "estimatedRows": 146093,
            "indexes": [["nr"]],
        },
        "producer": {
            "kind": "versionedTable",
            "primaryKey": ["nr"],
            "watermark": {"column": "op_ts", "outOfOrdernessMs": 5000, "metadata": "op_ts"},
            "estimatedRows": 5618,
            "indexes": [["nr"]],
        },
        "productfeature": {
            "kind": "versionedTable",
            "primaryKey": ["nr"],
            "watermark": {"column": "op_ts", "outOfOrdernessMs": 5000, "metadata": "op_ts"},
            "estimatedRows": 47884,
            "indexes": [["nr"]],
        },
        "producttype": {
            "kind": "versionedTable",
            "primaryKey": ["nr"],
            "watermark": {"column": "op_ts", "outOfOrdernessMs": 5000, "metadata": "op_ts"},
            "estimatedRows": 2011,
            "indexes": [["nr"]],
        },
        "productfeatureproduct": {
            "kind": "versionedTable",
            "primaryKey": ["product", "productfeature"],
            "watermark": {"column": "op_ts", "outOfOrdernessMs": 5000, "metadata": "op_ts"},
            "estimatedRows": 5533832,
            "indexes": [["product", "productfeature"], ["productfeature", "product"]],
        },
        "producttypeproduct": {
            "kind": "versionedTable",
            "primaryKey": ["product", "producttype"],
            "watermark": {"column": "op_ts", "outOfOrdernessMs": 5000, "metadata": "op_ts"},
            "estimatedRows": 1424130,
            "indexes": [["product", "producttype"], ["producttype", "product"]],
        },
    }

    for tbl in mapping["tables"]:
        name = tbl["name"]
        if name in stream_meta:
            tbl["stream"] = {k: v for k, v in stream_meta[name].items() if v is not None}
        # Match actual Postgres column types for sqlType
        for col in tbl["columns"]:
            if col["name"] == "publishdate":
                col["type"] = "date"
    return mapping


BSBM_SQL_WORKLOAD: list[tuple[str, str]] = [
    (
        "q10_offer_vendor",
        """SELECT DISTINCT o.nr, o.price
FROM offer o
JOIN vendor v ON o.vendor = v.nr
WHERE o.product = 100
  AND o.deliverydays <= 3
  AND v.country = 'US'
  AND o.validto > TIMESTAMP '2008-06-20 00:00:00'
ORDER BY o.price
LIMIT 10""",
    ),
    (
        "q12_offer_product_vendor",
        """SELECT p.nr AS productnr, p.label AS productlabel,
       v.label AS vendorname, v.homepage AS vendorhomepage,
       o.offerwebpage AS offerurl, o.price AS price,
       o.deliverydays AS deliverydays, o.validto AS validto
FROM offer o
JOIN product p ON o.product = p.nr
JOIN vendor v ON o.vendor = v.nr
WHERE o.nr = 1000""",
    ),
    (
        "q8_review_person",
        """SELECT r.title, r.text, r.reviewdate, p.nr, p.name,
       r.rating1, r.rating2, r.rating3, r.rating4
FROM review r
JOIN person p ON r.person = p.nr
WHERE r.product = 100
  AND r.language = 'en'
ORDER BY r.reviewdate DESC
LIMIT 20""",
    ),
    (
        "q2_product_producer_feature",
        """SELECT pt.label, pt.comment, pt.producer, pfp.productfeature,
       pt.propertytex1, pt.propertytex2, pt.propertytex3,
       pt.propertynum1, pt.propertynum2, pt.propertytex4, pt.propertytex5, pt.propertynum4
FROM product pt
JOIN producer pr ON pt.producer = pr.nr
JOIN productfeatureproduct pfp ON pt.nr = pfp.product
WHERE pt.nr = 100""",
    ),
    (
        "mv_offer_vendor_agg",
        """SELECT o.product, v.country, COUNT(*) AS offer_cnt, MIN(o.price) AS min_price
FROM offer o
JOIN vendor v ON o.vendor = v.nr
WHERE o.deliverydays <= 3
GROUP BY o.product, v.country""",
    ),
    (
        "mv_review_person_agg",
        """SELECT r.product, r.language, COUNT(*) AS review_cnt, SUM(r.rating1) AS sum_rating1
FROM review r
JOIN person p ON r.person = p.nr
GROUP BY r.product, r.language""",
    ),
    (
        "mv_product_type_feature_count",
        """SELECT ptp.producttype, pfp.productfeature, COUNT(*) AS prod_cnt
FROM producttypeproduct ptp
JOIN productfeatureproduct pfp ON ptp.product = pfp.product
GROUP BY ptp.producttype, pfp.productfeature""",
    ),
]


def invoke_flink_workload(payload: dict) -> dict:
    """Invoke flink-workload, auto-detecting S-expr vs legacy JSON binary."""
    proc = subprocess.run(
        [str(FLINK_WORKLOAD_BIN)],
        input=sexp.dumps(payload),
        text=True,
        capture_output=True,
    )
    if proc.returncode == 0:
        return sexp.loads(proc.stdout)
    # Fallback for pre-SExpr flink-workload binary (expects JSON)
    if "offset 0: unexpected input" in proc.stderr:
        print("[note] .lake/build/bin/flink-workload is pre-SExpr (Dec 6 build); falling back to JSON wire format")
        proc2 = subprocess.run(
            [str(FLINK_WORKLOAD_BIN)],
            input=json.dumps(payload),
            text=True,
            capture_output=True,
        )
        if proc2.returncode != 0:
            raise RuntimeError(f"flink-workload (JSON) failed: {proc2.stderr.strip()}")
        return json.loads(proc2.stdout)
    raise RuntimeError(f"flink-workload failed: {proc.stderr.strip()}")


def test_flink_workload(mapping: dict) -> None:
    print("=" * 72)
    print("1. Testing `flink-workload` on BSBM Explore queries")
    print("=" * 72)

    config = {
        "sinkPrefix": "bsbm_mat_",
        "allowUpsertAgg": True,
        "allowStreamToStreamJoin": True,
        "allowMutableDrive": True,
        "exactCurrentState": False,
        "mergeDisjunctiveFilters": True,
        "pushTopN": False,
        "source": "postgres-cdc",
        "pgHost": "postgres",
        "pgPort": 5432,
        "pgUser": "postgres",
        "pgPassword": "postgres",
        "pgDatabase": "bsbm_flink",
        "pgSchema": "public",
        "postgresCdc": {
            "slotPrefix": "bsbm_cdc_",
            "publication": "bsbm_pub",
            "changelogMode": "all",
        },
        "jdbc": {
            "url": "jdbc:postgresql://postgres:5432/bsbm_flink",
            "properties": {
                "username": "postgres",
                "password": "postgres",
            },
        },
        "residualDialect": "plain",
        "target": "postgres",
    }

    names = [n for n, _ in BSBM_SQL_WORKLOAD]
    sqls = [s for _, s in BSBM_SQL_WORKLOAD]

    checked = pwo.optimize_pg_sql(sqls, mapping, binary=CYPHER_LEAN_BIN)
    supported_sqls = []
    supported_names = []
    skipped = []
    for idx, r in enumerate(checked):
        if r.get("ok"):
            supported_sqls.append(sqls[idx])
            supported_names.append(names[idx])
        else:
            skipped.append({"index": idx, "name": names[idx], "error": r.get("error", "")})

    res = invoke_flink_workload(
        {
            "mapping": mapping,
            "sqlQueries": supported_sqls,
            "config": config,
            "queryNames": supported_names,
        }
    )
    res["skipped"] = skipped

    print(f"DAG nodes: {res.get('dagNodes')}, DAG sinks: {res.get('dagSinks')}")
    if res.get("skipped"):
        print("SKIPPED queries:")
        for s in res["skipped"]:
            print(f"  - {s['name']}: {s['error']}")

    print("\nSink summaries:")
    for s in res.get("sinkSummaries", []):
        print(" ", json.dumps(s))

    if res.get("ruleReport"):
        print("\nRule report:")
        print(" ", json.dumps(res["ruleReport"], indent=2))

    # Write generated SQL artifacts
    flink_parts = []
    flink_parts.extend(res.get("flinkConfigStatements", []))
    flink_parts.append("")
    flink_parts.extend(res.get("flinkSourceDDLs", []))
    flink_parts.append("")
    flink_parts.extend(res.get("flinkViewDDLs", []))
    flink_parts.append("")
    flink_parts.extend(res.get("flinkSinkDDLs", []))
    flink_parts.append("")
    if res.get("flinkStatementSet"):
        flink_parts.append(res["flinkStatementSet"])

    (OUT_DIR / "flink_pipeline.sql").write_text("\n\n".join(p for p in flink_parts if p is not None) + "\n")
    (OUT_DIR / "pg_sinks.sql").write_text("\n\n".join(res.get("targetSinkDDLs", [])) + "\n")
    (OUT_DIR / "backfill.sql").write_text("\n\n".join(res.get("backfillSqls", [])) + "\n")

    residuals = res.get("residualQueries", [])
    res_txt = []
    supported_names = [n for n in names if n not in {s["name"] for s in res.get("skipped", [])}]
    for nm, rq in zip(supported_names, residuals):
        res_txt.append(f"-- {nm}\n{rq};")
    (OUT_DIR / "residual_queries.sql").write_text("\n\n".join(res_txt) + "\n")
    (OUT_DIR / "workload_out.json").write_text(json.dumps(res, indent=2) + "\n")

    print(f"\nWrote artifacts to {OUT_DIR}/")
    print("\n--- Generated Flink Source DDLs ---")
    for d in res.get("flinkSourceDDLs", []):
        print(d)
    print("\n--- Generated Flink Sink DDLs ---")
    for d in res.get("flinkSinkDDLs", []):
        print(d)
    print("\n--- Generated Flink Statement Set ---")
    print(res.get("flinkStatementSet"))
    print("\n--- Generated Residual Queries ---")
    for nm, rq in zip(supported_names, residuals):
        print(f"-- {nm}\n{rq}\n")


def test_unified_cli(mapping: dict) -> None:
    print("=" * 72)
    print("2. Testing `cypher-lean --unified` and `--stream-sql` on BSBM")
    print("=" * 72)

    mapping_path = OUT_DIR / "bsbm_stream_mapping.sexp"
    mapping_path.write_text(sexp.dumps(mapping))

    cypher_q10 = """MATCH (o:Offer)-[:VENDOR]->(v:Vendor)
WHERE o.product = 100 AND o.deliveryDays <= 3 AND v.country = 'US'
RETURN o.nr AS nr, o.price AS price"""

    cypher_q8 = """MATCH (r:Review)-[:REVIEWER]->(p:Person)
WHERE r.product = 100 AND r.language = 'en'
RETURN r.title AS title, r.reviewDate AS reviewDate, p.name AS name"""

    tests = [
        ("unified cypher->flink (Q10)", ["--unified", "cypher", "flink", str(mapping_path)], cypher_q10),
        ("unified cypher->flink (Q8)", ["--unified", "cypher", "flink", str(mapping_path)], cypher_q8),
        ("unified postgres->flink (Q10)", ["--unified", "postgres", "flink", str(mapping_path)], BSBM_SQL_WORKLOAD[0][1]),
        ("unified postgres->flink (Q8)", ["--unified", "postgres", "flink", str(mapping_path)], BSBM_SQL_WORKLOAD[2][1]),
        ("stream-sql postgres->flink (Q10)", ["--stream-sql", "postgres", "flink"], BSBM_SQL_WORKLOAD[0][1]),
        ("stream-sql postgres->flink (Q8)", ["--stream-sql", "postgres", "flink"], BSBM_SQL_WORKLOAD[2][1]),
    ]

    for label, args, query in tests:
        proc = subprocess.run(
            [str(CYPHER_LEAN_BIN), *args],
            input=query,
            text=True,
            capture_output=True,
        )
        print(f"\n[{label}] rc={proc.returncode}")
        if proc.stdout.strip():
            print("STDOUT:\n" + proc.stdout.strip())
        if proc.stderr.strip():
            print("STDERR:\n" + proc.stderr.strip())


if __name__ == "__main__":
    mapping = build_bsbm_streaming_mapping()
    test_flink_workload(mapping)
    test_unified_cli(mapping)
