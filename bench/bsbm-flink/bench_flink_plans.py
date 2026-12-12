#!/usr/bin/env python3
"""Capture Apache Flink 2.2.1 physical plans (EXPLAIN CHANGELOG_MODE, ESTIMATED_COST)
and SQL bloat / state metrics for BSBM Explore Cypher -> Flink queries.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import time
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
BIN = REPO_ROOT / ".lake" / "build" / "bin" / "cypher-lean"
MAP = REPO_ROOT / "bench" / "bsbm-flink" / "generated" / "bsbm_stream_mapping.sexp"

QUERIES: dict[str, str] = {
    "q10_offer_vendor": """MATCH (o:Offer)-[:VENDOR]->(v:Vendor)
WHERE o.deliveryDays <= 3 AND v.country = 'US'
RETURN o.nr AS offer_nr, o.product AS product_nr, o.price AS price, o.validTo AS valid_to, v.label AS vendor_label""",
    "q12_offer_prod_vendor": """MATCH (o:Offer)-[:PRODUCT]->(p:Product), (o)-[:VENDOR]->(v:Vendor)
RETURN o.nr AS offer_nr, p.nr AS product_nr, p.label AS product_label,
       v.label AS vendor_name, v.homepage AS vendor_homepage,
       o.offerWebpage AS offer_url, o.price AS price, o.deliveryDays AS delivery_days, o.validTo AS valid_to""",
    "q8_review_person": """MATCH (r:Review)-[:REVIEWER]->(p:Person)
WHERE r.language = 'en'
RETURN r.nr AS review_nr, r.product AS product_nr, r.title AS title, r.reviewDate AS review_date,
       p.nr AS person_nr, p.name AS person_name, r.rating1 AS rating1, r.rating2 AS rating2""",
    "q2_product_detail": """MATCH (p:Product)-[:PRODUCER]->(pr:Producer), (p)-[:FEATURE]->(f:ProductFeature)
RETURN p.nr AS product_nr, p.label AS label, p.comment AS comment, pr.label AS producer_label, f.nr AS feature_nr, f.label AS feature_label""",
    "q5_similar_products": """MATCH (p1:Product)-[:FEATURE]->(f:ProductFeature)<-[:FEATURE]-(p2:Product)
WHERE p1.nr <> p2.nr
  AND p2.propertyNum1 < p1.propertyNum1 + 120 AND p2.propertyNum1 > p1.propertyNum1 - 120
  AND p2.propertyNum2 < p1.propertyNum2 + 170 AND p2.propertyNum2 > p1.propertyNum2 - 170
RETURN DISTINCT p1.nr AS src_nr, p2.nr AS sim_nr, p2.label AS sim_label""",
    "q10_top10_offers": """MATCH (o:Offer)-[:VENDOR]->(v:Vendor)
WHERE o.deliveryDays <= 3 AND v.country = 'US'
RETURN o.nr AS offer_nr, o.price AS price
ORDER BY o.price ASC
LIMIT 10""",
    "q8_top20_reviews": """MATCH (r:Review)-[:REVIEWER]->(p:Person)
WHERE r.language = 'en'
RETURN r.title AS title, r.reviewDate AS review_date, p.name AS reviewer_name, r.rating1 AS rating1
ORDER BY r.reviewDate DESC
LIMIT 20""",
}

DDL = """
CREATE TABLE `offer` (
  `nr` BIGINT NOT NULL, `product` BIGINT, `producer` BIGINT, `vendor` BIGINT,
  `price` DOUBLE, `validfrom` TIMESTAMP(6), `validto` TIMESTAMP(6),
  `deliverydays` BIGINT, `offerwebpage` STRING, `publisher` BIGINT, `publishdate` DATE,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'datagen');
CREATE TABLE `vendor` (
  `nr` BIGINT NOT NULL, `label` STRING, `comment` STRING, `homepage` STRING, `country` STRING, `publisher` BIGINT, `publishdate` DATE,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'datagen');
CREATE TABLE `product` (
  `nr` BIGINT NOT NULL, `label` STRING, `comment` STRING, `producer` BIGINT,
  `propertynum1` BIGINT, `propertynum2` BIGINT, `propertynum3` BIGINT, `propertynum4` BIGINT, `propertynum5` BIGINT, `propertynum6` BIGINT,
  `propertytex1` STRING, `propertytex2` STRING, `propertytex3` STRING, `propertytex4` STRING, `propertytex5` STRING, `propertytex6` STRING,
  `publisher` BIGINT, `publishdate` DATE,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'datagen');
CREATE TABLE `producer` (
  `nr` BIGINT NOT NULL, `label` STRING, `comment` STRING, `homepage` STRING, `country` STRING, `publisher` BIGINT, `publishdate` DATE,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'datagen');
CREATE TABLE `review` (
  `nr` BIGINT NOT NULL, `product` BIGINT, `producer` BIGINT, `person` BIGINT,
  `reviewdate` TIMESTAMP(6), `title` STRING, `text` STRING, `language` STRING,
  `rating1` BIGINT, `rating2` BIGINT, `rating3` BIGINT, `rating4` BIGINT, `publisher` BIGINT, `publishdate` DATE,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'datagen');
CREATE TABLE `person` (
  `nr` BIGINT NOT NULL, `name` STRING, `mbox_sha1sum` STRING, `country` STRING, `publisher` BIGINT, `publishdate` DATE,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'datagen');
CREATE TABLE `productfeatureproduct` (
  `product` BIGINT NOT NULL, `productfeature` BIGINT NOT NULL,
  PRIMARY KEY (`product`, `productfeature`) NOT ENFORCED
) WITH ('connector' = 'datagen');
CREATE TABLE `productfeature` (
  `nr` BIGINT NOT NULL, `label` STRING, `comment` STRING, `publisher` BIGINT, `publishdate` DATE,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'datagen');
"""


def wait_flink() -> None:
    for _ in range(30):
        try:
            with urllib.request.urlopen("http://127.0.0.1:18082/overview", timeout=2) as r:
                d = json.loads(r.read().decode())
                if d.get("slots-total", 0) >= 1:
                    return
        except Exception:
            time.sleep(1)
    raise RuntimeError("Flink REST on :18082 not ready")


def extract_physical_plan(stdout: str) -> str:
    idx = stdout.find("== Optimized Execution Plan ==")
    if idx == -1:
        return stdout
    end = stdout.find("Flink SQL>", idx)
    return stdout[idx:end].strip() if end != -1 else stdout[idx:].strip()


def summarize_plan(plan_txt: str) -> dict:
    ops = {
        "joins": len(re.findall(r"\bJoin\(", plan_txt)),
        "group_aggs": len(re.findall(r"\bGroupAggregate\(", plan_txt)),
        "ranks": len(re.findall(r"\bRank\(", plan_txt)),
        "calcs": len(re.findall(r"\bCalc\(", plan_txt)),
        "exchanges": len(re.findall(r"\bExchange\(", plan_txt)),
        "scans": len(re.findall(r"\bTableSourceScan\(", plan_txt)),
    }
    return ops


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()

    wait_flink()

    # Compile all queries via cypher-lean
    compiled: dict[str, str] = {}
    for name, cypher in QUERIES.items():
        p = subprocess.run(
            [str(BIN), "--unified", "cypher", "flink", str(MAP)],
            input=cypher,
            text=True,
            capture_output=True,
        )
        if p.returncode != 0:
            raise RuntimeError(f"cypher-lean failed on {name}: {p.stderr}")
        compiled[name] = p.stdout.strip()

    # Run all EXPLAINs in a single sql-client.sh session for speed!
    batch_sql = [DDL]
    for name, sql in compiled.items():
        batch_sql.append(f"SELECT '___MARKER_{name}___';")
        batch_sql.append(f"EXPLAIN CHANGELOG_MODE, ESTIMATED_COST {sql};")

    # Actually sql-client executes SELECTs as jobs, so run EXPLAIN per query or without SELECT marker.
    # Running EXPLAINs consecutively in one sql-client session outputs "== Abstract Syntax Tree ==" per query!
    explain_batch = DDL + "\n" + "\n".join(
        f"EXPLAIN CHANGELOG_MODE, ESTIMATED_COST {sql};" for sql in compiled.values()
    ) + "\n"

    ep = subprocess.run(
        ["docker", "exec", "-i", "bsbm-flink-test-jobmanager-1", "/opt/flink/bin/sql-client.sh", "-f", "/dev/stdin"],
        input=explain_batch,
        text=True,
        capture_output=True,
    )

    chunks = ep.stdout.split("== Abstract Syntax Tree ==")[1:]
    results: dict[str, dict] = {}
    for (name, sql), chunk in zip(compiled.items(), chunks):
        phys = extract_physical_plan("== Abstract Syntax Tree ==" + chunk)
        ops = summarize_plan(phys)
        results[name] = {
            "sql": sql,
            "sql_len": len(sql),
            "nested_selects": sql.count("SELECT "),
            "ops": ops,
            "physical_plan": phys,
        }
        print(
            f"{name:24s} | len={len(sql):4d} | SELECTs={sql.count('SELECT '):2d} | "
            f"Join={ops['joins']} Agg={ops['group_aggs']} Rank={ops['ranks']} Calc={ops['calcs']} Exch={ops['exchanges']}"
        )

    if len(chunks) != len(compiled):
        print(f"WARNING: got {len(chunks)} explain chunks for {len(compiled)} queries; rc={ep.returncode}")
        if ep.stderr:
            print("STDERR:", ep.stderr[:1000])

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(results, indent=2) + "\n")
    print(f"Wrote {args.out}")


if __name__ == "__main__":
    main()
