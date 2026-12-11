#!/usr/bin/env python3
"""End-to-end BSBM Explore streaming materialized-view test:
PostgreSQL (CDC) -> Apache Flink 2.2.1 (cypher-lean generated SQL) -> PostgreSQL (JDBC upsert sinks).

Uses a real slice of BSBM data copied from localhost:5433/bsbm_100m into the
isolated Docker Postgres (`bsbm_flink` on 127.0.0.1:15441) so `bsbm_100m` is
never modified.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
GEN_DIR = HERE / "generated"
GEN_DIR.mkdir(parents=True, exist_ok=True)

CYPHER_LEAN_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "cypher-lean"
MAPPING_PATH = GEN_DIR / "bsbm_stream_mapping.sexp"

SRC_PG_ARGS = ["-h", "localhost", "-p", "5433", "-d", "bsbm_100m"]
DST_PG_ENV = {"PGPASSWORD": "postgres"}
DST_PG_ARGS = ["-h", "127.0.0.1", "-p", "15441", "-U", "postgres", "-d", "bsbm_flink"]


def run(cmd: list[str], *, input_text: str | None = None, env: dict | None = None, check: bool = True) -> subprocess.CompletedProcess:
    import os
    merged_env = os.environ.copy()
    if env:
        merged_env.update(env)
    return subprocess.run(cmd, input=input_text, text=True, capture_output=True, env=merged_env, check=check)


def psql_dst(sql: str) -> str:
    p = run(["psql", *DST_PG_ARGS, "-v", "ON_ERROR_STOP=1", "-At", "-c", sql], env=DST_PG_ENV)
    return p.stdout.strip()


def psql_dst_file(path: Path) -> None:
    run(["psql", *DST_PG_ARGS, "-v", "ON_ERROR_STOP=1", "-f", str(path)], env=DST_PG_ENV)


BSBM_BASE_DDL = """
DROP PUBLICATION IF EXISTS bsbm_pub;
DROP TABLE IF EXISTS bsbm_mat_offer_vendor, bsbm_mat_offer_product_vendor, bsbm_mat_review_person, bsbm_mat_product_feature CASCADE;
DROP TABLE IF EXISTS review, offer, productfeatureproduct, producttypeproduct, product, productfeature, producttype, producer, vendor, person CASCADE;

CREATE TABLE producer (
  nr INTEGER PRIMARY KEY,
  label VARCHAR(100),
  comment VARCHAR(2000),
  homepage VARCHAR(100),
  country CHAR(2),
  publisher INTEGER,
  publishdate DATE
);

CREATE TABLE product (
  nr INTEGER PRIMARY KEY,
  label VARCHAR(100),
  comment VARCHAR(2000),
  producer INTEGER,
  propertynum1 INTEGER,
  propertynum2 INTEGER,
  propertynum3 INTEGER,
  propertynum4 INTEGER,
  propertynum5 INTEGER,
  propertynum6 INTEGER,
  propertytex1 VARCHAR(250),
  propertytex2 VARCHAR(250),
  propertytex3 VARCHAR(250),
  propertytex4 VARCHAR(250),
  propertytex5 VARCHAR(250),
  propertytex6 VARCHAR(250),
  publisher INTEGER,
  publishdate DATE
);

CREATE TABLE productfeature (
  nr INTEGER PRIMARY KEY,
  label VARCHAR(100),
  comment VARCHAR(2000),
  publisher INTEGER,
  publishdate DATE
);

CREATE TABLE producttype (
  nr INTEGER PRIMARY KEY,
  label VARCHAR(100),
  comment VARCHAR(2000),
  parent INTEGER,
  publisher INTEGER,
  publishdate DATE
);

CREATE TABLE productfeatureproduct (
  product INTEGER NOT NULL,
  productfeature INTEGER NOT NULL,
  PRIMARY KEY (product, productfeature)
);

CREATE TABLE producttypeproduct (
  product INTEGER NOT NULL,
  producttype INTEGER NOT NULL,
  PRIMARY KEY (product, producttype)
);

CREATE TABLE vendor (
  nr INTEGER PRIMARY KEY,
  label VARCHAR(100),
  comment VARCHAR(2000),
  homepage VARCHAR(100),
  country CHAR(2),
  publisher INTEGER,
  publishdate DATE
);

CREATE TABLE offer (
  nr INTEGER PRIMARY KEY,
  product INTEGER,
  producer INTEGER,
  vendor INTEGER,
  price DOUBLE PRECISION,
  validfrom TIMESTAMP,
  validto TIMESTAMP,
  deliverydays INTEGER,
  offerwebpage VARCHAR(100),
  publisher INTEGER,
  publishdate DATE
);

CREATE TABLE person (
  nr INTEGER PRIMARY KEY,
  name VARCHAR(30),
  mbox_sha1sum CHAR(40),
  country CHAR(2),
  publisher INTEGER,
  publishdate DATE
);

CREATE TABLE review (
  nr INTEGER PRIMARY KEY,
  product INTEGER,
  producer INTEGER,
  person INTEGER,
  reviewdate TIMESTAMP,
  title VARCHAR(200),
  text TEXT,
  language CHAR(2),
  rating1 INTEGER,
  rating2 INTEGER,
  rating3 INTEGER,
  rating4 INTEGER,
  publisher INTEGER,
  publishdate DATE
);

ALTER TABLE producer REPLICA IDENTITY FULL;
ALTER TABLE product REPLICA IDENTITY FULL;
ALTER TABLE productfeature REPLICA IDENTITY FULL;
ALTER TABLE producttype REPLICA IDENTITY FULL;
ALTER TABLE productfeatureproduct REPLICA IDENTITY FULL;
ALTER TABLE producttypeproduct REPLICA IDENTITY FULL;
ALTER TABLE vendor REPLICA IDENTITY FULL;
ALTER TABLE offer REPLICA IDENTITY FULL;
ALTER TABLE person REPLICA IDENTITY FULL;
ALTER TABLE review REPLICA IDENTITY FULL;

CREATE PUBLICATION bsbm_pub FOR TABLE
  product, productfeature, productfeatureproduct, producttype, producttypeproduct,
  producer, vendor, offer, person, review;
"""


def copy_bsbm_slice(max_product_nr: int = 200) -> None:
    print(f"[seed] Creating BSBM schema and copying slice (product.nr <= {max_product_nr}) from bsbm_100m...")
    ddl_path = GEN_DIR / "bsbm_base_ddl.sql"
    ddl_path.write_text(BSBM_BASE_DDL)
    psql_dst_file(ddl_path)

    copies = [
        ("product", f"SELECT * FROM product WHERE nr <= {max_product_nr}"),
        ("producer", f"SELECT DISTINCT pr.* FROM producer pr JOIN product p ON p.producer = pr.nr WHERE p.nr <= {max_product_nr}"),
        ("productfeatureproduct", f"SELECT * FROM productfeatureproduct WHERE product <= {max_product_nr}"),
        ("productfeature", f"SELECT DISTINCT pf.* FROM productfeature pf JOIN productfeatureproduct pfp ON pf.nr = pfp.productfeature WHERE pfp.product <= {max_product_nr}"),
        ("producttypeproduct", f"SELECT * FROM producttypeproduct WHERE product <= {max_product_nr}"),
        ("producttype", f"SELECT DISTINCT pt.* FROM producttype pt JOIN producttypeproduct ptp ON pt.nr = ptp.producttype WHERE ptp.product <= {max_product_nr}"),
        ("offer", f"SELECT * FROM offer WHERE product <= {max_product_nr}"),
        ("vendor", f"SELECT DISTINCT v.* FROM vendor v JOIN offer o ON o.vendor = v.nr WHERE o.product <= {max_product_nr}"),
        ("review", f"SELECT * FROM review WHERE product <= {max_product_nr}"),
        ("person", f"SELECT DISTINCT pe.* FROM person pe JOIN review r ON r.person = pe.nr WHERE r.product <= {max_product_nr}"),
    ]

    for tbl, query in copies:
        copy_out = run(["psql", *SRC_PG_ARGS, "-c", f"\\copy ({query}) TO STDOUT WITH (FORMAT csv)"])
        run(
            ["psql", *DST_PG_ARGS, "-v", "ON_ERROR_STOP=1", "-c", f"\\copy {tbl} FROM STDIN WITH (FORMAT csv)"],
            input_text=copy_out.stdout,
            env=DST_PG_ENV,
        )
        cnt = psql_dst(f"SELECT count(*) FROM {tbl}")
        print(f"  {tbl:24s}: {cnt} rows")


def compile_cypher_to_flink(cypher_query: str) -> str:
    p = run([str(CYPHER_LEAN_BIN), "--unified", "cypher", "flink", str(MAPPING_PATH)], input_text=cypher_query)
    return p.stdout.strip()


def generate_flink_pipeline(use_temporal_join: bool = False) -> tuple[Path, Path]:
    """Generate Flink SQL DDL + cypher-lean SELECTs + JDBC upsert sinks + PG sink DDLs."""
    # Ensure mapping exists
    sys.path.insert(0, str(HERE))
    import compile_bsbm_flink as cbf
    # For live CDC + snapshot testing, note an important Flink subtlety:
    # With historical BSBM timestamps (2007-2008) vs CDC op_ts (2026), event-time
    # temporal join `FOR SYSTEM_TIME AS OF p.validfrom` only matches dimension rows
    # whose op_ts <= validfrom! So we test BOTH:
    #   - retract-capable streamJoin (versionedTable) for exact current-state SQL semantics
    #   - temporalJoin (appendStream) to verify Flink 2.2.1 syntax/planning compatibility.
    mapping = cbf.build_bsbm_streaming_mapping(
        offer_append=use_temporal_join,
        review_append=use_temporal_join,
    )
    sys.path.insert(0, str(REPO_ROOT / "tools"))
    import sexp
    MAPPING_PATH.write_text(sexp.dumps(mapping))

    views = {
        "bsbm_mat_offer_vendor": """
            MATCH (o:Offer)-[:VENDOR]->(v:Vendor)
            WHERE o.deliveryDays <= 3 AND v.country = 'US'
            RETURN o.nr AS offer_nr, o.product AS product_nr, o.price AS price, o.validTo AS valid_to, v.nr AS vendor_nr, v.label AS vendor_label
        """,
        "bsbm_mat_offer_product_vendor": """
            MATCH (p:Product)<-[:PRODUCT]-(o:Offer)-[:VENDOR]->(v:Vendor)
            RETURN o.nr AS offer_nr, p.nr AS product_nr, p.label AS product_label,
                   v.label AS vendor_name, v.homepage AS vendor_homepage,
                   o.offerWebpage AS offer_url, o.price AS price, o.deliveryDays AS delivery_days, o.validTo AS valid_to
        """,
        "bsbm_mat_review_person": """
            MATCH (r:Review)-[:REVIEWER]->(p:Person)
            WHERE r.language = 'en'
            RETURN r.nr AS review_nr, r.product AS product_nr, r.title AS title, r.reviewDate AS review_date,
                   p.nr AS person_nr, p.name AS person_name, r.rating1 AS rating1, r.rating2 AS rating2
        """,
        "bsbm_mat_product_feature": """
            MATCH (p:Product)-[:FEATURE]->(f:ProductFeature)
            RETURN p.nr AS product_nr, p.label AS product_label, f.nr AS feature_nr, f.label AS feature_label
        """,
    }

    compiled = {}
    for name, q in views.items():
        sql = compile_cypher_to_flink(q)
        compiled[name] = sql
        print(f"[cypher-lean] Compiled {name}:\n  {sql[:140]}...")

    # PostgreSQL materialized sink DDLs (matching RenderFlink.lean)
    pg_sinks_sql = """
CREATE TABLE IF NOT EXISTS "bsbm_mat_offer_vendor" (
  "nr" BIGINT NOT NULL,
  "__t1_nr" BIGINT NOT NULL,
  "product" BIGINT,
  "price" DOUBLE PRECISION,
  "validto" TIMESTAMP,
  "__t1_label" TEXT COLLATE "C",
  PRIMARY KEY ("nr", "__t1_nr")
);
CREATE INDEX IF NOT EXISTS "idx_bsbm_mat_offer_vendor_product_price"
  ON "bsbm_mat_offer_vendor" ("product", "price");

CREATE TABLE IF NOT EXISTS "bsbm_mat_offer_product_vendor" (
  "nr" BIGINT NOT NULL,
  "__t0_nr" BIGINT NOT NULL,
  "__t2_nr" BIGINT NOT NULL,
  "__t0_label" TEXT COLLATE "C",
  "__t2_label" TEXT COLLATE "C",
  "__t2_homepage" TEXT COLLATE "C",
  "offerwebpage" TEXT COLLATE "C",
  "price" DOUBLE PRECISION,
  "deliverydays" BIGINT,
  "validto" TIMESTAMP,
  PRIMARY KEY ("nr", "__t0_nr", "__t2_nr")
);

CREATE TABLE IF NOT EXISTS "bsbm_mat_review_person" (
  "nr" BIGINT NOT NULL,
  "__t1_nr" BIGINT NOT NULL,
  "product" BIGINT,
  "title" TEXT COLLATE "C",
  "reviewdate" TIMESTAMP,
  "__t1_name" TEXT COLLATE "C",
  "rating1" BIGINT,
  "rating2" BIGINT,
  PRIMARY KEY ("nr", "__t1_nr")
);
CREATE INDEX IF NOT EXISTS "idx_bsbm_mat_review_person_product_date"
  ON "bsbm_mat_review_person" ("product", "reviewdate" DESC);

CREATE TABLE IF NOT EXISTS "bsbm_mat_product_feature" (
  "nr" BIGINT NOT NULL,
  "__t1_product" BIGINT NOT NULL,
  "__t1_productfeature" BIGINT NOT NULL,
  "__t2_nr" BIGINT NOT NULL,
  "label" TEXT COLLATE "C",
  "__t2_label" TEXT COLLATE "C",
  PRIMARY KEY ("nr", "__t1_product", "__t1_productfeature", "__t2_nr")
);
CREATE INDEX IF NOT EXISTS "idx_bsbm_mat_product_feature_feat"
  ON "bsbm_mat_product_feature" ("__t1_productfeature", "nr");
"""

    if use_temporal_join:
        # Note: temporal join SELECTs output `validfrom` / `reviewdate` and omit `__t2_nr`
        pg_sinks_sql = """
CREATE TABLE IF NOT EXISTS "bsbm_mat_offer_vendor" (
  "nr" BIGINT NOT NULL,
  "validfrom" TIMESTAMP,
  "product" BIGINT,
  "price" DOUBLE PRECISION,
  "validto" TIMESTAMP,
  "__t1_nr" BIGINT,
  "__t1_label" TEXT COLLATE "C",
  PRIMARY KEY ("nr")
);
CREATE TABLE IF NOT EXISTS "bsbm_mat_offer_product_vendor" (
  "nr" BIGINT NOT NULL,
  "validfrom" TIMESTAMP,
  "__t0_nr" BIGINT,
  "__t0_label" TEXT COLLATE "C",
  "__t2_label" TEXT COLLATE "C",
  "__t2_homepage" TEXT COLLATE "C",
  "offerwebpage" TEXT COLLATE "C",
  "price" DOUBLE PRECISION,
  "deliverydays" BIGINT,
  "validto" TIMESTAMP,
  PRIMARY KEY ("nr")
);
CREATE TABLE IF NOT EXISTS "bsbm_mat_review_person" (
  "nr" BIGINT NOT NULL,
  "reviewdate" TIMESTAMP,
  "product" BIGINT,
  "title" TEXT COLLATE "C",
  "__t1_nr" BIGINT,
  "__t1_name" TEXT COLLATE "C",
  "rating1" BIGINT,
  "rating2" BIGINT,
  PRIMARY KEY ("nr")
);
CREATE TABLE IF NOT EXISTS "bsbm_mat_product_feature" (
  "nr" BIGINT NOT NULL,
  "__t1_product" BIGINT NOT NULL,
  "__t1_productfeature" BIGINT NOT NULL,
  "__t2_nr" BIGINT NOT NULL,
  "label" TEXT COLLATE "C",
  "__t2_label" TEXT COLLATE "C",
  PRIMARY KEY ("nr", "__t1_product", "__t1_productfeature", "__t2_nr")
);
"""

    pg_sinks_path = GEN_DIR / "bsbm_pg_sinks.sql"
    pg_sinks_path.write_text(pg_sinks_sql)

    def cdc_opts(tbl: str, extra: str = "") -> str:
        return f"""WITH (
  'connector' = 'postgres-cdc',
  'hostname' = 'postgres',
  'port' = '5432',
  'username' = 'postgres',
  'password' = 'postgres',
  'database-name' = 'bsbm_flink',
  'schema-name' = 'public',
  'table-name' = '{tbl}',
  'decoding.plugin.name' = 'pgoutput',
  'slot.name' = 'bsbm_cdc_{tbl}',
  'debezium.database.server.name' = 'bsbm_cdc_{tbl}',
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled',
  'changelog-mode' = 'all'{extra}
)"""

    def jdbc_opts(tbl: str) -> str:
        return f"""WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_flink',
  'table-name' = '{tbl}',
  'username' = 'postgres',
  'password' = 'postgres',
  'sink.buffer-flush.max-rows' = '500',
  'sink.buffer-flush.interval' = '1s'
)"""

    offer_wm = (
        ",\n  WATERMARK FOR `validfrom` AS `validfrom` - INTERVAL '0 00:00:05.000' DAY TO SECOND(3)"
        if use_temporal_join
        else ""
    )
    review_wm = (
        ",\n  WATERMARK FOR `reviewdate` AS `reviewdate` - INTERVAL '0 00:00:05.000' DAY TO SECOND(3)"
        if use_temporal_join
        else ""
    )
    ver_wm = (
        """,
  `op_ts_ltz` TIMESTAMP_LTZ(3) METADATA FROM 'op_ts' VIRTUAL,
  `op_ts` AS CAST(`op_ts_ltz` AS TIMESTAMP(3)),
  WATERMARK FOR `op_ts` AS `op_ts` - INTERVAL '0 00:00:05.000' DAY TO SECOND(3)"""
        if use_temporal_join
        else ""
    )

    if use_temporal_join:
        flink_sinks = f"""
CREATE TABLE `bsbm_mat_offer_vendor` (
  `nr` BIGINT NOT NULL,
  `validfrom` TIMESTAMP(3),
  `product` BIGINT,
  `price` DOUBLE,
  `validto` TIMESTAMP(6),
  `__t1_nr` BIGINT,
  `__t1_label` STRING,
  PRIMARY KEY (`nr`) NOT ENFORCED
) {jdbc_opts('bsbm_mat_offer_vendor')};

CREATE TABLE `bsbm_mat_offer_product_vendor` (
  `nr` BIGINT NOT NULL,
  `validfrom` TIMESTAMP(3),
  `__t0_nr` BIGINT,
  `__t0_label` STRING,
  `__t2_label` STRING,
  `__t2_homepage` STRING,
  `offerwebpage` STRING,
  `price` DOUBLE,
  `deliverydays` BIGINT,
  `validto` TIMESTAMP(6),
  PRIMARY KEY (`nr`) NOT ENFORCED
) {jdbc_opts('bsbm_mat_offer_product_vendor')};

CREATE TABLE `bsbm_mat_review_person` (
  `nr` BIGINT NOT NULL,
  `reviewdate` TIMESTAMP(3),
  `product` BIGINT,
  `title` STRING,
  `__t1_nr` BIGINT,
  `__t1_name` STRING,
  `rating1` BIGINT,
  `rating2` BIGINT,
  PRIMARY KEY (`nr`) NOT ENFORCED
) {jdbc_opts('bsbm_mat_review_person')};

CREATE TABLE `bsbm_mat_product_feature` (
  `nr` BIGINT NOT NULL,
  `__t1_product` BIGINT NOT NULL,
  `__t1_productfeature` BIGINT NOT NULL,
  `__t2_nr` BIGINT NOT NULL,
  `label` STRING,
  `__t2_label` STRING,
  PRIMARY KEY (`nr`, `__t1_product`, `__t1_productfeature`, `__t2_nr`) NOT ENFORCED
) {jdbc_opts('bsbm_mat_product_feature')};
"""
    else:
        flink_sinks = f"""
CREATE TABLE `bsbm_mat_offer_vendor` (
  `nr` BIGINT NOT NULL,
  `__t1_nr` BIGINT NOT NULL,
  `product` BIGINT,
  `price` DOUBLE,
  `validto` TIMESTAMP(6),
  `__t1_label` STRING,
  PRIMARY KEY (`nr`, `__t1_nr`) NOT ENFORCED
) {jdbc_opts('bsbm_mat_offer_vendor')};

CREATE TABLE `bsbm_mat_offer_product_vendor` (
  `nr` BIGINT NOT NULL,
  `__t0_nr` BIGINT NOT NULL,
  `__t2_nr` BIGINT NOT NULL,
  `__t0_label` STRING,
  `__t2_label` STRING,
  `__t2_homepage` STRING,
  `offerwebpage` STRING,
  `price` DOUBLE,
  `deliverydays` BIGINT,
  `validto` TIMESTAMP(6),
  PRIMARY KEY (`nr`, `__t0_nr`, `__t2_nr`) NOT ENFORCED
) {jdbc_opts('bsbm_mat_offer_product_vendor')};

CREATE TABLE `bsbm_mat_review_person` (
  `nr` BIGINT NOT NULL,
  `__t1_nr` BIGINT NOT NULL,
  `product` BIGINT,
  `title` STRING,
  `reviewdate` TIMESTAMP(6),
  `__t1_name` STRING,
  `rating1` BIGINT,
  `rating2` BIGINT,
  PRIMARY KEY (`nr`, `__t1_nr`) NOT ENFORCED
) {jdbc_opts('bsbm_mat_review_person')};

CREATE TABLE `bsbm_mat_product_feature` (
  `nr` BIGINT NOT NULL,
  `__t1_product` BIGINT NOT NULL,
  `__t1_productfeature` BIGINT NOT NULL,
  `__t2_nr` BIGINT NOT NULL,
  `label` STRING,
  `__t2_label` STRING,
  PRIMARY KEY (`nr`, `__t1_product`, `__t1_productfeature`, `__t2_nr`) NOT ENFORCED
) {jdbc_opts('bsbm_mat_product_feature')};
"""

    flink_pipeline = f"""-- Auto-generated BSBM Explore Flink 2.2.1 -> PostgreSQL streaming pipeline
-- Queries compiled by `cypher-lean --unified cypher flink`
SET 'pipeline.name' = 'bsbm-explore-materialize';
SET 'table.exec.mini-batch.enabled' = 'true';
SET 'table.exec.mini-batch.allow-latency' = '500 ms';
SET 'table.exec.mini-batch.size' = '5000';
SET 'table.optimizer.agg-phase-strategy' = 'TWO_PHASE';
SET 'table.exec.source.idle-timeout' = '5 s';

CREATE TABLE `offer` (
  `nr` BIGINT NOT NULL,
  `product` BIGINT,
  `producer` BIGINT,
  `vendor` BIGINT,
  `price` DOUBLE,
  `validfrom` {'TIMESTAMP(3)' if use_temporal_join else 'TIMESTAMP(6)'},
  `validto` TIMESTAMP(6),
  `deliverydays` BIGINT,
  `offerwebpage` STRING,
  PRIMARY KEY (`nr`) NOT ENFORCED{offer_wm}
) {cdc_opts('offer')};

CREATE TABLE `vendor` (
  `nr` BIGINT NOT NULL,
  `label` STRING,
  `homepage` STRING,
  `country` STRING,
  PRIMARY KEY (`nr`) NOT ENFORCED{ver_wm}
) {cdc_opts('vendor')};

CREATE TABLE `product` (
  `nr` BIGINT NOT NULL,
  `label` STRING,
  PRIMARY KEY (`nr`) NOT ENFORCED{ver_wm}
) {cdc_opts('product')};

CREATE TABLE `review` (
  `nr` BIGINT NOT NULL,
  `product` BIGINT,
  `person` BIGINT,
  `reviewdate` {'TIMESTAMP(3)' if use_temporal_join else 'TIMESTAMP(6)'},
  `title` STRING,
  `language` STRING,
  `rating1` BIGINT,
  `rating2` BIGINT,
  PRIMARY KEY (`nr`) NOT ENFORCED{review_wm}
) {cdc_opts('review')};

CREATE TABLE `person` (
  `nr` BIGINT NOT NULL,
  `name` STRING,
  PRIMARY KEY (`nr`) NOT ENFORCED{ver_wm}
) {cdc_opts('person')};

CREATE TABLE `productfeatureproduct` (
  `product` BIGINT NOT NULL,
  `productfeature` BIGINT NOT NULL,
  PRIMARY KEY (`product`, `productfeature`) NOT ENFORCED
) {cdc_opts('productfeatureproduct')};

CREATE TABLE `productfeature` (
  `nr` BIGINT NOT NULL,
  `label` STRING,
  PRIMARY KEY (`nr`) NOT ENFORCED
) {cdc_opts('productfeature')};

{flink_sinks}

BEGIN STATEMENT SET;
  INSERT INTO `bsbm_mat_offer_vendor`
  {compiled['bsbm_mat_offer_vendor']};

  INSERT INTO `bsbm_mat_offer_product_vendor`
  {compiled['bsbm_mat_offer_product_vendor']};

  INSERT INTO `bsbm_mat_review_person`
  {compiled['bsbm_mat_review_person']};

  INSERT INTO `bsbm_mat_product_feature`
  {compiled['bsbm_mat_product_feature']};
END;
"""
    pipeline_path = GEN_DIR / "bsbm_pipeline.sql"
    pipeline_path.write_text(flink_pipeline)
    return pipeline_path, pg_sinks_path


def wait_for_flink_rest(timeout_s: int = 45) -> None:
    deadline = time.time() + timeout_s
    while time.time() < deadline:
        try:
            with urllib.request.urlopen("http://127.0.0.1:18082/overview", timeout=2) as r:
                data = json.loads(r.read().decode())
                if data.get("taskmanagers", 0) >= 1 and data.get("slots-total", 0) >= 1:
                    print(f"[flink] Ready: {data['taskmanagers']} TM, {data['slots-total']} slots")
                    return
        except Exception:
            pass
        time.sleep(1)
    raise RuntimeError("Timed out waiting for Flink JobManager/TaskManager on :18082")


def submit_flink_job() -> None:
    print("[flink] Submitting /work/bsbm_pipeline.sql via sql-client.sh...")
    p = run(
        [
            "docker", "compose", "-f", str(HERE / "docker-compose.yml"),
            "exec", "-T", "jobmanager",
            "/opt/flink/bin/sql-client.sh", "-f", "/work/bsbm_pipeline.sql",
        ],
        check=False,
    )
    print(p.stdout)
    if p.stderr:
        print("STDERR:", p.stderr)
    if p.returncode != 0:
        raise RuntimeError(f"Flink sql-client failed with rc={p.returncode}")


def verify_materialization() -> None:
    checks = [
        (
            "bsbm_mat_offer_vendor",
            "SELECT count(*) FROM offer o JOIN vendor v ON o.vendor = v.nr WHERE o.deliverydays <= 3 AND v.country = 'US'",
        ),
        (
            "bsbm_mat_offer_product_vendor",
            "SELECT count(*) FROM offer o JOIN product p ON o.product = p.nr JOIN vendor v ON o.vendor = v.nr",
        ),
        (
            "bsbm_mat_review_person",
            "SELECT count(*) FROM review r JOIN person p ON r.person = p.nr WHERE r.language = 'en'",
        ),
        (
            "bsbm_mat_product_feature",
            "SELECT count(*) FROM product p JOIN productfeatureproduct pfp ON p.nr = pfp.product JOIN productfeature f ON pfp.productfeature = f.nr",
        ),
    ]

    expected = {tbl: int(psql_dst(q)) for tbl, q in checks}
    print("[verify] Expected materialized row counts from base tables:", expected)

    deadline = time.time() + 45
    while time.time() < deadline:
        actual = {tbl: int(psql_dst(f"SELECT count(*) FROM {tbl}")) for tbl, _ in checks}
        print(f"  actual={actual}")
        if actual == expected:
            print("[verify] EXACT MATCH on all 4 Flink-materialized BSBM views!")
            break
        time.sleep(2)
    else:
        raise RuntimeError(f"Materialized counts did not converge: actual={actual} vs expected={expected}")

    # Live incremental CDC test: insert a new offer + update vendor label
    print("[cdc-live] Inserting a new offer (nr=99999999) for product=1 and a US vendor...")
    us_vendor = psql_dst("SELECT nr FROM vendor WHERE country = 'US' LIMIT 1")
    psql_dst(
        f"INSERT INTO offer (nr, product, producer, vendor, price, validfrom, validto, deliverydays, offerwebpage, publisher, publishdate) "
        f"VALUES (99999999, 1, 1, {us_vendor}, 123.45, TIMESTAMP '2008-06-25 00:00:00', TIMESTAMP '2008-09-25 00:00:00', 2, 'http://example/new-offer', 1, DATE '2008-06-25')"
    )

    deadline = time.time() + 20
    while time.time() < deadline:
        c = int(psql_dst("SELECT count(*) FROM bsbm_mat_offer_vendor WHERE nr = 99999999"))
        c2 = int(psql_dst("SELECT count(*) FROM bsbm_mat_offer_product_vendor WHERE __t0_nr = 99999999"))
        if c == 1 and c2 == 1:
            row = psql_dst("SELECT nr, product, price, __t1_label FROM bsbm_mat_offer_vendor WHERE nr = 99999999")
            print(f"[cdc-live] Incremental CDC insert materialized in Postgres: {row}")
            break
        time.sleep(1)
    else:
        raise RuntimeError("Incremental CDC insert did not appear in materialized views within 20s")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--up", action="store_true", help="Start docker compose stack")
    ap.add_argument("--down", action="store_true", help="Tear down docker compose stack after run")
    ap.add_argument("--max-products", type=int, default=200)
    ap.add_argument("--temporal-join", action="store_true", help="Use appendStream temporalJoin mode")
    args = ap.parse_args()

    compose = ["docker", "compose", "-f", str(HERE / "docker-compose.yml")]
    try:
        if args.up:
            print("[docker] Starting bsbm-flink-test stack...")
            run([*compose, "up", "-d"])
        wait_for_flink_rest()
        copy_bsbm_slice(args.max_products)
        _, pg_sinks_path = generate_flink_pipeline(use_temporal_join=args.temporal_join)
        psql_dst_file(pg_sinks_path)
        submit_flink_job()
        verify_materialization()
    finally:
        if args.down:
            print("[docker] Tearing down bsbm-flink-test stack...")
            run([*compose, "down", "-v"], check=False)


if __name__ == "__main__":
    main()
