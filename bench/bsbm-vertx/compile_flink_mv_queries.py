#!/usr/bin/env python3
"""Compile 4 BSBM Explore Flink materialized views via `cypher-lean --unified cypher flink`
and compile residual Cypher queries (Q5, Q8, Q10, Q12) verbatim via `cypher-lean`
against the Flink-materialized PostgreSQL sink tables.
"""
import shutil
import subprocess
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
BIN = REPO / ".lake" / "build" / "bin" / "cypher-lean"
BASE_MAP = REPO / "bench" / "bsbm-vertx" / "bsbm_mapping.sexp"
STREAM_MAP = REPO / "bench" / "bsbm-flink" / "generated" / "bsbm_stream_mapping.sexp"
MV_MAP = REPO / "bench" / "bsbm-vertx" / "bsbm_flink_mv_mapping.sexp"
SRC_Q = REPO / "bench" / "bsbm-vertx" / "queries" / "cypher-lean"
DST_Q = REPO / "bench" / "bsbm-vertx" / "queries" / "cypher-lean-flink"

# 1. Verify all 4 materialized views compile cleanly to Flink SQL via `cypher-lean --unified cypher flink`
FLINK_MVS = {
    "bsbm_mat_product_feat_props": (
        "MATCH (p:Product)-[:FEATURE]->(f:ProductFeature) "
        "RETURN p.nr AS product, f.nr AS productfeature, p.label AS label, "
        "p.propertyNum1 AS propertynum1, p.propertyNum2 AS propertynum2"
    ),
    "bsbm_mat_review_person": (
        "MATCH (r:Review)-[:REVIEWER]->(p:Person) "
        "RETURN r.nr AS nr, r.product AS product, r.language AS language, "
        "r.title AS title, r.text AS text, r.reviewDate AS reviewdate, "
        "p.nr AS person_nr, p.name AS person_name, "
        "r.rating1 AS rating1, r.rating2 AS rating2, r.rating3 AS rating3, r.rating4 AS rating4"
    ),
    "bsbm_mat_offer_vendor": (
        "MATCH (o:Offer)-[:VENDOR]->(v:Vendor) "
        "RETURN o.nr AS nr, o.product AS product, o.price AS price, "
        "o.deliveryDays AS deliverydays, o.validTo AS validto, v.country AS country"
    ),
    "bsbm_mat_offer_product_vendor": (
        "MATCH (o:Offer)-[:PRODUCT]->(p:Product), (o)-[:VENDOR]->(v:Vendor) "
        "RETURN o.nr AS nr, p.nr AS product_nr, p.label AS product_label, "
        "v.label AS vendor_label, v.homepage AS vendor_homepage, "
        "o.offerWebpage AS offerwebpage, o.price AS price, "
        "o.deliveryDays AS deliverydays, o.validTo AS validto"
    ),
}

print("=== 1. Verifying Flink SQL compilation via `cypher-lean --unified cypher flink` ===")
for name, cypher in FLINK_MVS.items():
    p = subprocess.run(
        [str(BIN), "--unified", "cypher", "flink", str(STREAM_MAP)],
        input=cypher, text=True, capture_output=True, check=True,
    )
    print(f"  [OK] {name}: {p.stdout.strip()[:100]}...")

# 2. Extend bsbm_mapping.sexp with the 4 Flink-materialized PG sink tables
base_text = BASE_MAP.read_text()

extra_nodes = """    (map
      (label "MatProductFeatProps")
      (table "bsbm_mat_product_feat_props")
      (key (list "nr" "productfeature"))
      (properties (list
        (list "nr" "nr") (list "productfeature" "productfeature") (list "label" "label")
        (list "propertyNum1" "propertynum1") (list "propertyNum2" "propertynum2")
      ))
    )
    (map
      (label "MatReviewPerson")
      (table "bsbm_mat_review_person")
      (key (list "nr"))
      (properties (list
        (list "nr" "nr") (list "product" "product") (list "language" "language")
        (list "title" "title") (list "text" "text") (list "reviewDate" "reviewdate")
        (list "personNr" "person_nr") (list "personName" "person_name")
        (list "rating1" "rating1") (list "rating2" "rating2") (list "rating3" "rating3") (list "rating4" "rating4")
      ))
    )
    (map
      (label "MatOfferVendor")
      (table "bsbm_mat_offer_vendor")
      (key (list "nr"))
      (properties (list
        (list "nr" "nr") (list "product" "product") (list "price" "price")
        (list "deliveryDays" "deliverydays") (list "validTo" "validto") (list "country" "country")
      ))
    )
    (map
      (label "MatOfferProductVendor")
      (table "bsbm_mat_offer_product_vendor")
      (key (list "nr"))
      (properties (list
        (list "nr" "nr") (list "productNr" "product_nr") (list "productLabel" "product_label")
        (list "vendorLabel" "vendor_label") (list "vendorHomepage" "vendor_homepage")
        (list "offerWebpage" "offerwebpage") (list "price" "price")
        (list "deliveryDays" "deliverydays") (list "validTo" "validto")
      ))
    )
"""

extra_tables = """    (map (name "bsbm_mat_product_feat_props") (columns (list
      (map (name "nr") (type "int64") (nullable false))
      (map (name "productfeature") (type "int64") (nullable false))
      (map (name "label") (type "text") (nullable true))
      (map (name "propertynum1") (type "int64") (nullable true))
      (map (name "propertynum2") (type "int64") (nullable true))
    )) (primaryKey (list "nr" "productfeature")))
    (map (name "bsbm_mat_review_person") (columns (list
      (map (name "nr") (type "int64") (nullable false))
      (map (name "product") (type "int64") (nullable true))
      (map (name "language") (type "text") (nullable true))
      (map (name "title") (type "text") (nullable true))
      (map (name "text") (type "text") (nullable true))
      (map (name "reviewdate") (type "timestamp") (nullable true))
      (map (name "person_nr") (type "int64") (nullable true))
      (map (name "person_name") (type "text") (nullable true))
      (map (name "rating1") (type "int64") (nullable true))
      (map (name "rating2") (type "int64") (nullable true))
      (map (name "rating3") (type "int64") (nullable true))
      (map (name "rating4") (type "int64") (nullable true))
    )) (primaryKey (list "nr")))
    (map (name "bsbm_mat_offer_vendor") (columns (list
      (map (name "nr") (type "int64") (nullable false))
      (map (name "product") (type "int64") (nullable true))
      (map (name "price") (type "double") (nullable true))
      (map (name "deliverydays") (type "int64") (nullable true))
      (map (name "validto") (type "timestamp") (nullable true))
      (map (name "country") (type "text") (nullable true))
    )) (primaryKey (list "nr")))
    (map (name "bsbm_mat_offer_product_vendor") (columns (list
      (map (name "nr") (type "int64") (nullable false))
      (map (name "product_nr") (type "int64") (nullable true))
      (map (name "product_label") (type "text") (nullable true))
      (map (name "vendor_label") (type "text") (nullable true))
      (map (name "vendor_homepage") (type "text") (nullable true))
      (map (name "offerwebpage") (type "text") (nullable true))
      (map (name "price") (type "double") (nullable true))
      (map (name "deliverydays") (type "int64") (nullable true))
      (map (name "validto") (type "timestamp") (nullable true))
    )) (primaryKey (list "nr")))
"""

# Insert extra_nodes right before `  ))\n  (edges (list` and extra_tables right before final `  ))\n)`
assert "  ))\n  (edges (list" in base_text
mv_text = base_text.replace("  ))\n  (edges (list", extra_nodes + "  ))\n  (edges (list", 1)
idx = mv_text.rfind("  ))")
assert idx != -1
mv_text = mv_text[:idx] + extra_tables + mv_text[idx:]
MV_MAP.write_text(mv_text)
print(f"Wrote {MV_MAP}")

# 3. Copy base queries and compile Q5, Q8, Q10, Q12 verbatim via cypher-lean
DST_Q.mkdir(parents=True, exist_ok=True)
for f in SRC_Q.iterdir():
    if f.is_file():
        shutil.copy2(f, DST_Q / f.name)

MV_QUERIES = {
    "query5": (
        """MATCH (a:MatProductFeatProps {nr: 111111}), (b:MatProductFeatProps)
WHERE b.productfeature = a.productfeature
  AND b.nr <> a.nr
  AND b.propertyNum1 < a.propertyNum1 + 120
  AND b.propertyNum1 > a.propertyNum1 - 120
  AND b.propertyNum2 < a.propertyNum2 + 170
  AND b.propertyNum2 > a.propertyNum2 - 170
RETURN DISTINCT b.nr AS product, b.label AS productLabel
ORDER BY productLabel
LIMIT 5""",
        [("111111", "$$@ProductXYZ@$$")],
    ),
    "query8": (
        """MATCH (m:MatReviewPerson)
WHERE m.product = 111111 AND m.language = 'en'
RETURN m.title AS title, m.text AS text, m.reviewDate AS reviewDate,
       m.personNr AS reviewer, m.personName AS reviewerName,
       m.rating1 AS rating1, m.rating2 AS rating2, m.rating3 AS rating3, m.rating4 AS rating4
ORDER BY m.reviewDate DESC
LIMIT 20""",
        [("111111", "$$@ProductXYZ@$$")],
    ),
    "query10": (
        """MATCH (m:MatOfferVendor)
WHERE m.product = 111111 AND m.country = 'US' AND m.deliveryDays <= 3 AND m.validTo > localdatetime('2008-06-20T00:00:00')
RETURN m.nr AS offer, m.price AS price
ORDER BY m.price ASC
LIMIT 10""",
        [("111111", "$$@ProductXYZ@$$"), ("('2008-06-20T00:00')::TIMESTAMP", "$$@currentDate@$$"), ("'2008-06-20T00:00:00'", "$$@currentDate@$$")],
    ),
    "query12": (
        """MATCH (m:MatOfferProductVendor)
WHERE m.nr = 111111
RETURN m.nr AS offer, m.productNr AS productURI, m.productLabel AS productlabel,
       m.vendorLabel AS vendorname, m.vendorHomepage AS vendorhomepage,
       m.offerWebpage AS offerURL, m.price AS price,
       m.deliveryDays AS deliveryDays, m.validTo AS validuntil""",
        [("111111", "$$@OfferXYZ@$$")],
    ),
}

print("\n=== 2. Compiling Q5, Q8, Q10, Q12 verbatim via `cypher-lean` ===")
for qname, (cypher, subs) in MV_QUERIES.items():
    p = subprocess.run(
        [str(BIN), str(MV_MAP), "--emit", "sql", "--dialect", "postgres"],
        input=cypher, text=True, capture_output=True, check=True,
    )
    sql = p.stdout.strip()
    for old, new in subs:
        sql = sql.replace(old, new)
    (DST_Q / f"{qname}.txt").write_text(sql + "\n")
    print(f"--- {qname} ---\n{sql}\n")
