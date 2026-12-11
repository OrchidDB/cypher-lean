#!/usr/bin/env python3
"""Compile all 11 BSBM Explore SPARQL 1.1 queries verbatim via
`cypher-lean --lang sparql --emit sql --dialect postgres` against our
Flink-materialized PostgreSQL sink tables (Q2, Q5, Q7, Q8, Q9, Q10, Q12)
and base tables (Q1, Q3, Q4, Q11).
"""
import shutil
import subprocess
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
BIN = REPO / ".lake" / "build" / "bin" / "cypher-lean"
BASE_MAP = REPO / "bench" / "bsbm-vertx" / "bsbm_sparql_mapping.sexp"
MV_MAP = REPO / "bench" / "bsbm-vertx" / "bsbm_sparql_flink_mv_mapping.sexp"
SRC_Q = REPO / "bench" / "bsbm-vertx" / "queries" / "sparql-lean"
DST_Q = REPO / "bench" / "bsbm-vertx" / "queries" / "sparql-flink"

# Extend bsbm_sparql_mapping.sexp with the 5 Flink-materialized sink tables
base_text = BASE_MAP.read_text()

extra_nodes = """    (map
      (label "MatProductTypeFeat")
      (table "bsbm_mat_product_type_feat")
      (key (list "nr" "producttype" "productfeature"))
      (properties (list
        (list "nr" "nr") (list "productTypeId" "producttype") (list "productFeatureId" "productfeature")
        (list "label" "label") (list "productPropertyNumeric1" "propertynum1")
        (list "productPropertyNumeric2" "propertynum2") (list "productPropertyNumeric3" "propertynum3")
        (list "productPropertyTextual1" "propertytex1")
      ))
    )
    (map
      (label "MatProductDetail")
      (table "bsbm_mat_product_detail")
      (key (list "nr" "feature_nr"))
      (properties (list
        (list "nr" "nr") (list "featureNr" "feature_nr") (list "label" "label") (list "comment" "comment")
        (list "producerLabel" "producer_label") (list "featureLabel" "feature_label")
        (list "productPropertyTextual1" "propertytex1") (list "productPropertyTextual2" "propertytex2")
        (list "productPropertyTextual3" "propertytex3") (list "productPropertyNumeric1" "propertynum1")
        (list "productPropertyNumeric2" "propertynum2") (list "productPropertyTextual4" "propertytex4")
        (list "productPropertyTextual5" "propertytex5") (list "productPropertyNumeric4" "propertynum4")
      ))
    )
    (map
      (label "MatSimilarProduct")
      (table "bsbm_mat_similar_products")
      (key (list "src_nr" "sim_nr"))
      (properties (list
        (list "srcNr" "src_nr") (list "simNr" "sim_nr") (list "simLabel" "sim_label")
      ))
    )
    (map
      (label "MatReviewPerson")
      (table "bsbm_mat_review_person")
      (key (list "nr"))
      (properties (list
        (list "nr" "nr") (list "productId" "product") (list "language" "language")
        (list "title" "title") (list "text" "text") (list "reviewDate" "reviewdate")
        (list "personNr" "person_nr") (list "personName" "person_name")
        (list "personMbox" "person_mbox") (list "personCountry" "person_country")
        (list "personPublisher" "person_publisher") (list "personPublishDate" "person_publishdate")
        (list "rating1" "rating1") (list "rating2" "rating2") (list "rating3" "rating3") (list "rating4" "rating4")
      ))
    )
    (map
      (label "MatOfferVendor")
      (table "bsbm_mat_offer_vendor")
      (key (list "nr"))
      (properties (list
        (list "nr" "nr") (list "productId" "product") (list "price" "price")
        (list "deliveryDays" "deliverydays") (list "validTo" "validto")
        (list "vendorNr" "vendor_nr") (list "vendorLabel" "vendor_label") (list "country" "country")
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

extra_tables = """    (map (name "bsbm_mat_product_type_feat") (columns (list
      (map (name "nr") (type "int64") (nullable false))
      (map (name "producttype") (type "int64") (nullable false))
      (map (name "productfeature") (type "int64") (nullable false))
      (map (name "label") (type "text") (nullable false))
      (map (name "propertynum1") (type "int64") (nullable false))
      (map (name "propertynum2") (type "int64") (nullable false))
      (map (name "propertynum3") (type "int64") (nullable true))
      (map (name "propertytex1") (type "text") (nullable true))
    )) (primaryKey (list "nr" "producttype" "productfeature")))
    (map (name "bsbm_mat_product_detail") (columns (list
      (map (name "nr") (type "int64") (nullable false))
      (map (name "feature_nr") (type "int64") (nullable false))
      (map (name "label") (type "text") (nullable false))
      (map (name "comment") (type "text") (nullable true))
      (map (name "producer_label") (type "text") (nullable false))
      (map (name "feature_label") (type "text") (nullable true))
      (map (name "propertytex1") (type "text") (nullable true))
      (map (name "propertytex2") (type "text") (nullable true))
      (map (name "propertytex3") (type "text") (nullable true))
      (map (name "propertynum1") (type "int64") (nullable false))
      (map (name "propertynum2") (type "int64") (nullable false))
      (map (name "propertytex4") (type "text") (nullable true))
      (map (name "propertytex5") (type "text") (nullable true))
      (map (name "propertynum4") (type "int64") (nullable true))
    )) (primaryKey (list "nr" "feature_nr")))
    (map (name "bsbm_mat_similar_products") (columns (list
      (map (name "src_nr") (type "int64") (nullable false))
      (map (name "sim_nr") (type "int64") (nullable false))
      (map (name "sim_label") (type "text") (nullable false))
    )) (primaryKey (list "src_nr" "sim_nr")))
    (map (name "bsbm_mat_review_person") (columns (list
      (map (name "nr") (type "int64") (nullable false))
      (map (name "product") (type "int64") (nullable false))
      (map (name "language") (type "text") (nullable false))
      (map (name "title") (type "text") (nullable false))
      (map (name "text") (type "text") (nullable true))
      (map (name "reviewdate") (type "timestamp") (nullable false))
      (map (name "person_nr") (type "int64") (nullable false))
      (map (name "person_name") (type "text") (nullable false))
      (map (name "person_mbox") (type "text") (nullable false))
      (map (name "person_country") (type "text") (nullable false))
      (map (name "person_publisher") (type "int64") (nullable true))
      (map (name "person_publishdate") (type "text") (nullable true))
      (map (name "rating1") (type "int64") (nullable true))
      (map (name "rating2") (type "int64") (nullable true))
      (map (name "rating3") (type "int64") (nullable true))
      (map (name "rating4") (type "int64") (nullable true))
    )) (primaryKey (list "nr")))
    (map (name "bsbm_mat_offer_vendor") (columns (list
      (map (name "nr") (type "int64") (nullable false))
      (map (name "product") (type "int64") (nullable false))
      (map (name "price") (type "double") (nullable false))
      (map (name "deliverydays") (type "int64") (nullable false))
      (map (name "validto") (type "timestamp") (nullable false))
      (map (name "vendor_nr") (type "int64") (nullable false))
      (map (name "vendor_label") (type "text") (nullable false))
      (map (name "country") (type "text") (nullable false))
    )) (primaryKey (list "nr")))
    (map (name "bsbm_mat_offer_product_vendor") (columns (list
      (map (name "nr") (type "int64") (nullable false))
      (map (name "product_nr") (type "int64") (nullable false))
      (map (name "product_label") (type "text") (nullable false))
      (map (name "vendor_label") (type "text") (nullable false))
      (map (name "vendor_homepage") (type "text") (nullable false))
      (map (name "offerwebpage") (type "text") (nullable true))
      (map (name "price") (type "double") (nullable false))
      (map (name "deliverydays") (type "int64") (nullable false))
      (map (name "validto") (type "timestamp") (nullable false))
    )) (primaryKey (list "nr")))
"""

assert "  ))\n  (edges (list" in base_text
mv_text = base_text.replace("  ))\n  (edges (list", extra_nodes + "  ))\n  (edges (list", 1)
idx = mv_text.rfind("  ))")
assert idx != -1
mv_text = mv_text[:idx] + extra_tables + mv_text[idx:]
MV_MAP.write_text(mv_text)

DST_Q.mkdir(parents=True, exist_ok=True)
for f in SRC_Q.iterdir():
    if f.is_file():
        shutil.copy2(f, DST_Q / f.name)

SPARQL_MV_QUERIES = {
    "query1": (
        """PREFIX mv: <http://orchiddb.io/mv/>
PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
SELECT ?product ?label
WHERE {
  ?m1 rdf:type mv:MatProductTypeFeat .
  ?m1 mv:productTypeId 111001 .
  ?m1 mv:productFeatureId 111002 .
  ?m1 mv:productPropertyNumeric1 ?v1 .
  FILTER (?v1 > 111008)
  ?m1 mv:nr ?product .
  ?m1 mv:label ?label .
  ?m2 rdf:type mv:MatProductTypeFeat .
  ?m2 mv:productTypeId 111001 .
  ?m2 mv:productFeatureId 111003 .
  ?m2 mv:nr ?product .
}
ORDER BY ?label
LIMIT 10""",
        [("111001", "$$@ProductType@$$"), ("111002", "$$@ProductFeature1@$$"), ("111003", "$$@ProductFeature2@$$"), ("111008", "$$@x@$$")],
    ),
    "query2": (
        """PREFIX mv: <http://orchiddb.io/mv/>
PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
SELECT ?label ?comment ?producer ?productFeature ?propertyTextual1 ?propertyTextual2 ?propertyTextual3
       ?propertyNumeric1 ?propertyNumeric2 ?propertyTextual4 ?propertyTextual5 ?propertyNumeric4
WHERE {
  ?m rdf:type mv:MatProductDetail .
  ?m mv:nr 111005 .
  ?m mv:label ?label .
  ?m mv:comment ?comment .
  ?m mv:producerLabel ?producer .
  ?m mv:featureLabel ?productFeature .
  ?m mv:productPropertyTextual1 ?propertyTextual1 .
  ?m mv:productPropertyTextual2 ?propertyTextual2 .
  ?m mv:productPropertyTextual3 ?propertyTextual3 .
  ?m mv:productPropertyNumeric1 ?propertyNumeric1 .
  ?m mv:productPropertyNumeric2 ?propertyNumeric2 .
  OPTIONAL { ?m mv:productPropertyTextual4 ?propertyTextual4 }
  OPTIONAL { ?m mv:productPropertyTextual5 ?propertyTextual5 }
  OPTIONAL { ?m mv:productPropertyNumeric4 ?propertyNumeric4 }
}""",
        [("111005", "$$@ProductXYZ@$$")],
    ),
    "query3": (
        """PREFIX mv: <http://orchiddb.io/mv/>
PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
SELECT ?product ?label
WHERE {
  ?m1 rdf:type mv:MatProductTypeFeat .
  ?m1 mv:productTypeId 111001 .
  ?m1 mv:productFeatureId 111002 .
  ?m1 mv:productPropertyNumeric1 ?p1 .
  FILTER (?p1 > 111008)
  ?m1 mv:productPropertyNumeric3 ?p3 .
  FILTER (?p3 < 111009)
  ?m1 mv:nr ?product .
  ?m1 mv:label ?label .
  OPTIONAL {
    ?m2 rdf:type mv:MatProductTypeFeat .
    ?m2 mv:productTypeId 111001 .
    ?m2 mv:productFeatureId 111003 .
    ?m2 mv:nr ?product .
    ?m2 mv:label ?testVar .
  }
  FILTER (!bound(?testVar))
}
ORDER BY ?label
LIMIT 10""",
        [("111001", "$$@ProductType@$$"), ("111002", "$$@ProductFeature1@$$"), ("111003", "$$@ProductFeature2@$$"), ("111008", "$$@x@$$"), ("111009", "$$@y@$$")],
    ),
    "query4": (
        """PREFIX mv: <http://orchiddb.io/mv/>
PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
SELECT DISTINCT ?product ?label ?propertyTextual
WHERE {
  {
    ?m1 rdf:type mv:MatProductTypeFeat .
    ?m1 mv:productTypeId 111001 .
    ?m1 mv:productFeatureId 111002 .
    ?m1 mv:productPropertyNumeric1 ?p1 .
    FILTER (?p1 > 111008)
    ?m1 mv:nr ?product .
    ?m1 mv:label ?label .
    ?m1 mv:productPropertyTextual1 ?propertyTextual .
    ?m2 rdf:type mv:MatProductTypeFeat .
    ?m2 mv:productTypeId 111001 .
    ?m2 mv:productFeatureId 111003 .
    ?m2 mv:nr ?product .
  } UNION {
    ?m1 rdf:type mv:MatProductTypeFeat .
    ?m1 mv:productTypeId 111001 .
    ?m1 mv:productFeatureId 111002 .
    ?m1 mv:productPropertyNumeric2 ?p2 .
    FILTER (?p2 > 111009)
    ?m1 mv:nr ?product .
    ?m1 mv:label ?label .
    ?m1 mv:productPropertyTextual1 ?propertyTextual .
    ?m2 rdf:type mv:MatProductTypeFeat .
    ?m2 mv:productTypeId 111001 .
    ?m2 mv:productFeatureId 111004 .
    ?m2 mv:nr ?product .
  }
}
ORDER BY ?label
OFFSET 5
LIMIT 10""",
        [("111001", "$$@ProductType@$$"), ("111002", "$$@ProductFeature1@$$"), ("111003", "$$@ProductFeature2@$$"), ("111004", "$$@ProductFeature3@$$"), ("111008", "$$@x@$$"), ("111009", "$$@y@$$")],
    ),
    "query5": (
        """PREFIX mv: <http://orchiddb.io/mv/>
PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
SELECT ?product ?productLabel
WHERE {
  ?m rdf:type mv:MatSimilarProduct .
  ?m mv:srcNr 111005 .
  ?m mv:simNr ?product .
  ?m mv:simLabel ?productLabel .
}
ORDER BY ?productLabel
LIMIT 5""",
        [("111005", "$$@ProductXYZ@$$")],
    ),
    "query7": (
        """PREFIX mv: <http://orchiddb.io/mv/>
PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#>
PREFIX xsd: <http://www.w3.org/2001/XMLSchema#>
SELECT ?productLabel ?offer ?price ?vendor ?vendorTitle ?review ?revTitle ?reviewer ?revName ?rating1 ?rating2
WHERE {
  <http://bsbm/Product111005> rdfs:label ?productLabel .
  OPTIONAL {
    ?o rdf:type mv:MatOfferVendor .
    ?o mv:productId 111005 .
    ?o mv:country "DE" .
    ?o mv:validTo ?date .
    FILTER (?date > "2008-06-20T00:00:00"^^xsd:dateTime)
    ?o mv:nr ?offer .
    ?o mv:price ?price .
    ?o mv:vendorNr ?vendor .
    ?o mv:vendorLabel ?vendorTitle .
  }
  OPTIONAL {
    ?r rdf:type mv:MatReviewPerson .
    ?r mv:productId 111005 .
    ?r mv:nr ?review .
    ?r mv:title ?revTitle .
    ?r mv:personNr ?reviewer .
    ?r mv:personName ?revName .
    OPTIONAL { ?r mv:rating1 ?rating1 }
    OPTIONAL { ?r mv:rating2 ?rating2 }
  }
}""",
        [("111005", "$$@ProductXYZ@$$"), ("('2008-06-20T00:00')::TIMESTAMP", "$$@currentDate@$$")],
    ),
    "query8": (
        """PREFIX mv: <http://orchiddb.io/mv/>
PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
SELECT ?title ?text ?reviewDate ?reviewer ?reviewerName ?rating1 ?rating2 ?rating3 ?rating4
WHERE {
  ?r rdf:type mv:MatReviewPerson .
  ?r mv:productId 111005 .
  ?r mv:title ?title .
  ?r mv:text ?text .
  FILTER langMatches(lang(?text), "EN")
  ?r mv:reviewDate ?reviewDate .
  ?r mv:personNr ?reviewer .
  ?r mv:personName ?reviewerName .
  OPTIONAL { ?r mv:rating1 ?rating1 }
  OPTIONAL { ?r mv:rating2 ?rating2 }
  OPTIONAL { ?r mv:rating3 ?rating3 }
  OPTIONAL { ?r mv:rating4 ?rating4 }
}
ORDER BY DESC(?reviewDate)
LIMIT 20""",
        [("111005", "$$@ProductXYZ@$$")],
    ),
    "query9": (
        """PREFIX mv: <http://orchiddb.io/mv/>
PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
SELECT ?nr ?name ?mbox_sha1sum ?country ?publisher ?publishDate
WHERE {
  ?r rdf:type mv:MatReviewPerson .
  ?r mv:nr 111006 .
  ?r mv:personNr ?nr .
  ?r mv:personName ?name .
  ?r mv:personMbox ?mbox_sha1sum .
  ?r mv:personCountry ?country .
  ?r mv:personPublisher ?publisher .
  ?r mv:personPublishDate ?publishDate .
}""",
        [("111006", "$$@ReviewXYZ@$$")],
    ),
    "query10": (
        """PREFIX mv: <http://orchiddb.io/mv/>
PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
PREFIX xsd: <http://www.w3.org/2001/XMLSchema#>
SELECT ?offer ?price
WHERE {
  ?o rdf:type mv:MatOfferVendor .
  ?o mv:productId 111005 .
  ?o mv:country "US" .
  ?o mv:deliveryDays ?deliveryDays .
  FILTER (?deliveryDays <= 3)
  ?o mv:validTo ?date .
  FILTER (?date > "2008-06-20T00:00:00"^^xsd:dateTime)
  ?o mv:nr ?offer .
  ?o mv:price ?price .
}
ORDER BY xsd:double(str(?price))
LIMIT 10""",
        [("111005", "$$@ProductXYZ@$$"), ("('2008-06-20T00:00')::TIMESTAMP", "$$@currentDate@$$")],
    ),
    "query12": (
        """PREFIX mv: <http://orchiddb.io/mv/>
PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
CONSTRUCT {
  <http://bsbm/Offer111007> mv:product ?productURI .
  <http://bsbm/Offer111007> mv:productlabel ?productlabel .
  <http://bsbm/Offer111007> mv:vendor ?vendorname .
  <http://bsbm/Offer111007> mv:vendorhomepage ?vendorhomepage .
  <http://bsbm/Offer111007> mv:offerURL ?offerURL .
  <http://bsbm/Offer111007> mv:price ?price .
  <http://bsbm/Offer111007> mv:deliveryDays ?deliveryDays .
  <http://bsbm/Offer111007> mv:validuntil ?validTo
}
WHERE {
  ?m rdf:type mv:MatOfferProductVendor .
  ?m mv:nr 111007 .
  ?m mv:productNr ?productURI .
  ?m mv:productLabel ?productlabel .
  ?m mv:vendorLabel ?vendorname .
  ?m mv:vendorHomepage ?vendorhomepage .
  ?m mv:offerWebpage ?offerURL .
  ?m mv:price ?price .
  ?m mv:deliveryDays ?deliveryDays .
  ?m mv:validTo ?validTo .
}""",
        [("111007", "$$@OfferXYZ@$$")],
    ),
}

for qname, (sparql, subs) in SPARQL_MV_QUERIES.items():
    p = subprocess.run(
        [str(BIN), str(MV_MAP), "--lang", "sparql", "--emit", "sql", "--dialect", "postgres"],
        input=sparql, text=True, capture_output=True, check=True,
    )
    sql = p.stdout.strip()
    for old, new in subs:
        sql = sql.replace(old, new)
    (DST_Q / f"{qname}.txt").write_text(sql + "\n")
    print(f"=== {qname}: OK ===\n{sql}\n")

print("ALL 11 SPARQL + FLINK MV QUERIES READY!")
