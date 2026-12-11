#!/usr/bin/env python3
"""Compile all 11 official BSBM Explore SPARQL queries verbatim through
`cypher-lean --lang sparql --emit sql --dialect postgres` and inspect results.
"""
import shutil
import subprocess
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
BIN = REPO / ".lake" / "build" / "bin" / "cypher-lean"
MAP = REPO / "bench" / "bsbm-vertx" / "bsbm_sparql_mapping.sexp"
SPARQL_DIR = Path("/Users/henneberger/orchiddb/db-sources/fluree-benchmark-db/benchmarks/bsbm/bsbmtools-0.2/queries/explore")
SRC_DESC = REPO / "bench" / "bsbm-vertx" / "queries" / "cypher-lean"
OUT_DIR = REPO / "bench" / "bsbm-vertx" / "queries" / "sparql-lean"
OUT_DIR.mkdir(parents=True, exist_ok=True)

# Dummy BSBM IRI/literal placeholders -> post-compilation BSBM parameter tags
PLACEHOLDERS = [
    ("%ProductType%", "bsbm-inst:ProductType111001", "111001", "$$@ProductType@$$"),
    ("%ProductFeature1%", "bsbm-inst:ProductFeature111002", "111002", "$$@ProductFeature1@$$"),
    ("%ProductFeature2%", "bsbm-inst:ProductFeature111003", "111003", "$$@ProductFeature2@$$"),
    ("%ProductFeature3%", "bsbm-inst:ProductFeature111004", "111004", "$$@ProductFeature3@$$"),
    ("%ProductXYZ%", "<http://www4.wiwiss.fu-berlin.de/bizer/bsbm/v01/instances/dataFromProducer1/Product111005>", "111005", "$$@ProductXYZ@$$"),
    ("%ReviewXYZ%", "<http://www4.wiwiss.fu-berlin.de/bizer/bsbm/v01/instances/dataFromRatingSite1/Review111006>", "111006", "$$@ReviewXYZ@$$"),
    ("%OfferXYZ%", "<http://www4.wiwiss.fu-berlin.de/bizer/bsbm/v01/instances/dataFromVendor1/Offer111007>", "111007", "$$@OfferXYZ@$$"),
    ("%x%", "111008", "111008", "$$@x@$$"),
    ("%y%", "111009", "111009", "$$@y@$$"),
    ("%currentDate%", '"2008-06-20T00:00:00"^^<http://www.w3.org/2001/XMLSchema#dateTime>', "('2008-06-20T00:00')::TIMESTAMP", "$$@currentDate@$$"),
]

ok_count = 0
for qnr in [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12]:
    raw = (SPARQL_DIR / f"query{qnr}.txt").read_text()
    q_in = raw
    for pat, dummy, _, _ in PLACEHOLDERS:
        q_in = q_in.replace(pat, dummy)
    p = subprocess.run(
        [str(BIN), str(MAP), "--lang", "sparql", "--emit", "sql", "--dialect", "postgres"],
        input=q_in, text=True, capture_output=True,
    )
    if p.returncode != 0:
        print(f"=== Q{qnr}: FAILED ===\n{p.stderr.strip()}\n")
        continue
    sql = p.stdout.strip()
    for _, _, num, tag in PLACEHOLDERS:
        sql = sql.replace(num, tag)
    (OUT_DIR / f"query{qnr}.txt").write_text(sql + "\n")
    shutil.copy2(SRC_DESC / f"query{qnr}desc.txt", OUT_DIR / f"query{qnr}desc.txt")
    ok_count += 1
    print(f"=== Q{qnr}: OK ===\n{sql}\n")

print(f"\nCompiled {ok_count}/11 official BSBM Explore SPARQL queries!")
