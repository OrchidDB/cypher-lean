LAKE ?= lake
LEAN ?= lean

ifeq ($(shell uname -s),Darwin)
LEAN_CC ?= /usr/bin/clang
# Use the macOS linker with Lean's bundled GMP and libuv archives.
LAKE_ENV = LEAN_CC="$(LEAN_CC)" LIBRARY_PATH="$$( $(LEAN) --print-prefix )/lib$${LIBRARY_PATH:+:$$LIBRARY_PATH}"
endif

.PHONY: build release proofs test conformance conformance-gremlin

build:
	$(LAKE_ENV) $(LAKE) build CypherLean cypher-lean cypher-lower

release: build
	strip .lake/build/bin/cypher-lean .lake/build/bin/cypher-lower

proofs:
	$(LAKE) build CypherLean CypherLean.Proof.GremlinSparqlLaws

test: build
	$(LAKE_ENV) $(LAKE) exe cypher-tests

# SPARQL 1.1 Query reference evaluator and the W3C suite (needs rdflib in .venv).
SPARQL_PYTHON ?= $(if $(wildcard .venv/bin/python),.venv/bin/python,python3)

.PHONY: sparql-spec conformance-sparql

sparql-spec:
	$(LAKE_ENV) $(LAKE) build sparql-spec

flink-workload:
	$(LAKE_ENV) $(LAKE) build flink-workload

conformance-sparql: sparql-spec
	$(SPARQL_PYTHON) tools/sparql_spec.py --out target/sparql-w3c.json

# Gremlin reference evaluator and the TinkerPop feature suite (stdlib only).
conformance-gremlin:
	$(LAKE_ENV) $(LAKE) build gremlin-spec
	python3 tools/gremlin_spec.py --out target/gremlin-tinkerpop.json

conformance: conformance-sparql conformance-gremlin
