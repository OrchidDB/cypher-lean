LAKE ?= lake
LEAN ?= lean

ifeq ($(shell uname -s),Darwin)
LEAN_CC ?= /usr/bin/clang
# Use the macOS linker with Lean's bundled GMP and libuv archives.
LAKE_ENV = LEAN_CC="$(LEAN_CC)" LIBRARY_PATH="$$( $(LEAN) --print-prefix )/lib$${LIBRARY_PATH:+:$$LIBRARY_PATH}"
endif

.PHONY: build release proofs test conformance-gremlin

build:
	$(LAKE_ENV) $(LAKE) build CypherLean cypher-lean cypher-lower

release: build

proofs:
	$(LAKE) build CypherLean

test: build
	$(LAKE_ENV) $(LAKE) exe cypher-tests

conformance-gremlin:
	$(LAKE_ENV) $(LAKE) build gremlin-spec
	python3 tools/gremlin_spec.py --out target/gremlin-tinkerpop.json
