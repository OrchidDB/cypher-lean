LAKE ?= lake
LEAN ?= lean
CARGO ?= CARGO_INCREMENTAL=0 cargo

ifeq ($(shell uname -s),Darwin)
LEAN_CC ?= /usr/bin/clang
# Use the macOS linker with Lean's bundled GMP and libuv archives.
LAKE_ENV = LEAN_CC="$(LEAN_CC)" LIBRARY_PATH="$$( $(LEAN) --print-prefix )/lib$${LIBRARY_PATH:+:$$LIBRARY_PATH}"
endif

.PHONY: build proofs test

# Checks every proof and builds the native library linked into the Rust CLI.
build:
	$(LAKE_ENV) $(LAKE) build CypherLean CypherLean:static
	$(CARGO) build --locked

proofs:
	$(LAKE) build CypherLean

test: build
	$(CARGO) test --locked
