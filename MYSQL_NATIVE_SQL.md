# MySQL native SQL profile

Use MySQL 8.0.17+ (not MariaDB):

```sh
printf "MATCH (p:Person) RETURN p.id AS id ORDER BY id SKIP 1 LIMIT 5" |
  .lake/build/bin/cypher-lean examples/mapping.sexp --emit sql --dialect mysql
```

Compile requests also accept `(dialect "mysql")`. No Rust changes, stored
functions, session SQL modes, or registered helpers are required.

## Supported

* Scalar table columns: integer, double, text, boolean, date; table cross joins
  and filters; unordered derived queries.
* Scalar literals, same-type comparisons, boolean expressions, null tests,
  homogeneous CASE, numeric addition/subtraction/multiplication and text concat.
* Unicode text length, lower/upper; count/count-distinct and non-text min/max.
* Numeric DISTINCT/grouping, explicit null ordering, LIMIT and OFFSET (including
  offset without a limit). Identifiers use escaped backticks, strings use UTF-8
  byte-valued CHAR expressions so backslash SQL modes cannot change literals.
* Date string literals in MySQL's supported 1000..9999 year range, mapped DATE
  columns, and nullable `{"$date":"YYYY-MM-DD"}` JSON results.
* The shared NativeTemporal module exposes MySQL DIV, DATE_ADD, DATEDIFF and
  ISO calendar-field primitives, but the scalar renderer does not yet route
  temporal property access, arithmetic, truncation, or dynamic constructors
  through them. Only validated date string literals and mapped DATE columns
  are supported. Dynamic constructors are rejected rather than approximated.

Text comparison and count-distinct use binary operands to avoid case-folding
and trailing-space-insensitive SQL collations. Text DISTINCT/grouping/min/max
are rejected; final date DISTINCT/grouping is also rejected. MySQL's Unicode
case conversion tables govern lower/upper.

## Explicitly unsupported

MySQL has **no SQL arrays**. This profile rejects list/map/mixed-type values,
UNWIND, ordered collect, list comprehensions, and compound temporal values rather
than emitting ARRAY, UNNEST, lambda, or struct SQL. Optimizations may eliminate a
list operation (for example singleton UNWIND), in which case its scalar lowering
is supported. DialectOps reserves JSON syntax for future structured-value support;
it does not promise list support today. JSON is used for final date-result
encoding, not as a list substitute.

UNION ALL, optional/lateral/recursive matches, table functions, mixed numeric
comparisons/arithmetic, division/remainder/power, general function calls and
runtime Cypher-error expressions are also outside this profile. Unsupported
constructs return `unsupported in MySQL: ...`.

The scalar renderer deliberately bypasses the other engines' array-valued row
ordinal machinery. Unordered queries have database-defined row order. Ordered
derived queries are rejected because MySQL can discard their ordering. Ties in
an explicit ORDER BY are not stable; include a unique key when this matters.
Integer overflow follows MySQL errors, not tagged Cypher errors. Stored DATE
columns must contain valid non-zero dates. `--no-fold` does not change this
profile; date strings are validated by Lean in either mode.

## Validation

Lean regression tests cover parsing, quoting, arithmetic, booleans, CASE,
UTF-8 literal encoding, binary text equality, Unicode length, date
serialization/calendar primitives, count, ordering/paging, and unsupported
lists/temporal expressions. Build and run with:

```sh
LEAN_CC=/usr/bin/clang LIBRARY_PATH=$(lean --print-prefix)/lib lake build CypherLean cypher-tests cypher-lean
LEAN_CC=/usr/bin/clang LIBRARY_PATH=$(lean --print-prefix)/lib .lake/build/bin/cypher-tests
```

These are SQL-generation tests, not live MySQL integration or TCK conformance.
