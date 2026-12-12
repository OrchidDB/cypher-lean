---
id: "col.simd-teddy-multipath"
title: "SIMD Teddy multi-pattern word search"
---

Evaluating a disjunction of many substring or keyword predicates (`msg LIKE '%err%' OR msg LIKE '%timeout%' OR ...`) one pattern at a time requires either repeated passes over the string column or a large finite automaton that misses L1 cache. SIMD Teddy multi-pattern search (a vectorized shift-and / nibble-mask fingerprinting technique popularized in modern regex engines) evaluates all candidate patterns simultaneously in a single vectorized pass over contiguous columnar string buffers.

Each pattern's 2-byte or 3-byte prefix fingerprint is hashed into small 16-entry nibble lookup tables that fit in SIMD registers (AVX2 or AVX-512). Streaming input bytes through vectorized byte shuffles (`pshufb`) and bitwise ANDs across shifted lanes produces a bitmask of candidate match offsets and bucket IDs; only the rare positions with non-zero candidate bits trigger exact pattern and word-boundary verification. This eliminates per-pattern scan passes and reduces CPU work to a few instructions per 32- or 64-byte chunk.

#### Example

```sql
SELECT event_id
FROM logs
WHERE message LIKE '%timeout%'
   OR message LIKE '%refused%'
   OR message LIKE '%reset%'
   OR message LIKE '%unreachable%';
```

```text
-- before: 4 separate substring scans (or DFA transitions) per row over message

-- after: single AVX2/AVX-512 Teddy pass over contiguous message buffer
--   nibble masks filter 32/64 bytes/cycle -> verify exact match only at candidate hits
```

#### When it is valid

- Every disjunct has a fixed literal anchor of at least 2–3 bytes (the Teddy fingerprint length); shorter patterns or pure wildcards must fall back to another matcher.
- Case-insensitive matching requires either ASCII case-folding in the nibble masks or pre-normalized buffers; full Unicode case folding cannot be represented purely in byte-level masks unless folded beforehand.
- Word-boundary semantics (token search vs. raw substring) must be enforced during the candidate verification step, and matches must not straddle boundaries between adjacent strings in a concatenated columnar buffer.

#### Pitfalls

- When the pattern set grows too large for the available SIMD mask buckets (typically more than 8–64 buckets depending on register width), false-positive verification rates spike and an Aho-Corasick automaton or inverted index becomes faster.
