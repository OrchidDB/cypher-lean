#!/usr/bin/env python3
"""Gather data-skew statistics for cypher-lean from PostgreSQL, SQLite, CSV, or JSONL.

Produces a `Statistics` document (S-expression for `cypher-lean --statistics ... --skew-rewrite`
or JSON for `tools/flink_plan.py`) containing per-table row counts, indexes, and per-column
distinct counts, NULL counts, top-K most-common values (`frequent`), equi-depth `histogram`
bounds, `avgMultiplicity`, `maxMultiplicity`, and `p99Multiplicity`.

Examples:
  # Profile CSV files and emit S-expression stats + human-readable skew report
  python3 tools/gather_skew_stats.py --csv orders=orders.csv --csv customers=customers.csv \
      --format sexpr --out stats.sexp --report

  # Profile a SQLite database
  python3 tools/gather_skew_stats.py --sqlite app.db --format sexpr --out stats.sexp --report

  # Profile a live PostgreSQL database from pg_stats (+ optional exact top-K skew scan)
  python3 tools/gather_skew_stats.py --postgres-dsn postgresql://localhost/mydb \
      --schema public --exact-skew --format sexpr --out stats.sexp --report
"""

from __future__ import annotations

import argparse
import collections
import csv
import json
import math
import sqlite3
import subprocess
import sys
from pathlib import Path
from typing import Any

# Allow importing sibling tools/sexp.py when invoked from repo root or tools/
sys.path.insert(0, str(Path(__file__).resolve().parent))
import sexp  # noqa: E402


# ---------------------------------------------------------------------------
# Typed scalar parsing (matches CypherLean.StatValue: num | text | bool)
# ---------------------------------------------------------------------------

def parse_stat_value(raw: Any) -> int | float | bool | str | None:
    """Normalize a raw cell value into a JSON/StatValue scalar (or None for NULL)."""
    if raw is None:
        return None
    if isinstance(raw, bool):
        return raw
    if isinstance(raw, int):
        return raw
    if isinstance(raw, float):
        if math.isnan(raw) or math.isinf(raw):
            return None
        return int(raw) if raw.is_integer() and abs(raw) <= 9_000_000_000_000_000 else raw
    s = str(raw).strip()
    if s == "" or s.upper() == "NULL":
        return None
    low = s.lower()
    if low == "true":
        return True
    if low == "false":
        return False
    try:
        return int(s)
    except ValueError:
        pass
    try:
        f = float(s)
        if not (math.isnan(f) or math.isinf(f)):
            return f
    except ValueError:
        pass
    return s


def parse_pg_array(text: str | None) -> list[str]:
    """Parse a PostgreSQL text array literal like `{a,"b,c","d\"e"}` into raw strings."""
    if not text or text == "\\N":
        return []
    s = text.strip()
    if len(s) < 2 or s[0] != "{" or s[-1] != "}":
        return []
    inner = s[1:-1]
    if not inner:
        return []
    out: list[str] = []
    buf: list[str] = []
    in_quotes = False
    escaped = False
    for ch in inner:
        if escaped:
            buf.append(ch)
            escaped = False
        elif in_quotes:
            if ch == "\\":
                escaped = True
            elif ch == '"':
                in_quotes = False
            else:
                buf.append(ch)
        else:
            if ch == '"':
                in_quotes = True
            elif ch == ",":
                out.append("".join(buf))
                buf = []
            else:
                buf.append(ch)
    out.append("".join(buf))
    return out


# ---------------------------------------------------------------------------
# In-memory exact column profiling (used by CSV, JSONL, SQLite)
# ---------------------------------------------------------------------------

def _same_kind(values: list[Any]) -> bool:
    if not values:
        return False
    first_t = type(values[0])
    if first_t in (int, float):
        return all(type(v) in (int, float) and not isinstance(v, bool) for v in values)
    return all(type(v) is first_t for v in values)


def profile_column(
    col_name: str,
    values: list[Any],
    top_k: int = 16,
    hist_buckets: int = 16,
) -> dict[str, Any]:
    """Compute exact ColumnStats (distinct, nulls, frequent, histogram, multiplicities)."""
    nulls = 0
    counts: collections.Counter[Any] = collections.Counter()
    non_null_vals: list[Any] = []
    for raw in values:
        v = parse_stat_value(raw)
        if v is None:
            nulls += 1
        else:
            counts[v] += 1
            non_null_vals.append(v)

    distinct = len(counts)
    non_null = len(non_null_vals)
    entry: dict[str, Any] = {
        "name": col_name,
        "distinct": distinct,
        "nulls": nulls,
    }
    if distinct > 0:
        entry["avgMultiplicity"] = round(non_null / distinct, 4)
        freq_sorted = sorted(counts.values())
        entry["maxMultiplicity"] = freq_sorted[-1]
        p99_idx = min(len(freq_sorted) - 1, max(0, int(math.ceil(0.99 * len(freq_sorted))) - 1))
        entry["p99Multiplicity"] = freq_sorted[p99_idx]

        # Top-K most frequent values (MCVs)
        mcvs = counts.most_common(top_k)
        # Only emit values occurring more than once, or if distinct <= top_k
        frequent = [[val, cnt] for val, cnt in mcvs if cnt > 1 or distinct <= top_k]
        if frequent:
            entry["frequent"] = frequent

        # Equi-depth histogram bounds (ascending values of one kind, as validated by Statistics.validate)
        if hist_buckets >= 2 and non_null >= hist_buckets and _same_kind(non_null_vals):
            sorted_vals = sorted(non_null_vals)
            bounds: list[Any] = []
            for i in range(hist_buckets + 1):
                idx = min(non_null - 1, int(round(i * (non_null - 1) / hist_buckets)))
                val = sorted_vals[idx]
                if not bounds or bounds[-1] <= val:
                    bounds.append(val)
            if len(bounds) >= 2:
                entry["histogram"] = bounds

    return entry


def profile_rows(
    table_name: str,
    col_names: list[str],
    rows: list[dict[str, Any]],
    top_k: int = 16,
    hist_buckets: int = 16,
    indexes: list[list[str]] | None = None,
) -> dict[str, Any]:
    cols_data: dict[str, list[Any]] = {c: [] for c in col_names}
    for row in rows:
        for c in col_names:
            cols_data[c].append(row.get(c))
    table_entry: dict[str, Any] = {
        "name": table_name,
        "rows": len(rows),
        "columns": [
            profile_column(c, cols_data[c], top_k=top_k, hist_buckets=hist_buckets)
            for c in col_names
        ],
    }
    if indexes:
        table_entry["indexes"] = indexes
    return table_entry


# ---------------------------------------------------------------------------
# Sources: CSV, JSONL, SQLite, PostgreSQL
# ---------------------------------------------------------------------------

def gather_from_csv(spec: str, top_k: int, hist_buckets: int) -> dict[str, Any]:
    if "=" in spec:
        table_name, path_s = spec.split("=", 1)
    else:
        path_s = spec
        table_name = Path(path_s).stem
    with open(path_s, newline="", encoding="utf-8") as fh:
        reader = csv.DictReader(fh)
        col_names = list(reader.fieldnames or [])
        rows = list(reader)
    return profile_rows(table_name, col_names, rows, top_k=top_k, hist_buckets=hist_buckets)


def gather_from_jsonl(spec: str, top_k: int, hist_buckets: int) -> dict[str, Any]:
    if "=" in spec:
        table_name, path_s = spec.split("=", 1)
    else:
        path_s = spec
        table_name = Path(path_s).stem
    rows: list[dict[str, Any]] = []
    col_set: list[str] = []
    seen: set[str] = set()
    with open(path_s, encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            obj = json.loads(line)
            if isinstance(obj, dict):
                rows.append(obj)
                for k in obj.keys():
                    if k not in seen:
                        seen.add(k)
                        col_set.append(k)
    return profile_rows(table_name, col_set, rows, top_k=top_k, hist_buckets=hist_buckets)


def gather_from_sqlite(db_path: str, top_k: int, hist_buckets: int) -> list[dict[str, Any]]:
    conn = sqlite3.connect(db_path)
    conn.row_factory = sqlite3.Row
    cur = conn.cursor()
    tables = [
        r[0]
        for r in cur.execute(
            "SELECT name FROM sqlite_master WHERE type='table' AND name NOT LIKE 'sqlite_%' ORDER BY name"
        ).fetchall()
    ]
    out: list[dict[str, Any]] = []
    for tbl in tables:
        col_names = [r[1] for r in cur.execute(f'PRAGMA table_info("{tbl}")').fetchall()]
        indexes: list[list[str]] = []
        for idx in cur.execute(f'PRAGMA index_list("{tbl}")').fetchall():
            idx_name = idx[1]
            idx_cols = [r[2] for r in cur.execute(f'PRAGMA index_info("{idx_name}")').fetchall() if r[2]]
            if idx_cols:
                indexes.append(idx_cols)
        rows = [dict(r) for r in cur.execute(f'SELECT * FROM "{tbl}"').fetchall()]
        out.append(profile_rows(tbl, col_names, rows, top_k=top_k, hist_buckets=hist_buckets, indexes=indexes))
    conn.close()
    return out


def _run_psql(dsn: str, sql: str) -> list[str]:
    proc = subprocess.run(
        ["psql", dsn, "-AtF", "\t", "-c", sql],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"psql failed: {proc.stderr.strip()}")
    return [line for line in proc.stdout.splitlines() if line]


def gather_from_postgres(
    dsn: str,
    schema: str = "public",
    top_k: int = 16,
    exact_skew: bool = False,
    tables_filter: list[str] | None = None,
) -> list[dict[str, Any]]:
    """Gather table & column skew statistics from PostgreSQL `pg_stats` (+ optional exact scan)."""
    rows_map: dict[str, int] = {}
    q_tables = (
        "SELECT c.relname, GREATEST(c.reltuples, 0)::bigint "
        "FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace "
        f"WHERE n.nspname = '{schema}' AND c.relkind IN ('r','p') ORDER BY c.relname"
    )
    for line in _run_psql(dsn, q_tables):
        tname, n = line.split("\t")
        if tables_filter and tname not in tables_filter:
            continue
        rows_map[tname] = int(n)

    # Indexes per table
    idx_map: dict[str, list[list[str]]] = collections.defaultdict(list)
    q_idx = (
        "SELECT t.relname, array_to_string(array_agg(a.attname ORDER BY u.ord), ',') "
        "FROM pg_index ix "
        "JOIN pg_class t ON t.oid = ix.indrelid "
        "JOIN pg_namespace n ON n.oid = t.relnamespace "
        "CROSS JOIN LATERAL unnest(ix.indkey) WITH ORDINALITY AS u(attnum, ord) "
        "JOIN pg_attribute a ON a.attrelid = t.oid AND a.attnum = u.attnum "
        f"WHERE n.nspname = '{schema}' AND u.attnum > 0 "
        "GROUP BY t.relname, ix.indexrelid"
    )
    for line in _run_psql(dsn, q_idx):
        tname, cols_csv = line.split("\t", 1)
        if tname in rows_map:
            idx_map[tname].append(cols_csv.split(","))

    # Column stats from pg_stats including MCVs & histogram bounds
    col_map: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    q_cols = (
        "SELECT s.tablename, s.attname, "
        "CASE WHEN s.n_distinct < 0 THEN (-s.n_distinct * GREATEST(c.reltuples, 0))::bigint "
        "ELSE s.n_distinct::bigint END, "
        "(COALESCE(s.null_frac, 0) * GREATEST(c.reltuples, 0))::bigint, "
        "COALESCE(s.most_common_vals::text, ''), "
        "COALESCE(s.most_common_freqs::text, ''), "
        "COALESCE(s.histogram_bounds::text, '') "
        "FROM pg_stats s JOIN pg_namespace n ON n.nspname = s.schemaname "
        "JOIN pg_class c ON c.relname = s.tablename AND c.relnamespace = n.oid "
        f"WHERE s.schemaname = '{schema}' ORDER BY s.tablename, s.attname"
    )
    for line in _run_psql(dsn, q_cols):
        parts = line.split("\t")
        if len(parts) < 7:
            continue
        tname, col, ndv_s, nulls_s, mcv_s, freq_s, hist_s = parts[:7]
        if tname not in rows_map:
            continue
        t_rows = rows_map[tname]
        ndv = max(0, int(ndv_s))
        nulls = max(0, int(nulls_s))
        non_null = max(0, t_rows - nulls)
        cs: dict[str, Any] = {"name": col, "distinct": ndv, "nulls": nulls}
        if ndv > 0:
            cs["avgMultiplicity"] = round(max(1.0, non_null / ndv), 4)

        mcv_vals = [parse_stat_value(v) for v in parse_pg_array(mcv_s)]
        mcv_freqs = [float(f) for f in parse_pg_array(freq_s) if f]
        frequent: list[list[Any]] = []
        peak = 0
        for val, frac in list(zip(mcv_vals, mcv_freqs))[:top_k]:
            if val is None:
                continue
            cnt = max(1, int(round(frac * t_rows)))
            peak = max(peak, cnt)
            frequent.append([val, cnt])
        if frequent:
            cs["frequent"] = frequent
        if peak > 0:
            cs["maxMultiplicity"] = peak

        hist_vals = [parse_stat_value(v) for v in parse_pg_array(hist_s)]
        hist_clean = [v for v in hist_vals if v is not None]
        if len(hist_clean) >= 2 and _same_kind(hist_clean):
            # Ensure ascending order
            asc = all(hist_clean[i] <= hist_clean[i + 1] for i in range(len(hist_clean) - 1))
            if asc:
                cs["histogram"] = hist_clean

        if exact_skew:
            q_exact = (
                f'WITH g AS (SELECT "{col}" AS v, COUNT(*)::bigint AS c '
                f'FROM "{schema}"."{tname}" WHERE "{col}" IS NOT NULL GROUP BY 1) '
                "SELECT COALESCE(MAX(c), 0), "
                "COALESCE(PERCENTILE_CONT(0.99) WITHIN GROUP (ORDER BY c), 0)::bigint "
                "FROM g"
            )
            ex_lines = _run_psql(dsn, q_exact)
            if ex_lines:
                mx_s, p99_s = ex_lines[0].split("\t")
                mx_i, p99_i = int(mx_s), int(p99_s)
                if mx_i > 0:
                    cs["maxMultiplicity"] = mx_i
                if p99_i > 0:
                    cs["p99Multiplicity"] = p99_i

        col_map[tname].append(cs)

    out: list[dict[str, Any]] = []
    for tname in sorted(rows_map):
        entry: dict[str, Any] = {"name": tname, "rows": rows_map[tname]}
        if col_map.get(tname):
            entry["columns"] = col_map[tname]
        if idx_map.get(tname):
            entry["indexes"] = idx_map[tname]
        out.append(entry)
    return out


# ---------------------------------------------------------------------------
# Human-readable Skew Diagnostics Report (mirrors Statistics.lean thresholds)
# ---------------------------------------------------------------------------

def format_skew_report(
    stats: dict[str, Any],
    min_heavy_frac: float = 0.05,
    min_skew_ratio: float = 5.0,
    min_table_rows: int = 1000,
    min_null_frac: float = 0.20,
) -> str:
    lines = ["=== Data Skew Report ==="]
    any_skew = False
    for tbl in stats.get("tables", []):
        tname = tbl["name"]
        rows = int(tbl.get("rows") or 0)
        for col in tbl.get("columns", []):
            cname = col["name"]
            nulls = int(col.get("nulls") or 0)
            distinct = int(col.get("distinct") or 0)
            non_null = max(0, rows - nulls)
            null_frac = (nulls / rows) if rows > 0 else 0.0
            avg = float(col.get("avgMultiplicity") or (non_null / distinct if distinct > 0 else 1.0))
            freq = col.get("frequent") or []
            max_freq = max((int(c) for _, c in freq), default=0)
            peak = float(col.get("maxMultiplicity") or max(avg, max_freq))
            ratio = (peak / max(1.0, avg)) if peak > 0 else 1.0
            top_frac = (peak / rows) if rows > 0 else 0.0

            hot = [
                (v, int(c))
                for v, c in freq
                if rows >= min_table_rows
                and int(c) >= min_heavy_frac * rows
                and int(c) >= min_skew_ratio * max(1.0, avg)
            ]
            null_skew = rows >= min_table_rows and null_frac >= min_null_frac

            if top_frac >= 0.25 or ratio >= 50.0:
                sclass = "EXTREME"
            elif top_frac >= min_heavy_frac and ratio >= min_skew_ratio:
                sclass = "HEAVY"
            elif ratio >= 2.0:
                sclass = "MODERATE"
            else:
                sclass = "UNIFORM"

            if hot or null_skew or sclass in ("HEAVY", "EXTREME"):
                any_skew = True
                recs = []
                if hot:
                    recs.append("skewJoinSplit / skewAggSplit")
                if null_skew:
                    recs.append("nullSkewJoinFilter")
                hot_str = ", ".join(f"{v!r} ({c}/{rows} = {100.0 * c / rows:.1f}%)" for v, c in hot[:5])
                lines.append(
                    f"  {tname}.{cname}: class={sclass} rows={rows} distinct={distinct} "
                    f"nulls={nulls} ({100.0 * null_frac:.1f}%) avg={avg:.2f} peak={peak:.0f} "
                    f"skewRatio={ratio:.1f}x"
                )
                if hot_str:
                    lines.append(f"    heavy hitters: {hot_str}")
                if recs:
                    lines.append(f"    recommended rewrites: {', '.join(recs)}")
    if not any_skew:
        lines.append("  No skewed columns detected above thresholds.")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Gather data-skew statistics for cypher-lean from PostgreSQL, SQLite, CSV, or JSONL."
    )
    ap.add_argument("--postgres-dsn", help="PostgreSQL connection string (uses psql)")
    ap.add_argument("--schema", default="public", help="PostgreSQL schema (default: public)")
    ap.add_argument("--exact-skew", action="store_true", help="Run exact GROUP BY max/p99 queries on Postgres")
    ap.add_argument("--table", action="append", default=[], help="Filter specific Postgres table(s)")
    ap.add_argument("--sqlite", help="Path to a SQLite database")
    ap.add_argument("--csv", action="append", default=[], help="CSV input as [table=]path.csv (repeatable)")
    ap.add_argument("--jsonl", action="append", default=[], help="JSONL input as [table=]path.jsonl (repeatable)")
    ap.add_argument("--top-k", type=int, default=16, help="Max MCVs per column (default: 16)")
    ap.add_argument("--hist-buckets", type=int, default=16, help="Histogram bucket count (default: 16)")
    ap.add_argument("--format", choices=("sexpr", "json"), default="sexpr", help="Output format (default: sexpr)")
    ap.add_argument("--out", type=Path, default=None, help="Output file path (default: stdout)")
    ap.add_argument("--report", action="store_true", help="Print human-readable skew report to stderr")
    args = ap.parse_args(argv)

    tables: list[dict[str, Any]] = []
    if args.postgres_dsn:
        tables.extend(
            gather_from_postgres(
                args.postgres_dsn,
                schema=args.schema,
                top_k=args.top_k,
                exact_skew=args.exact_skew,
                tables_filter=args.table or None,
            )
        )
    if args.sqlite:
        tables.extend(gather_from_sqlite(args.sqlite, top_k=args.top_k, hist_buckets=args.hist_buckets))
    for spec in args.csv:
        tables.append(gather_from_csv(spec, top_k=args.top_k, hist_buckets=args.hist_buckets))
    for spec in args.jsonl:
        tables.append(gather_from_jsonl(spec, top_k=args.top_k, hist_buckets=args.hist_buckets))

    if not tables:
        ap.error("specify at least one data source: --postgres-dsn, --sqlite, --csv, or --jsonl")

    stats_doc: dict[str, Any] = {"tables": tables}
    rendered = sexp.dumps(stats_doc) if args.format == "sexpr" else json.dumps(stats_doc, indent=2)

    if args.out is not None:
        args.out.write_text(rendered + "\n", encoding="utf-8")
    else:
        print(rendered)

    if args.report:
        print(format_skew_report(stats_doc), file=sys.stderr)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
