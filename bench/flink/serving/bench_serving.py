"""Serving latency: each materialized query, original (source tables) vs rewritten
(materialized tables), on the seeded bench copy. Server-side execution time from
EXPLAIN ANALYZE, warm cache; several parameter sets per query; results compared."""
import json
import os
import re
import statistics
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
import flink_bench as fb

DSN = "postgresql://postgres:postgres@127.0.0.1:15440/" + os.environ.get("BENCH_DB", "factoryos_mat")
ROOT = Path(os.environ.get("WORKLOAD_ROOT", str(Path.home() / "factory_os")))
PLAN = ROOT / 'flink_plan'
OUT = Path(sys.argv[1])
SELECTED = set(sys.argv[2:])
SETS = int(os.environ.get("SETS", "5"))
FINGERPRINT = os.environ.get("VERIFY") == "fingerprint"
conn = fb.pg(DSN)
conn.execute("SET statement_timeout = '60s'")
conn.execute("SET temp_file_limit = '4GB'")
conn.execute("SELECT setseed(0.7)")
tables = {r[0] for r in conn.execute("SELECT tablename FROM pg_tables WHERE schemaname='public'")}
colsof: dict[str, list[str]] = {}


def cols(t):
    if t not in colsof:
        colsof[t] = [r[0] for r in conn.execute(
            "SELECT column_name FROM information_schema.columns WHERE table_name=%s", (t,))]
    return colsof[t]


def grab(text, name):
    m = re.search(rf"--\s*name:\s*{name}\s+:\w+[^\n]*\n(.*?)(?=^--\s*name:|\Z)", text, re.DOTALL | re.M)
    return re.sub(r"--[^\n]*", "", m.group(1)).split(";")[0].strip()


def aliases(sql):
    out = {}
    for m in re.finditer(r"\b(?:FROM|JOIN)\s+(\w+)(?:\s+(?:AS\s+)?(\w+))?", sql, re.I):
        t, a = m.group(1), m.group(2)
        if t in tables:
            out[t] = t
            if a and a.upper() not in ("ON", "WHERE", "JOIN", "LEFT", "INNER", "CROSS", "GROUP", "ORDER", "LIMIT", "USING"):
                out[a] = t
    return out


def column_for(sql, i, al):
    """The (table, column) a parameter at offset i is compared with."""
    before = sql[:i]
    m = re.search(
        r"(?:(\w+)\.)?(\w+)\s*(?:::\w+)?\s*\)*\s*(<=|>=|<>|!=|=|<|>|I?LIKE|IS NOT DISTINCT FROM)"
        r"\s*(?:(?:ANY|LOWER|UPPER|TRIM|BTRIM)\s*\(\s*)*\(?\s*$",
        before, re.I,
    )
    if not m:
        return None, None
    a, c, op = m.group(1), m.group(2), m.group(3).upper()
    if a and a in al:
        return (al[a], c, op) if c in cols(al[a]) else (None, None)
    for t in dict.fromkeys(al.values()):
        if c in cols(t):
            return t, c, op
    return None, None


def values(sql, params, al):
    """One parameter set: sampled equality values, NULL for optional filters, full ranges."""
    vals = []
    for p in params:
        i = sql.find(p)
        after = sql[i + len(p):i + len(p) + 40]
        tail = re.match(r"\s*\)?\s*::\s*(\w+)(\[\])?", after)
        if p.startswith("sqlc.narg"):
            vals.append(None)
            continue
        if re.search(r"(LIMIT|OFFSET)\s*$", sql[:i], re.I):
            vals.append("0" if sql[:i].rstrip().upper().endswith("OFFSET") else "50")
            continue
        if tail and tail.group(1) == "bool":
            vals.append("false")
            continue
        r = column_for(sql, i, al)
        if not r or r[0] is None:
            return None
        t, c, op = r
        if op in (">=", ">"):
            v = conn.execute(f'SELECT min("{c}")::text FROM "{t}"').fetchone()[0]
        elif op in ("<", "<="):
            v = conn.execute(f'SELECT (max("{c}") + interval \'1 day\')::text FROM "{t}"').fetchone()[0]
        elif "LIKE" in op:
            v = "%a%"
        elif "ANY" in sql[max(0, i - 12):i].upper():
            vs = [x[0] for x in conn.execute(
                f'SELECT "{c}"::text FROM "{t}" WHERE "{c}" IS NOT NULL ORDER BY random() LIMIT 5')]
            v = "{" + ",".join('"' + x.replace('"', '\\"') + '"' for x in vs) + "}"
        else:
            v = conn.execute(f'SELECT "{c}"::text FROM "{t}" WHERE "{c}" IS NOT NULL ORDER BY random() LIMIT 1').fetchone()
            v = v[0] if v else None
        vals.append(v)
    return vals


def run(name, ex):
    times = []
    for _ in range(3):
        pj = conn.execute(f"EXPLAIN (ANALYZE, FORMAT JSON) EXECUTE {name}{ex}").fetchone()[0]
        times.append(pj[0]["Execution Time"])
    return statistics.median(times)


def prepare(name, query):
    conn.execute(f"PREPARE {name} AS {query}")
    if FINGERPRINT:
        # Stream large result sets through a PostgreSQL aggregate to bound client memory.
        conn.execute(f"""
            PREPARE check_{name} AS
            SELECT count(*), sum(hashtextextended(result::text, 0)::numeric),
                   sum(hashtextextended(result::text, 1)::numeric)
            FROM ({query}) AS result
        """)


def compare(ex):
    if FINGERPRINT:
        orig = conn.execute(f"EXECUTE check_o{ex}").fetchone()
        new = conn.execute(f"EXECUTE check_n{ex}").fetchone()
        return orig[0], orig != new
    orig = conn.execute(f"EXECUTE o{ex}").fetchall()
    new = conn.execute(f"EXECUTE n{ex}").fetchall()
    return len(orig), sorted(map(repr, orig)) != sorted(map(repr, new))


rep = json.loads((PLAN / 'workload_report.json').read_text())
standalone = PLAN / "postgres_workload.sql"
standalone_queries = {}
if standalone.is_file():
    sections = re.split(r"^-- Source: (.+)\n", standalone.read_text(), flags=re.M)
    standalone_queries = dict(zip(sections[1::2], sections[2::2]))
results = []
for q in rep['queries']:
    if q['status'] != 'materialized' or (SELECTED and q['name'] not in SELECTED):
        continue
    orig = grab((ROOT / q['file']).read_text(), q['name'])
    if standalone_queries:
        new = grab(standalone_queries[q['file']], q['name'])
    else:
        new = grab((PLAN / 'queries' / q['file']).read_text(), q['name'])
    orig = re.sub(r"sqlc\.embed\((\w+)\)", r"\1.*", orig)
    params = fb._params(orig)
    entry = {"name": q['name'], "file": q['file'], "reads": q.get('reads')}
    try:
        conn.execute("DEALLOCATE ALL")
        prepare("o", fb._numbered(orig, params))
        prepare("n", fb._numbered(new, params))
    except Exception as exc:  # noqa: BLE001
        conn.rollback() if not conn.autocommit else None
        entry["error"] = str(exc).splitlines()[0]
        results.append(entry)
        continue
    al = aliases(orig)
    t_o, t_n, mism, rows = [], [], 0, []
    for _ in range(SETS if params else 1):
        vals = values(orig, params, al) if params else []
        if vals is None:
            entry["skipped"] = "parameter values not derivable"
            break
        ex = "(" + ", ".join("NULL" if v is None else "'" + v.replace("'", "''") + "'" for v in vals) + ")" if params else ""
        try:
            row_count, mismatch = compare(ex)
            mism += mismatch
            rows.append(row_count)
            t_o.append(run("o", ex))
            t_n.append(run("n", ex))
        except Exception as exc:  # noqa: BLE001
            entry["error"] = str(exc).splitlines()[0]
            break
    if t_o:
        entry.update({"origMs": round(statistics.median(t_o), 3), "newMs": round(statistics.median(t_n), 3),
                      "speedup": round(statistics.median(t_o) / max(statistics.median(t_n), 1e-3), 1),
                      "paramSets": len(t_o), "rows": rows, "mismatches": mism})
    results.append(entry)
    print(json.dumps(entry), flush=True)
OUT.write_text(json.dumps(results, indent=1))
