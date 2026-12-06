"""Seed the local serving benchmark, or extend selected synthetic tables to ROWS."""

import argparse
import json
import os
import sys
from pathlib import Path

from psycopg import sql

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
import flink_bench as fb


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extend", metavar="TABLE", nargs="+")
    args = parser.parse_args()
    dsn = "postgresql://postgres:postgres@127.0.0.1:15440/" + os.environ.get("BENCH_DB", "factoryos_mat")
    rows = int(os.environ.get("ROWS", "200000"))
    fanout = int(os.environ.get("FANOUT", "5000"))
    with fb.pg(dsn) as conn:
        tables = [r[0] for r in conn.execute(
            "SELECT tablename FROM pg_tables WHERE schemaname='public' "
            "AND tablename <> 'goose_db_version' AND tablename !~ '^mat_[0-9]+$' ORDER BY 1")]
        report = {}
        if args.extend:
            unknown = set(args.extend) - set(tables)
            if unknown:
                parser.error(f"unknown benchmark tables: {', '.join(sorted(unknown))}")
            report["seed"] = {}
            for table in dict.fromkeys(args.extend):
                existing = conn.execute(sql.SQL("SELECT count(*) FROM {}").format(sql.Identifier(table))).fetchone()[0]
                if existing >= rows:
                    print(f"{table}: {existing} rows, already at target", flush=True)
                    continue
                result = fb._seed_one(dsn, table, tables.index(table), rows - existing, fanout, start=existing + 1)
                report["seed"][table] = result
                print(f"{table}: {result}", flush=True)
        else:
            fb.seed(conn, tables, rows, fanout, report, dsn)
    failed = {t: v["error"] for t, v in report["seed"].items() if v.get("error")}
    if failed:
        sys.exit(json.dumps(failed))


if __name__ == "__main__":
    main()
