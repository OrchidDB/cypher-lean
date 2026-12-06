"""Load generated PostgreSQL sinks for the local serving benchmark."""

import os
import sys
import time
from pathlib import Path

from psycopg import sql

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
import flink_bench as fb


root = Path(os.environ.get("WORKLOAD_ROOT", str(Path.home() / "factory_os")))
plan = root / "flink_plan"
dsn = "postgresql://postgres:postgres@127.0.0.1:15440/" + os.environ.get("BENCH_DB", "factoryos_mat")
with fb.pg(dsn) as conn:
    conn.execute("SET temp_file_limit = '4GB'")
    tables = conn.execute("SELECT tablename FROM pg_tables WHERE schemaname='public' AND tablename ~ '^mat_[0-9]+$'")
    for (table,) in tables:
        conn.execute(sql.SQL("DROP TABLE {}").format(sql.Identifier(table)))
    conn.execute((plan / "pg_sinks.sql").read_text())
    start = time.monotonic()
    for block in (plan / "pg_backfill.sql").read_text().split(";\n"):
        if block.strip():
            conn.execute(block)
    conn.execute("ANALYZE")
    print("backfill seconds", round(time.monotonic() - start, 1), flush=True)
    print("empty sinks", [t for (t,) in conn.execute(
        "SELECT relname FROM pg_stat_user_tables WHERE relname ~ '^mat_[0-9]+$' AND n_live_tup=0")], flush=True)
