#!/usr/bin/env python3
"""Run graph-independent openCypher cases as native SQL emitted by the Lean compiler.

Each read scenario that needs no fixture, graph pattern, or registered procedure is
compiled by `cypher-lean --compile-request` with an empty mapping. Exact temporal
transport is off, so Lean does not fold closed temporal expressions: the target
engine must compute every value. The SQL runs on the chosen engine and the result
is judged against the pinned catalog.

PostgreSQL SQL comes from the full PostgreSQL renderer. DuckDB and Trino SQL comes
from `CypherLean/Sql/Portable.lean`, which rejects constructs outside its declared
profile; those cases are reported as `compile-rejected`, with the reason.

Needs `lark` and `json5`, plus `psycopg` for PostgreSQL (`GRAPH_PG_URL`), `duckdb`
for DuckDB, and a Trino coordinator at `ORCHIDDB_TEST_TRINO_URL` for Trino.
"""
import argparse
from collections import Counter
from datetime import date, datetime, time
import json
import math
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
from urllib.request import Request, urlopen

import sexp
from tck_spec import BINARY, CATALOG, CYPHER_QUOTED, judge_strict, scenario

EMPTY_MAPPING = {'tables': [], 'nodes': [], 'edges': []}
TEMPORAL_TAGS = ('$date', '$localtime', '$time', '$localdatetime', '$datetime', '$duration')
QUERY_SECONDS = 60
CYPHER_ERROR = re.compile(r'CypherError:(\w+)')


def parameter(value):
    if isinstance(value, list):
        return [parameter(item) for item in value]
    if isinstance(value, dict):
        if value.keys() == {'$bits'}:
            return struct.unpack('<d', int(value['$bits']).to_bytes(8, 'little'))[0]
        return {key: parameter(item) for key, item in value.items()}
    return value


def graph_independent(selected):
    for case in selected:
        built, skip = scenario(case)
        if skip:
            continue
        message, expected = built
        query = CYPHER_QUOTED.sub('', message['query'])
        if (message['setup'] or message['procedures']
                or re.search(r'\b(MATCH|CALL|CREATE|MERGE)\b', query, re.I)):
            continue
        yield case['id'], message, expected


def compile_sql(lean, query, params, dialect, mapping=EMPTY_MAPPING, fold=True):
    request = {'query': query, 'mapping': mapping, 'params': params, 'dialect': dialect, 'fold': fold}
    done = subprocess.run([str(lean), '--compile-request'], input=sexp.dumps(request),
                          capture_output=True, text=True)
    output = (done.stdout or done.stderr).strip()
    return (output, None) if done.returncode == 0 else (None, output)


def lean_error(message):
    """Split a Lean compile failure into the reply field the judge expects."""
    stage, _, detail = message.partition(': ')
    if stage == 'parse':
        code, _, text = detail.partition(': ')
        return {'parse_error': text, 'parse_error_code': code}
    code = re.search(r'\b([A-Z][A-Za-z]+)\b', detail)
    return {'compile_error': code[1] if code else detail, 'detail': message}


def cypher_date(value):
    """Cypher's ISO text for an engine DATE: astronomical years, `+` above 9999."""
    if value is None:
        return None
    if isinstance(value, date):
        year, rest = value.year, value.isoformat()[-6:]
    else:
        match = re.fullmatch(r'([+-]?)(\d+)(-\d\d-\d\d)( \(?BC\)?)?', value)
        if not match:
            return value
        year = int(match[2]) * (-1 if match[1] == '-' else 1)
        if match[4]:
            year = 1 - year
        rest = match[3]
    if year < 0:
        return f'-{-year:04d}{rest}'
    return f'+{year}{rest}' if year > 9999 else f'{year:04d}{rest}'


def postgres_value(value, sql_type):
    """Normalize PostgreSQL's JSON rendering of a typed value to the TCK text forms."""
    if value is None:
        return None
    if sql_type.startswith('_') and isinstance(value, list):
        return [postgres_value(item, sql_type[1:]) for item in value]
    if sql_type == 'date':
        return cypher_date(value)
    if sql_type in ('float4', 'float8'):
        return {'$float': value} if value in ('NaN', 'Infinity', '-Infinity') else float(value)
    if sql_type in ('time', 'timetz', 'timestamp', 'timestamptz'):
        match = re.fullmatch(r'(.*\d\d:\d\d):00((?:\.\d+)?(?:[+-]\d\d(?::\d\d(?::\d\d)?)?)?)?', value)
        if match and not (match[2] or '').startswith('.'):
            value = match[1] + (match[2] or '')
        if sql_type in ('timetz', 'timestamptz'):
            if re.search(r'[+-]\d\d$', value):
                value += ':00'
            if value.endswith('+00:00'):
                value = value[:-6] + 'Z'
    if sql_type == 'jsonb':
        return carrier(value)
    return value


def carrier(value):
    if isinstance(value, list):
        return [carrier(item) for item in value]
    if isinstance(value, dict):
        for tag in TEMPORAL_TAGS:
            if tag in value:
                return value[tag]
        return {key: carrier(item) for key, item in value.items()}
    return value


class Postgres:
    def __init__(self, url):
        import psycopg
        self.psycopg = psycopg
        self.db = psycopg.connect(url, autocommit=True)
        self.db.execute("SET TIME ZONE 'UTC'")
        # A runaway query must fail as a runtime error, not exhaust the server.
        self.db.execute(f"SET statement_timeout = '{QUERY_SECONDS}s'")
        self.db.execute("SET temp_file_limit = '1GB'")
        self.types = dict(self.db.execute('SELECT oid, typname FROM pg_type').fetchall())

    def execute(self, sql):
        self.db.execute(sql)

    def run(self, sql):
        names = None
        try:
            cursor = self.db.execute(f'SELECT to_jsonb(_row) FROM ({sql}) AS _row')
            probe = self.db.execute(f'SELECT * FROM ({sql}) AS _row LIMIT 0')
            names = [(d.name, self.types.get(d.type_code, '?')) for d in probe.description]
            rows = [row[0] for row in cursor.fetchall()]
        except self.psycopg.Error as error:
            message = str(error).splitlines()[0]
            code = CYPHER_ERROR.search(message)
            return {'runtime_error': message, 'runtime_error_code': code[1] if code else None}
        return {'columns': [name for name, _ in names],
                'rows': [[postgres_value(row[name], ty) for name, ty in names] for row in rows]}


def runtime_error(message):
    code = CYPHER_ERROR.search(message)
    return {'runtime_error': message, 'runtime_error_code': code[1] if code else None}


def plain(value):
    """Convert a driver value to the catalog's wire form."""
    if isinstance(value, (list, tuple)):
        return [plain(item) for item in value]
    if isinstance(value, dict):
        return {key: plain(item) for key, item in value.items()}
    if isinstance(value, (date, datetime, time)):
        return value.isoformat()
    if isinstance(value, float) and not math.isfinite(value):
        return {'$float': 'NaN' if math.isnan(value) else 'Infinity' if value > 0 else '-Infinity'}
    return value


class DuckDB:
    def __init__(self):
        import duckdb
        self.duckdb = duckdb
        self.db = duckdb.connect()
        self.db.execute("SET max_temp_directory_size = '1GB'")

    def execute(self, sql):
        self.db.execute(sql)

    def run(self, sql):
        import threading
        timer = threading.Timer(QUERY_SECONDS, self.db.interrupt)
        timer.start()
        try:
            return self._run(sql)
        finally:
            timer.cancel()

    def _run(self, sql):
        try:
            # Read DATE columns as text: Python dates cannot hold BC or five-digit years.
            cursor = self.db.execute(sql)
            columns = [d[0] for d in cursor.description]
            types = [str(d[1]) for d in cursor.description]
            if 'DATE' in types:
                listed = ', '.join(f'CAST("_q"."{name}" AS VARCHAR)' if ty == 'DATE' else f'"_q"."{name}"'
                                   for name, ty in zip(columns, types, strict=True))
                cursor = self.db.execute(f'SELECT {listed} FROM ({sql}) AS "_q"')
            rows = cursor.fetchall()
        except self.duckdb.Error as error:
            return runtime_error(str(error).splitlines()[0])
        return {'columns': columns, 'rows': [[duckdb_value(v, ty) for v, ty in zip(row, types, strict=True)]
                                             for row in rows]}


def duckdb_value(value, ty):
    if ty == 'DATE':
        return cypher_date(value)
    if ty == 'JSON' and value is not None:
        return carrier(json.loads(value))
    return plain(value)


class Trino:
    def __init__(self, endpoint, catalog=None, schema=None):
        self.endpoint = endpoint.rstrip('/')
        self.headers = {'X-Trino-User': os.environ.get('ORCHIDDB_TEST_TRINO_USER', 'admin')}
        if catalog:
            self.headers.update({'X-Trino-Catalog': catalog, 'X-Trino-Schema': schema or 'default'})

    def execute(self, sql):
        reply = self.run(sql)
        if 'runtime_error' in reply:
            raise RuntimeError(reply['runtime_error'])

    def run(self, sql):
        request = Request(self.endpoint + '/v1/statement', data=sql.encode(), headers=self.headers)
        rows, columns = [], None
        import time as clock
        deadline = clock.monotonic() + QUERY_SECONDS
        while request:
            if clock.monotonic() > deadline:
                try:  # cancel the query on the coordinator
                    urlopen(Request(request.full_url, method='DELETE', headers=self.headers), timeout=10).close()
                except OSError:
                    pass
                return runtime_error(f'timeout after {QUERY_SECONDS}s')
            try:
                with urlopen(request, timeout=QUERY_SECONDS) as response:
                    page = json.load(response)
            except TimeoutError:
                return runtime_error(f'timeout after {QUERY_SECONDS}s')
            if 'error' in page:
                error = page['error']
                return runtime_error(f"{error['errorName']}: {error['message']}")
            columns = page.get('columns', columns)
            rows.extend(page.get('data') or [])
            request = Request(page['nextUri'], headers=self.headers) if page.get('nextUri') else None
        types = [column['type'] for column in columns]
        return {'columns': [column['name'] for column in columns],
                'rows': [[trino_value(v, t) for v, t in zip(row, types, strict=True)] for row in rows]}


def trino_value(value, ty):
    if value is None:
        return None
    if ty in ('double', 'real'):
        return {'$float': value} if value in ('NaN', 'Infinity', '-Infinity') else float(value)
    if ty == 'date':
        return cypher_date(value)
    if ty == 'json':
        return carrier(json.loads(value))
    if ty.startswith('array(') and isinstance(value, list):
        return [trino_value(item, ty[6:-1]) for item in value]
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', type=Path, default=BINARY)
    parser.add_argument('--no-fold', action='store_true',
                        help='forbid Lean from folding closed temporal expressions: count only engine-computed results')
    parser.add_argument('--progress', action='store_true', help='print each case id to stderr as it starts')
    parser.add_argument('--database', choices=['postgres', 'duckdb', 'trino'], default='postgres')
    parser.add_argument('--catalog', type=Path, default=CATALOG)
    parser.add_argument('--filter', default=r'.*', type=re.compile)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()

    if args.database == 'postgres':
        engine = Postgres(os.environ.get('GRAPH_PG_URL', ''))
    elif args.database == 'duckdb':
        engine = DuckDB()
    else:
        engine = Trino(os.environ['ORCHIDDB_TEST_TRINO_URL'])
    selected = [case for case in json.loads(args.catalog.read_text())['cases']
                if case['suite'] == 'opencypher' and args.filter.search(case['id'])]
    results = []
    for case_id, message, expected in graph_independent(selected):
        result = {'id': case_id, 'query': message['query']}
        if args.progress:
            print(case_id, file=sys.stderr, flush=True)
        sql, error = compile_sql(args.lean, message['query'], parameter(message['params']), args.database,
                                 fold=not args.no_fold)
        if sql is None:
            reply = lean_error(error)
            result['detail'] = error
        else:
            result['sql'] = sql
            reply = engine.run(sql)
        status, detail = judge_strict(reply, expected)
        if sql is None and (expected['kind'] != 'error' or error.startswith('render: ')):
            # A renderer rejection leaves the query to evaluation; it is never a Cypher diagnostic.
            status, detail = 'compile-rejected', error
        elif 'runtime_error' in reply and expected['kind'] != 'error':
            status = 'sql-error'
        elif status != 'pass' and expected['kind'] != 'error':
            status = 'result-mismatch'
        result.update(status=status, detail=detail if detail is not None else result.get('detail'))
        if expected['kind'] == 'error':
            result['expected_error'] = {'phase': expected['phase'], 'code': expected['detail']}
        results.append(result)
    if not results:
        parser.error('no graph-independent cases matched')
    counts = dict(sorted(Counter(result['status'] for result in results).items()))
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps({'database': args.database, 'counts': counts, 'results': results},
                                   indent=2, default=str) + '\n')
    print(json.dumps(counts))


if __name__ == '__main__':
    main()
