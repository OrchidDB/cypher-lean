#!/usr/bin/env python3
"""Check a declared native temporal profile against the Lean evaluator.

The fixture stores typed SQL values (`DATE`, `TIMESTAMP`) in a table on the target
engine and maps the table to a node label. Each profile query is compiled by Lean to native SQL for
that engine, with exact temporal transport off, and executed there. Lean evaluates
the same query over the equivalent in-memory graph, and the two results must match:
the same rows in the required order, or a runtime error on both sides.

usage: lean_temporal_profile.py --database postgres|duckdb|trino [--fixture FILE] --out FILE
"""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess

import sexp
from lean_native_tck import DuckDB, Postgres, Trino, compile_sql
from tck_spec import BINARY, from_wire, rows_equal

FIXTURE = Path(__file__).resolve().parents[1] / 'tests/fixtures/date-profile.json'
SQL_TYPES = {
    'int64': {'postgres': 'BIGINT', 'duckdb': 'BIGINT', 'trino': 'BIGINT'},
    'date': {'postgres': 'DATE', 'duckdb': 'DATE', 'trino': 'DATE'},
    'timestamp': {'postgres': 'TIMESTAMP', 'duckdb': 'TIMESTAMP', 'trino': 'TIMESTAMP(6)'},
}
CYPHER_CONSTRUCTORS = {'date': 'date', 'timestamp': 'localdatetime'}
ORDERED = re.compile(r'\bORDER\s+BY\b', re.I)


def columns(profile):
    return profile.get('columns', [['id', 'int64'], ['day', 'date']])


def mapping(profile):
    table = profile['table']
    cols = columns(profile)
    return {
        'tables': [{'name': table, 'columns': [
            {'name': name, 'type': ty, 'nullable': name != 'id'} for name, ty in cols]}],
        'nodes': [{'label': profile['label'], 'table': table, 'key': ['id'],
                   'properties': [[name, name] for name, _ in cols]}],
        'edges': [],
    }


def sql_literal(value, ty):
    if value is None:
        return 'NULL'
    if ty == 'int64':
        return str(value)
    keyword = 'DATE' if ty == 'date' else 'TIMESTAMP'
    return f"{keyword} '{value.replace('T', ' ')}'"


def provision(engine, database, profile):
    table, cols = profile['table'], columns(profile)
    values = ', '.join('(' + ', '.join(sql_literal(v, ty) for v, (_, ty) in zip(row, cols, strict=True)) + ')'
                       for row in profile['rows'])
    engine.execute(f'DROP TABLE IF EXISTS {table}')
    definitions = ', '.join(f'"{name}" {SQL_TYPES[ty][database]}' +
                            (' NOT NULL' if name == 'id' and database != 'trino' else '')
                            for name, ty in cols)
    engine.execute(f'CREATE TABLE {table} ({definitions})')
    engine.execute(f'INSERT INTO {table} VALUES {values}')


def setup(profile):
    label, cols = profile['label'], columns(profile)
    statements = []
    for row in profile['rows']:
        props = [f'{name}: {value}' if ty == 'int64' else f"{name}: {CYPHER_CONSTRUCTORS[ty]}('{value}')"
                 for value, (name, ty) in zip(row, cols, strict=True) if value is not None]
        statements.append(f"CREATE (:{label} {{{', '.join(props)}}})")
    return statements


class Reference:
    """The Lean evaluator, through `cypher-lean --spec-server`."""

    def __init__(self, lean, setup):
        self.setup = setup
        self.server = subprocess.Popen([str(lean), '--spec-server'], stdin=subprocess.PIPE,
                                       stdout=subprocess.PIPE, text=True)

    def run(self, query):
        message = {'op': 'scenario', 'setup': self.setup, 'query': query, 'params': {}, 'procedures': []}
        self.server.stdin.write(sexp.dumps(message) + '\n')
        self.server.stdin.flush()
        return sexp.loads(self.server.stdout.readline())

    def close(self):
        self.server.stdin.close()
        self.server.wait()


def failed(reply):
    return next((reply[key] for key in ('runtime_error', 'error', 'compile_error', 'parse_error')
                 if key in reply), None)


def judge(query, expected, actual):
    want, got = failed(expected), failed(actual)
    if want is not None:
        return ('pass', None) if 'runtime_error' in actual else ('missing-error', {'lean': want, 'native': actual})
    if got is not None:
        return 'sql-error', got
    columns = expected['columns']
    if actual['columns'] != columns:
        return 'result-mismatch', {'columns': actual['columns'], 'expected': columns}
    rows = from_wire(expected['rows'])
    if rows_equal(actual['rows'], rows, bool(ORDERED.search(query))):
        return 'pass', None
    return 'result-mismatch', {'lean': rows, 'native': actual['rows']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--database', choices=['postgres', 'duckdb', 'trino'], required=True)
    parser.add_argument('--lean', type=Path, default=BINARY)
    parser.add_argument('--fixture', type=Path, default=FIXTURE)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()

    profile = json.loads(args.fixture.read_text())
    if args.database == 'postgres':
        engine = Postgres(os.environ.get('GRAPH_PG_URL', ''))
    elif args.database == 'duckdb':
        engine = DuckDB()
    else:
        engine = Trino(os.environ['ORCHIDDB_TEST_TRINO_URL'],
                       os.environ.get('ORCHIDDB_TEST_TRINO_CATALOG', 'memory'),
                       os.environ.get('ORCHIDDB_TEST_TRINO_SCHEMA', 'default'))
    provision(engine, args.database, profile)
    reference = Reference(args.lean, setup(profile))
    graph = mapping(profile)
    results = []
    try:
        for name, query in profile['queries'].items():
            expected = reference.run(query)
            sql, error = compile_sql(args.lean, query, {}, args.database, graph)
            result = {'name': name, 'query': query}
            if sql is None:
                result.update(status='compile-rejected', detail=error)
            else:
                result['sql'] = sql
                status, detail = judge(query, expected, engine.run(sql))
                result.update(status=status, detail=detail)
            results.append(result)
    finally:
        reference.close()
        engine.execute(f"DROP TABLE IF EXISTS {profile['table']}")
    counts = dict(sorted(Counter(result['status'] for result in results).items()))
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps({'database': args.database, 'counts': counts, 'results': results},
                                   indent=2, default=str) + '\n')
    print(json.dumps(counts))
    for result in results:
        if result['status'] != 'pass':
            print(f"  {result['name']}: {result['status']}: {json.dumps(result['detail'], default=str)[:300]}")


if __name__ == '__main__':
    main()
