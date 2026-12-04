#!/usr/bin/env python3
"""Execute graph-independent cases from the pinned openCypher corpus as native SQL."""
import argparse
from collections import Counter
from datetime import date, datetime, time
from decimal import Decimal
import json
import math
import os
from pathlib import Path
import re
import subprocess
from urllib.request import Request, urlopen

from tck_spec import CATALOG, CYPHER_QUOTED, from_wire, judge_strict, scenario


def trino(endpoint, sql):
    headers = {'X-Trino-User': os.environ.get('ORCHIDDB_TEST_TRINO_USER', 'admin')}
    request = Request(endpoint + '/v1/statement', data=sql.encode(), headers=headers)
    rows, columns = [], []
    while request:
        with urlopen(request, timeout=30) as response:
            page = json.load(response)
        if 'error' in page:
            error = page['error']
            raise RuntimeError(f"{error['errorName']}: {error['message']}")
        columns = page.get('columns', columns)
        rows.extend(page.get('data') or [])
        request = Request(page['nextUri'], headers=headers) if page.get('nextUri') else None
    return [[trino_value(v, col['typeSignature']) for v, col in zip(row, columns, strict=True)]
            for row in rows]


def trino_value(value, ty):
    if value is None:
        return None
    if ty['rawType'] in ('double', 'real'):
        return float(value)
    if ty['rawType'] == 'array':
        return [trino_value(item, ty['arguments'][0]['value']) for item in value]
    if ty['rawType'] == 'row':
        fields = [arg['value'] for arg in ty['arguments']]
        if all(field.get('fieldName') for field in fields):
            return {field['fieldName']['name']: trino_value(item, field['typeSignature'])
                    for field, item in zip(fields, value, strict=True)}
    return value


def wire(value):
    if isinstance(value, (list, tuple)):
        return [wire(item) for item in value]
    if isinstance(value, dict):
        return {k: wire(v) for k, v in value.items()}
    if isinstance(value, (date, datetime, time)):
        return value.isoformat().replace('+00:00', 'Z')
    if isinstance(value, Decimal):
        return float(value)
    if isinstance(value, float) and not math.isfinite(value):
        return {'$float': 'NaN' if math.isnan(value) else 'Infinity' if value > 0 else '-Infinity'}
    return value


def request_probe(probe, request):
    probe.stdin.write(json.dumps(request) + '\n')
    probe.stdin.flush()
    line = probe.stdout.readline()
    if not line:
        raise RuntimeError("compiler probe stopped")
    return json.loads(line)


def decoded_value(probe, value):
    if isinstance(value, list):
        return [decoded_value(probe, item) for item in value]
    if not isinstance(value, dict):
        return value
    if set(value) == {'__orchiddb_value_v1'}:
        typed = request_probe(probe, {'decode_native': value})
        return unpack_native(typed)
    return {key: decoded_value(probe, item) for key, item in value.items()}


def unpack_native(typed):
    kind, value = typed['type'], typed['value']
    if kind in ('float', 'double', 'bigdecimal'):
        return wire(float(value))
    if kind in ('bigint', 'uint64', 'uint128'):
        return int(value)
    if kind == 'cypher_temporal':
        return value['text']
    if kind == 'list':
        return [unpack_native(item) for item in value]
    return value


def cases(selected):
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--probe', required=True, type=Path)
    parser.add_argument('--database', required=True, choices=['postgres', 'duckdb', 'trino'])
    parser.add_argument('--catalog', default=CATALOG, type=Path)
    parser.add_argument('--filter', default=r'.*', type=re.compile)
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()

    if args.database == 'postgres':
        import psycopg
        db = psycopg.connect(os.environ.get('GRAPH_PG_URL', ''), autocommit=True)
    elif args.database == 'trino':
        endpoint = os.environ['ORCHIDDB_TEST_TRINO_URL']
        db = None
    else:
        db = None

    selected = [case for case in json.loads(args.catalog.read_text())['cases']
                if case['suite'] == 'opencypher' and args.filter.search(case['id'])]
    results = []
    with subprocess.Popen([str(args.probe.resolve()), '--compile-request'],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as probe:
        for case_id, message, expected in cases(selected):
            source = message['query']
            result = {'id': case_id, 'query': source}
            params = from_wire(message['params'])
            request = dict(version=1, language='cypher', dialect=args.database, query=source,
                           parameters=params, tables=[], nodes=[], edges=[])
            compiled = request_probe(probe, request)
            sql = compiled.get('sql')
            if sql is None:
                result.update(status='compile-rejected', detail=compiled['compile_error'])
            elif compiled.get('execution_plan'):
                result.update(status='requires-completion', sql=sql)
            else:
                result['sql'] = sql
                if args.database == 'duckdb' and not any(
                        key in compiled for key in ('native_error', 'native_rows_json')):
                    raise RuntimeError('DuckDB requires a probe built with --features duckdb')
                try:
                    if args.database == 'duckdb':
                        if 'native_error' in compiled:
                            raise RuntimeError(compiled['native_error'])
                        rows = [list(json.loads(row).values()) for row in compiled['native_rows_json']]
                    elif args.database == 'postgres':
                        rows = db.execute(sql).fetchall()
                    else:
                        rows = trino(endpoint, sql)
                    reply = {'columns': compiled['fields'], 'rows': decoded_value(probe, wire(rows))}
                    status, detail = judge_strict(reply, expected)
                    result.update(status='pass' if status == 'pass' else 'result-mismatch', detail=detail)
                except Exception as error:
                    result.update(status='sql-error', detail=str(error))
            if expected['kind'] == 'error':
                result['expected_error'] = {'phase': expected['phase'], 'code': expected['detail']}
            results.append(result)
        probe.stdin.close()
        if probe.wait():
            raise RuntimeError("compiler probe exited with an error")
    if db is not None:
        db.close()
    if not results:
        parser.error('no graph-independent cases matched')
    counts = dict(sorted(Counter(result['status'] for result in results).items()))
    args.out.parent.mkdir(parents=True, exist_ok=True)
    coverage = {'catalog_cases': len(selected), 'executed_by_harness': len(results)}
    args.out.write_text(json.dumps({'coverage': coverage, 'counts': counts, 'results': results},
                                   indent=2, default=str) + '\n')
    print(json.dumps(counts))


if __name__ == '__main__':
    main()
