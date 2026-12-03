#!/usr/bin/env python3
"""Run the pinned openCypher TCK against the Lean specification (Cypher.Semantics).

Runs read-only scenarios by default. Use --writes for all updating scenarios or
--merge for the subset containing MERGE. Both check graph changes and control queries.
Expected values are parsed with the TCK value grammar of
orchiddb/conformance/upstream/cypher.py (copied: that module imports the Neo4j
driver at load time).

usage: tck_spec.py [--filter TEXT] [--limit N] [--show-failures N] [--seed N] [--out FILE] [--catalog FILE]
Needs `lark` and `json5`.
"""
import argparse, json, math, re, struct, subprocess, sys
from collections import Counter
from pathlib import Path
from lark import Lark, Transformer
import json5
import sexp

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
CATALOG = REPO / 'orchiddb/conformance/upstream/catalog.json'
BINARY = HERE.parent / '.lake/build/bin/cypher-lean'

GRAMMAR = r'''
?start: value
?value: STRING -> string
 | SIGNED_NUMBER -> number
 | "true" -> true
 | "false" -> false
 | "null" -> null
 | "NaN" -> nan
 | "Inf" -> inf
 | "-Inf" -> ninf
 | list | map | node | relationship | path
list: "[" [value ("," value)*] "]"
map: "{" [pair ("," pair)*] "}"
pair: key ":" value
?key: NAME | STRING -> string | BACKTICK -> tick
node: "(" label* [map] ")"
label: ":" key
relationship: "[" label [map] "]"
path: "<" node path_segment* ">"
path_segment: "-" relationship "->" node -> forward
 | "<-" relationship "-" node -> backward
STRING: /'(?:\\.|[^'\\])*'/ | /"(?:\\.|[^"\\])*"/
BACKTICK: /`(?:``|[^`])*`/
NAME: /[A-Za-z_][A-Za-z_0-9]*/
%import common.SIGNED_NUMBER
%import common.WS
%ignore WS
'''


class Values(Transformer):
    def string(self, x):
        text = str(x[0])[1:-1]
        escapes = {'b': '\b', 'f': '\f', 'n': '\n', 'r': '\r', 't': '\t', "'": "'", '"': '"', '\\': '\\'}
        def decode(m):
            token = m.group(1)
            if token.startswith(('u', 'U')):
                return chr(int(token[1:], 16))
            return escapes[token]
        return re.sub(r'\\(u[0-9A-Fa-f]{4}|U[0-9A-Fa-f]{8}|.)', decode, text)
    def tick(self, x): return str(x[0])[1:-1].replace('``', '`')
    def number(self, x):
        s = str(x[0]); return float(s) if any(c in s.lower() for c in '.e') else int(s)
    def true(self, x): return True
    def false(self, x): return False
    def null(self, x): return None
    def nan(self, x): return {'$float': 'NaN'}
    def inf(self, x): return {'$float': 'Infinity'}
    def ninf(self, x): return {'$float': '-Infinity'}
    def list(self, x): return list(x)
    def pair(self, x): return (str(x[0]), x[1])
    def map(self, x): return dict(x)
    def label(self, x): return str(x[0])
    def node(self, x): return {'$node': {'labels': sorted(v for v in x if isinstance(v, str)),
                                         'properties': next((v for v in x if isinstance(v, dict)), {})}}
    def forward(self, x): return {'direction': 'forward', 'relationship': x[0], 'node': x[1]}
    def backward(self, x): return {'direction': 'backward', 'relationship': x[0], 'node': x[1]}
    def path(self, x): return {'$path': {'start': x[0], 'segments': x[1:]}}
    def relationship(self, x):
        return {'$relationship': {'type': x[0], 'properties': x[1] if len(x) > 1 and x[1] else {}}}


PARSE = Lark(GRAMMAR, parser='lalr', transformer=Values(), maybe_placeholders=False)


def value(text): return PARSE.parse(text)


def to_wire(v):
    """Python value → spec JSON; floats travel as exact IEEE bits."""
    if isinstance(v, bool) or v is None or isinstance(v, (int, str)): return v
    if isinstance(v, float): return {'$bits': str(struct.unpack('<Q', struct.pack('<d', v))[0])}
    if isinstance(v, list): return [to_wire(x) for x in v]
    if isinstance(v, dict):
        if set(v) == {'$float'}: return v
        return {k: to_wire(x) for k, x in v.items()}
    return v


def from_wire(v):
    if isinstance(v, list): return [from_wire(x) for x in v]
    if isinstance(v, dict):
        if set(v) == {'$bits'}:
            f = struct.unpack('<d', struct.pack('<Q', int(v['$bits'])))[0]
            if math.isnan(f): return {'$float': 'NaN'}
            if math.isinf(f): return {'$float': 'Infinity' if f > 0 else '-Infinity'}
            return f
        if len(v) == 1:
            k, val = next(iter(v.items()))
            if k in ('$date', '$localtime', '$time', '$localdatetime', '$datetime', '$duration'):
                return val
        return {k: from_wire(x) for k, x in v.items()}
    return v


def equal(a, b, unordered_lists=False):
    if a is None or b is None: return a is b
    if isinstance(a, bool) or isinstance(b, bool): return type(a) == type(b) and a == b
    if isinstance(a, int) and isinstance(b, int): return a == b
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        if isinstance(a, int) != isinstance(b, int): return False
        return math.isclose(a, b, rel_tol=1e-9, abs_tol=1e-9)
    if isinstance(a, list) and isinstance(b, list): return rows_equal(a, b, not unordered_lists, unordered_lists)
    if isinstance(a, dict) and isinstance(b, dict):
        return a.keys() == b.keys() and all(equal(a[k], b[k], unordered_lists) for k in a)
    return type(a) == type(b) and a == b


def rows_equal(actual, expected, ordered, unordered_lists=False):
    if len(actual) != len(expected): return False
    if ordered: return all(equal(a, b, unordered_lists) for a, b in zip(actual, expected))
    remaining = list(actual)
    for row in expected:
        hit = next((i for i, x in enumerate(remaining) if equal(x, row, unordered_lists)), None)
        if hit is None: return False
        remaining.pop(hit)
    return True


NAMED_GRAPHS = {
    'binary-tree-1': """CREATE (a:A {name: 'a'}),
       (b1:X {name: 'b1'}), (b2:X {name: 'b2'}), (b3:X {name: 'b3'}), (b4:X {name: 'b4'}),
       (c11:X {name: 'c11'}), (c12:X {name: 'c12'}), (c21:X {name: 'c21'}), (c22:X {name: 'c22'}),
       (c31:X {name: 'c31'}), (c32:X {name: 'c32'}), (c41:X {name: 'c41'}), (c42:X {name: 'c42'})
CREATE (a)-[:KNOWS]->(b1), (a)-[:KNOWS]->(b2), (a)-[:FOLLOWS]->(b3), (a)-[:FOLLOWS]->(b4)
CREATE (b1)-[:FRIEND]->(c11), (b1)-[:FRIEND]->(c12), (b2)-[:FRIEND]->(c21), (b2)-[:FRIEND]->(c22),
       (b3)-[:FRIEND]->(c31), (b3)-[:FRIEND]->(c32), (b4)-[:FRIEND]->(c41), (b4)-[:FRIEND]->(c42)
CREATE (b1)-[:FRIEND]->(b2), (b2)-[:FRIEND]->(b3), (b3)-[:FRIEND]->(b4), (b4)-[:FRIEND]->(b1)""",
    'binary-tree-2': """CREATE (a:A {name: 'a'}),
       (b1:X {name: 'b1'}), (b2:X {name: 'b2'}), (b3:X {name: 'b3'}), (b4:X {name: 'b4'}),
       (c11:X {name: 'c11'}), (c12:Y {name: 'c12'}), (c21:X {name: 'c21'}), (c22:Y {name: 'c22'}),
       (c31:X {name: 'c31'}), (c32:Y {name: 'c32'}), (c41:X {name: 'c41'}), (c42:Y {name: 'c42'})
CREATE (a)-[:KNOWS]->(b1), (a)-[:KNOWS]->(b2), (a)-[:FOLLOWS]->(b3), (a)-[:FOLLOWS]->(b4)
CREATE (b1)-[:FRIEND]->(c11), (b1)-[:FRIEND]->(c12), (b2)-[:FRIEND]->(c21), (b2)-[:FRIEND]->(c22),
       (b3)-[:FRIEND]->(c31), (b3)-[:FRIEND]->(c32), (b4)-[:FRIEND]->(c41), (b4)-[:FRIEND]->(c42)
CREATE (b1)-[:FRIEND]->(b2), (b2)-[:FRIEND]->(b3), (b3)-[:FRIEND]->(b4), (b4)-[:FRIEND]->(b1)""",
}

UPDATING = re.compile(r'\b(CREATE|MERGE|SET|DELETE|REMOVE|DETACH)\b', re.I)

# Strip quoted values/identifiers and comments before looking for a clause token.
CYPHER_QUOTED = re.compile(r"""//[^\n]*|/\*[\s\S]*?\*/|'(?:\\.|[^'\\])*'|"(?:\\.|[^"\\])*"|`(?:``|[^`])*`""")
MERGE_CLAUSE = re.compile(r"\bMERGE\s*(?:[A-Za-z_]\w*\s*=\s*|=\s*)?\(", re.I)


def has_merge(case):
    query = next(step['doc'] for step in case['steps'] if step['text'] == 'executing query:')
    return bool(MERGE_CLAUSE.search(CYPHER_QUOTED.sub(' ', query)))


def scenario(case, *, merge=False):
    """Message for the spec server, or a skip reason."""
    msg = {'op': 'scenario', 'setup': [], 'params': {}, 'procedures': []}
    expect = None
    effects = {sign + key: 0 for sign in '+-' for key in ('nodes', 'relationships', 'labels', 'properties')}
    controls, control_results = [], []
    for s in case['steps']:
        t = s['text']
        if t == 'having executed:': msg['setup'].append(s['doc'])
        elif t == 'parameters are:': msg['params'] = {r[0]: to_wire(value(r[1])) for r in s['table']}
        elif t == 'executing query:': msg['query'] = s['doc']
        elif t == 'executing control query:' and merge: controls.append(s['doc'])
        elif re.fullmatch(r'the binary-tree-[12] graph', t):
            name = t.split()[1]
            graph_file = CATALOG.parent / 'cache/opencypher/tck/graphs' / name / f'{name}.cypher'
            if graph_file.exists():
                msg['setup'].append(graph_file.read_text().rstrip(';\n '))
            elif name in NAMED_GRAPHS:
                msg['setup'].append(NAMED_GRAPHS[name])
            else:
                return None, 'named graph fixture'
        elif t.startswith('there exists a procedure'):
            m = re.fullmatch(r'there exists a procedure\s+([^()]+)\((.*?)\)\s*::\s*\((.*?)\)\s*:', t)
            names = lambda txt: [f.split('::')[0].strip() for f in txt.split(',') if f.strip()]
            types = lambda txt: [f.split('::')[1].strip() if '::' in f else '' for f in txt.split(',') if f.strip()]
            ins, in_types, outs = names(m[2]), types(m[2]), names(m[3])
            table = s.get('table', [])
            rows = [[to_wire(value(r[table[0].index(n)])) for n in ins + outs] for r in table[1:]] if table else []
            msg['procedures'].append({'name': m[1].strip(), 'inputs': ins, 'input_types': in_types, 'outputs': outs, 'rows': rows})
        elif t.startswith('the result should be'):
            table = s.get('table', [])
            rows = {'kind': 'rows', 'ordered': t == 'the result should be, in order:',
                    'unordered_lists': 'ignoring element order' in t,
                    'columns': table[0] if table else [],
                    'rows': [[value(x) for x in r] for r in table[1:]]}
            if controls: control_results.append(rows)
            else: expect = rows
        elif re.match(r'an? \w+ should be raised', t):
            m = re.fullmatch(r'an? (\w+) should be raised at (compile time|runtime|any time): (\w+|\*)', t)
            expect = {'kind': 'error', 'type': m[1], 'phase': m[2], 'detail': m[3]}
        elif t.startswith('the side effects should be'):
            if not merge: return None, 'updates'
            effects.update((kind, int(count)) for kind, count in s['table'])
    if not merge and UPDATING.search(msg['query']): return None, 'updates'
    if expect is None: return None, 'no expectation'
    if merge:
        if len(controls) != len(control_results): raise ValueError(f"Missing control result for {case['id']}")
        msg.update(observe_writes=True, controls=controls)
        expect.update(effects=effects, controls=control_results)
    return (msg, expect), None


def judge(reply, expect):
    if 'setup_error' in reply: return 'setup-error', reply['setup_error']
    if expect['kind'] == 'error':
        want = expect['detail']
        if 'compile_error' in reply:
            if expect['phase'] == 'runtime': return 'error-phase', f"compile-time {reply['compile_error']}, expected runtime {want}"
            if want in ('*', reply['compile_error']): return 'pass', None
            return 'wrong-error', f"{reply['compile_error']} != {want}"
        if 'parse_error' in reply:
            return ('pass', None) if expect['type'] == 'SyntaxError' else ('wrong-error', reply['parse_error'])
        if 'runtime_error' in reply:
            return ('pass', None) if expect['phase'] != 'compile time' else ('error-phase', f"runtime: {reply['runtime_error']}, expected compile-time {want}")
        if 'error' in reply: return 'error', reply['error']
        return 'fail', f'expected {want}'
    for k in ('compile_error', 'parse_error', 'runtime_error', 'error'):
        if k in reply: return k.replace('_', '-'), reply[k]
    cols = expect['columns']
    got = from_wire(reply['rows'])
    if cols:
        if set(cols) != set(reply['columns']): return 'fail', f"columns {reply['columns']} != {cols}"
        got = [[row[reply['columns'].index(c)] for c in cols] for row in got]
    if rows_equal(got, expect['rows'], expect['ordered'], expect['unordered_lists']): return 'pass', None
    return 'fail', {'expected': expect['rows'], 'actual': got}


def judge_strict(reply, expect):
    status, detail = judge(reply, expect)
    if status != 'pass':
        return status, detail
    if expect['kind'] == 'error':
        phase = expect['phase']
        if 'parse_error' in reply and phase == 'runtime':
            return 'error-phase', 'parse error, expected runtime error'
        code = reply.get('runtime_error_code', reply.get('parse_error_code', reply.get('compile_error')))
        if expect['detail'] not in ('*', code):
            return 'wrong-error', {'expected': expect['detail'], 'actual': code}
    return status, detail


def judge_merge(reply, expect):
    status, detail = judge_strict(reply, expect)
    if status != 'pass' or expect['kind'] == 'error':
        return status, detail
    if reply.get('effects') != expect['effects']:
        return 'side-effects', {'expected': expect['effects'], 'actual': reply.get('effects')}
    controls = reply.get('controls', [])
    if len(controls) != len(expect['controls']):
        return 'control-count', {'expected': len(expect['controls']), 'actual': len(controls)}
    for actual, wanted in zip(controls, expect['controls']):
        status, detail = judge(actual, wanted)
        if status != 'pass':
            return 'control-result', detail
    return 'pass', None


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--filter', default='')
    p.add_argument('--limit', type=int)
    p.add_argument('--show-failures', type=int, default=0)
    p.add_argument('--seed', type=int, default=0, help='Initial random seed for each scenario')
    p.add_argument('--out', type=Path)
    p.add_argument('--catalog', type=Path, default=CATALOG)
    p.add_argument('--lean', type=Path, default=BINARY)
    scope = p.add_mutually_exclusive_group()
    scope.add_argument('--merge', action='store_true', help='Run all scenarios whose executed query contains MERGE')
    scope.add_argument('--writes', action='store_true', help='Run all updating scenarios')
    p.add_argument('--graph-probe', '--postgres-graph-probe', dest='graph_probe', type=Path,
                   help='Run through the public OrchidDB SQL graph API')
    p.add_argument('--database', choices=['postgres', 'sqlite', 'duckdb', 'trino'], default='postgres')
    p.add_argument('--mapped', '--postgres-mapped', dest='mapped', action='store_true',
                   help='Use application-owned tables in the graph probe')
    a = p.parse_args()
    if a.seed < 0: p.error('--seed must be nonnegative')
    updating = a.merge or a.writes
    if a.database != 'postgres' and not a.graph_probe:
        p.error('--database requires --graph-probe')
    if a.mapped and (not a.graph_probe or not updating):
        p.error('--mapped requires the graph probe and --merge or --writes')
    cases = [c for c in json.loads(a.catalog.read_text())['cases'] if c['suite'] == 'opencypher' and a.filter in c['id']]
    if a.merge:
        cases = [c for c in cases if has_merge(c)]
        if not cases: p.error('no MERGE scenarios matched')
    if a.writes:
        cases = [c for c in cases if scenario(c)[1] == 'updates']
        if not cases: p.error('no updating scenarios matched')
    if a.limit: cases = cases[:a.limit]
    command = ([str(a.graph_probe.resolve()), str(a.lean.resolve())] if a.graph_probe
               else [str(a.lean.resolve()), '--spec-server'])
    if a.database != 'postgres':
        command.append('--' + a.database)
    if a.mapped:
        command.append('--mapped')
    encode, decode = (json.dumps, json.loads) if a.graph_probe else (sexp.dumps, sexp.loads)
    start = lambda: subprocess.Popen(command, stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE, text=True)
    server = start()
    results, counts = [], Counter()
    for c in cases:
        built, skip = scenario(c, merge=updating)
        if skip:
            status = 'skip: ' + skip
            counts[status] += 1
            results.append({'id': c['id'], 'status': status, 'query': None, 'detail': None})
            continue
        msg, expect = built
        msg['seed'] = a.seed
        if a.graph_probe:
            msg['params'] = from_wire(msg['params'])
            msg['procedures'] = from_wire(msg['procedures'])
        try:
            server.stdin.write(encode(msg) + '\n'); server.stdin.flush()
            reply = decode(server.stdout.readline())
        except (BrokenPipeError, ValueError):
            if a.graph_probe:
                raise RuntimeError(f"{a.database} graph probe stopped during {c['id']}")
            server.kill()
            server.wait()
            server = start()
            reply = {'error': 'spec server crashed'}
        check = judge_merge if updating else (judge_strict if a.graph_probe else judge)
        status, detail = check(reply, expect)
        counts[status] += 1
        results.append({'id': c['id'], 'status': status, 'query': msg['query'], 'detail': detail})
    server.stdin.close()
    if server.wait(): raise RuntimeError(f"Conformance runner exited with status {server.returncode}")
    for k, v in sorted(counts.items()): print(f'{v:6d}  {k}')
    shown = 0
    for r in results:
        if r['status'] != 'pass' and not r['status'].startswith('skip: ') and shown < a.show_failures:
            print('---', r['id'], r['status']); print(r['query']); print(json.dumps(r['detail'])[:600]); shown += 1
    if a.out: a.out.write_text(json.dumps(results, indent=1))
    return int(any(status != 'pass' and (updating or status != 'skip: updates') for status in counts))


if __name__ == '__main__':
    sys.exit(main())
