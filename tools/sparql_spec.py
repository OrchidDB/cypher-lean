#!/usr/bin/env python3
"""Run the W3C SPARQL 1.0/1.1 query test suite against the Lean reference evaluator.

The suite is w3c/rdf-tests (sparql/sparql10 and sparql/sparql11), pinned by
tools/fetch_conformance.py. rdflib is used only to read manifests, data files
and expected results, and to check graph isomorphism of CONSTRUCT/DESCRIBE
results; queries are parsed and evaluated by `sparql-spec` (SparqlSpec.lean).

Runs QueryEvaluationTest, PositiveSyntaxTest(11), NegativeSyntaxTest(11) and
CSVResultFormatTest. Update, protocol, service description, federation and
entailment tests are skipped with a reason. Tests whose dawgt:approval is
Withdrawn or NotApproved are skipped; Proposed and unclassified tests run but
are reported separately from Approved ones.

usage: sparql_spec.py [--filter TEXT] [--limit N] [--show-failures N] [--out FILE]
                      [--timeout SECONDS] [--strict-lexical]
Needs rdflib (tools/requirements-conformance.txt).
"""
import argparse, csv, datetime, io, json, logging, os, select, subprocess, sys, time, warnings
from collections import Counter, defaultdict
from decimal import Decimal, InvalidOperation
from pathlib import Path

import rdflib
from rdflib import BNode, Graph, Literal, Namespace, URIRef
from rdflib.collection import Collection
from rdflib.compare import isomorphic
from rdflib.namespace import RDF, XSD

import sexp
from fetch_conformance import path as upstream_path

# Literals must keep their lexical forms: the evaluator is tested on them.
rdflib.NORMALIZE_LITERALS = False
# Ill-formed literals in the suite are deliberate; rdflib's conversion warnings are noise.
logging.getLogger('rdflib').setLevel(logging.CRITICAL)
warnings.filterwarnings('ignore', module='rdflib')

HERE = Path(__file__).resolve().parent
BINARY = HERE.parent / '.lake/build/bin/sparql-spec'
MF = Namespace('http://www.w3.org/2001/sw/DataAccess/tests/test-manifest#')
QT = Namespace('http://www.w3.org/2001/sw/DataAccess/tests/test-query#')
DAWGT = Namespace('http://www.w3.org/2001/sw/DataAccess/tests/test-dawg#')
RS = Namespace('http://www.w3.org/2001/sw/DataAccess/tests/result-set#')
UT = Namespace('http://www.w3.org/2009/sparql/tests/test-update#')
XSD_STRING = str(XSD.string)
LANG_STRING = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#langString'

INTEGER_TYPES = {str(XSD[t]) for t in (
    'integer nonPositiveInteger negativeInteger long int short byte nonNegativeInteger '
    'unsignedLong unsignedInt unsignedShort unsignedByte positiveInteger').split()}

SKIP_TYPES = {
    'ProtocolTest': 'protocol',
    'GraphStoreProtocolTest': 'protocol', 'ServiceDescriptionTest': 'service description',
}
RUN_TYPES = {'QueryEvaluationTest', 'PositiveSyntaxTest', 'NegativeSyntaxTest',
             'PositiveSyntaxTest11', 'NegativeSyntaxTest11', 'CSVResultFormatTest',
             'UpdateEvaluationTest', 'PositiveUpdateSyntaxTest11', 'NegativeUpdateSyntaxTest11'}
SKIP_DIRS = {'entailment': 'entailment', 'service': 'service', 'syntax-fed': 'service',
             'protocol': 'protocol', 'graph-store-protocol': 'protocol',
             'http-rdf-update': 'protocol', 'service-description': 'service description'}


def local(uri):
    s = str(uri)
    return s.rsplit('#', 1)[-1]


def uri_path(uri):
    s = str(uri)
    assert s.startswith('file://'), s
    from urllib.parse import unquote, urlparse
    return Path(unquote(urlparse(s).path))


# ---------------------------------------------------------------- manifests

def load_manifests(roots):
    tests, seen_manifests, seen_tests = [], set(), set()

    def visit(manifest):
        manifest = manifest.resolve()
        if manifest in seen_manifests or not manifest.exists():
            return
        seen_manifests.add(manifest)
        g = Graph()
        g.parse(manifest, format='turtle', publicID=manifest.as_uri())
        for m in g.subjects(RDF.type, MF.Manifest):
            for inc in g.objects(m, MF.include):
                for item in Collection(g, inc):
                    visit(uri_path(item))
            for lst in g.objects(m, MF.entries):
                for t in Collection(g, lst):
                    if t in seen_tests:
                        continue
                    seen_tests.add(t)
                    tests.append(describe_test(g, t, manifest))

    for r in roots:
        visit(r)
    return tests


def describe_test(g, t, manifest):
    types = [local(x) for x in g.objects(t, RDF.type)]
    kind = next((x for x in types if x in RUN_TYPES or x in SKIP_TYPES), types[0] if types else '?')
    action = g.value(t, MF.action)
    test = {
        'id': str(t), 'name': str(g.value(t, MF.name) or local(t)), 'type': kind,
        'dir': f'{manifest.parent.parent.name}/{manifest.parent.name}',
        'approval': local(g.value(t, DAWGT.approval) or 'Unclassified'),
        'requires': [local(x) for x in g.objects(t, MF.requires)],
        'lax': (t, MF.resultCardinality, MF.LaxCardinality) in g,
        'result': g.value(t, MF.result), 'query': None, 'data': [], 'graph_data': [],
        'service': False,
    }
    if action is None:
        return test
    if isinstance(action, URIRef):
        test['query'] = action
    else:
        test['query'] = g.value(action, QT.query) or g.value(action, UT.request)
        test['data'] = list(g.objects(action, QT.data)) + list(g.objects(action, UT.data))
        for gd in list(g.objects(action, QT.graphData)) + list(g.objects(action, UT.graphData)):
            if isinstance(gd, URIRef):
                test['graph_data'].append((gd, gd))
            else:
                name = g.value(gd, rdflib.RDFS.label)
                src = g.value(gd, QT.graph) or g.value(gd, UT.graph)
                test['graph_data'].append((URIRef(str(name)) if name else src, src))
        test['service'] = (action, QT.serviceData, None) in g
        if g.value(action, UT.request) is not None:
            test['type'] = 'UpdateEvaluationTest'
            res_node = test['result']
            if res_node is not None and not isinstance(res_node, URIRef):
                test['result_data'] = list(g.objects(res_node, UT.data))
                res_gd = []
                for gd in g.objects(res_node, UT.graphData):
                    if isinstance(gd, URIRef):
                        res_gd.append((gd, gd))
                    else:
                        name = g.value(gd, rdflib.RDFS.label)
                        src = g.value(gd, UT.graph) or g.value(gd, QT.graph)
                        res_gd.append((URIRef(str(name)) if name else src, src))
                test['result_graph_data'] = res_gd
                res_status = g.value(res_node, UT.result)
                test['result_status'] = local(res_status) if res_status else None
    return test


def skip_reason(test):
    if test['type'] in SKIP_TYPES:
        return SKIP_TYPES[test['type']]
    leaf = test['dir'].split('/')[-1]
    if leaf in SKIP_DIRS:
        return SKIP_DIRS[leaf]
    if test['service']:
        return 'service'
    if test['type'] not in RUN_TYPES:
        return f"test type {test['type']}"
    if test['approval'] in ('Withdrawn', 'NotApproved', 'Rejected'):
        return f"approval {test['approval']}"
    if test['query'] is None:
        return 'no query'
    return None


# ---------------------------------------------------------------- terms

class Files:
    """Data files as wire triples, with blank nodes kept distinct per file."""
    def __init__(self):
        self.cache, self.count = {}, 0

    def graph(self, uri):
        key = str(uri)
        if key not in self.cache:
            p = uri_path(uri)
            g = Graph()
            fmt = rdflib.util.guess_format(str(p)) or 'turtle'
            g.parse(p, format=fmt, publicID=key)
            self.count += 1
            prefix = f'f{self.count}_'
            self.cache[key] = [[term_wire(x, prefix) for x in tr] for tr in g]
        return self.cache[key]


def term_wire(t, bnode_prefix=''):
    if isinstance(t, URIRef):
        return {'iri': str(t)}
    if isinstance(t, BNode):
        return {'bnode': bnode_prefix + str(t)}
    if isinstance(t, Literal):
        w = {'lit': str(t), 'dt': str(t.datatype) if t.datatype else (LANG_STRING if t.language else XSD_STRING)}
        if t.language:
            w['lang'] = t.language
        return w
    raise ValueError(f'unexpected term {t!r}')


def numeric_value(lex, dt):
    try:
        if dt in INTEGER_TYPES:
            return ('integer', int(lex.strip()))
        if dt == str(XSD.decimal):
            if any(c in lex for c in 'eE') or lex.strip().lower() in ('nan', 'inf', '-inf', '+inf'):
                return None
            return ('decimal', Decimal(lex.strip()))
        if dt in (str(XSD.double), str(XSD.float)):
            s = lex.strip()
            v = float({'INF': 'inf', '-INF': '-inf', '+INF': 'inf'}.get(s, s))
            return (dt, 'nan' if v != v else v)
    except (ValueError, InvalidOperation):
        return None
    return None


def term_key(w, strict):
    """Comparable key of a wire term; blank nodes stay distinguishable for the bijection."""
    if 'iri' in w:
        return ('iri', w['iri'])
    if 'bnode' in w:
        return ('bnode', w['bnode'])
    dt = w.get('dt') or XSD_STRING
    lang = w.get('lang', '').lower()
    if lang:
        dt = LANG_STRING
    if not strict:
        v = numeric_value(w['lit'], dt)
        if v is not None:
            return ('num', dt, v[1])
    return ('lit', w['lit'], dt, lang)


def rdflib_term(w):
    if 'iri' in w:
        return URIRef(w['iri'])
    if 'bnode' in w:
        return BNode(w['bnode'])
    if w.get('lang'):
        return Literal(w['lit'], lang=w['lang'])
    dt = w.get('dt')
    return Literal(w['lit'], datatype=None if dt in (None, XSD_STRING) else URIRef(dt))


# ---------------------------------------------------------------- expected results

def parse_result_file(uri):
    """Expected result: {'kind': 'select', 'vars', 'rows', 'ordered_index'} / ask / graph."""
    p = uri_path(uri)
    ext = p.suffix.lower()
    if ext in ('.srx', '.srj', '.tsv', '.csv'):
        fmt = {'.srx': 'xml', '.srj': 'json', '.tsv': 'tsv', '.csv': 'csv'}[ext]
        with open(p, 'rb') as f:
            res = rdflib.query.Result.parse(f, format=fmt)
        if res.type == 'ASK':
            return {'kind': 'ask', 'boolean': bool(res.askAnswer)}
        vars_ = [str(v) for v in res.vars]
        rows = []
        for b in res.bindings:
            rows.append({str(k): term_wire(v) for k, v in b.items() if v is not None})
        return {'kind': 'select', 'vars': vars_, 'rows': rows}
    g = Graph()
    g.parse(p, format=rdflib.util.guess_format(str(p)) or 'turtle', publicID=str(uri))
    rs = next(iter(g.subjects(RDF.type, RS.ResultSet)), None)
    if rs is None:
        return {'kind': 'graph', 'graph': g}
    boolean = g.value(rs, RS.boolean)
    if boolean is not None:
        return {'kind': 'ask', 'boolean': boolean.toPython() in (True, 'true')}
    vars_ = [str(v) for v in g.objects(rs, RS.resultVariable)]
    rows, indexed = [], []
    for sol in g.objects(rs, RS.solution):
        row = {}
        for b in g.objects(sol, RS.binding):
            row[str(g.value(b, RS.variable))] = term_wire(g.value(b, RS.value))
        idx = g.value(sol, RS['index'])
        indexed.append((int(idx) if idx is not None else None, row))
    if indexed and all(i is not None for i, _ in indexed):
        indexed.sort(key=lambda x: x[0])
    rows = [r for _, r in indexed]
    return {'kind': 'select', 'vars': vars_, 'rows': rows}


# ---------------------------------------------------------------- comparison

def row_key(row, strict):
    return {k: term_key(v, strict) for k, v in row.items()}


def match_rows(actual, expected, ordered):
    """Rows equal up to a blank-node bijection over the whole result."""
    if len(actual) != len(expected):
        return False
    fwd, back = {}, {}

    def term_ok(a, e, fwd, back):
        if a[0] == 'bnode' or e[0] == 'bnode':
            if a[0] != e[0]:
                return None
            if a[1] in fwd:
                return [] if fwd[a[1]] == e[1] else None
            if e[1] in back:
                return None
            return [(a[1], e[1])]
        return [] if a == e else None

    def row_ok(a, e, fwd, back):
        if a.keys() != e.keys():
            return None
        added = []
        for k in a:
            r = term_ok(a[k], e[k], fwd, back)
            if r is None:
                for x, y in added:
                    del fwd[x], back[y]
                return None
            for x, y in r:
                fwd[x], back[y] = y, x
                added.append((x, y))
        return added

    def plain(r):
        return tuple(sorted((k, v if v[0] != 'bnode' else ('bnode',)) for k, v in r.items()))

    if not ordered and Counter(map(plain, actual)) != Counter(map(plain, expected)):
        return False
    used = [False] * len(actual)
    sys.setrecursionlimit(max(10000, 4 * len(expected) + 100))

    def go(i):
        if i == len(expected):
            return True
        e = expected[i]
        candidates = [i] if ordered else range(len(actual))
        pe = plain(e)
        for j in candidates:
            if used[j] or plain(actual[j]) != pe:
                continue
            added = row_ok(actual[j], e, fwd, back)
            if added is None:
                continue
            used[j] = True
            if go(i + 1):
                return True
            used[j] = False
            for x, y in added:
                del fwd[x], back[y]
            if not any(v[0] == 'bnode' for v in e.values()):
                return False  # identical rows: no other choice can help
        return False

    return go(0)


def compare_select(reply, expect, test, order_vars, strict):
    actual = [row_key(r, strict) for r in reply['rows']]
    wanted = [row_key(r, strict) for r in expect['rows']]
    if test['lax']:
        def dedup(rows):
            out = []
            for r in rows:
                if r not in out:
                    out.append(r)
            return out
        return match_rows(dedup(actual), dedup(wanted), False)
    if not match_rows(actual, wanted, False):
        return False
    if order_vars:
        proj = lambda rows: [{k: v for k, v in r.items() if k in order_vars} for r in rows]
        return match_rows(proj(actual), proj(wanted), True)
    return True


def compare_graph(reply, expect):
    g = Graph()
    for s, p, o in reply['triples']:
        g.add((rdflib_term(s), rdflib_term(p), rdflib_term(o)))
    return isomorphic(g, expect['graph'])


def csv_value(w):
    if w is None:
        return ''
    if 'iri' in w:
        return w['iri']
    if 'bnode' in w:
        return '_:' + w['bnode']
    return w['lit']


def render_csv(reply):
    out = io.StringIO()
    wr = csv.writer(out, lineterminator='\r\n')
    wr.writerow(reply['vars'])
    for r in reply['rows']:
        wr.writerow([csv_value(r.get(v)) for v in reply['vars']])
    return out.getvalue()


def csv_equal(actual, expected_text):
    a = list(csv.reader(io.StringIO(actual)))
    e = list(csv.reader(io.StringIO(expected_text)))
    if len(a) != len(e) or (a and a[0] != e[0]):
        return False
    # blank node labels are arbitrary: compare them up to renaming
    norm = lambda rows: Counter(tuple('_:' if c.startswith('_:') else c for c in r) for r in rows[1:])
    return norm(a) == norm(e)


# ---------------------------------------------------------------- server

class Server:
    def __init__(self, timeout):
        self.timeout = timeout
        self.proc = None
        self.buf = b''

    def start(self):
        self.proc = subprocess.Popen([str(BINARY)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.DEVNULL)
        self.buf = b''

    def kill(self):
        if self.proc:
            self.proc.kill()
            self.proc.wait()
        self.proc = None

    def ask(self, msg):
        if self.proc is None or self.proc.poll() is not None:
            self.start()
        try:
            self.proc.stdin.write((sexp.dumps(msg) + '\n').encode())
            self.proc.stdin.flush()
        except BrokenPipeError:
            self.kill()
            return {'crash': 'spec server crashed'}
        deadline = time.monotonic() + self.timeout
        fd = self.proc.stdout.fileno()
        while b'\n' not in self.buf:
            left = deadline - time.monotonic()
            if left <= 0:
                self.kill()
                return {'timeout': f'no reply within {self.timeout}s'}
            ready, _, _ = select.select([fd], [], [], left)
            if not ready:
                continue
            chunk = os.read(fd, 1 << 20)
            if not chunk:
                self.kill()
                return {'crash': 'spec server crashed'}
            self.buf += chunk
        line, self.buf = self.buf.split(b'\n', 1)
        try:
            return sexp.loads(line.decode())
        except ValueError as e:
            return {'crash': f'bad reply: {e}'}


# ---------------------------------------------------------------- running

def run_test(test, server, files, strict, now):
    qpath = uri_path(test['query'])
    query = qpath.read_text(encoding='utf-8')
    base = str(test['query'])
    kind = test['type']
    if 'Syntax' in kind:
        op = 'parse_update' if 'Update' in kind else 'parse'
        reply = server.ask({'op': op, 'query': query, 'base': base})
        for k in ('timeout', 'crash', 'error'):
            if k in reply:
                return k, reply[k]
        bad = 'parse_error' in reply
        if kind.startswith('Negative'):
            return ('pass', None) if bad else ('fail', 'accepted an invalid query')
        return ('fail', reply['parse_error']) if bad else ('pass', None)

    if kind == 'UpdateEvaluationTest':
        try:
            default = [t for d in test['data'] for t in files.graph(d)]
            named = [[str(name), files.graph(src)] for name, src in test['graph_data']]
        except Exception as e:  # noqa: BLE001
            return 'harness-error', f'{type(e).__name__}: {e}'
        msg = {'op': 'update', 'query': query, 'base': base, 'default': default, 'named': named,
               'graphs': [], 'now': now, 'seed': 1}
        reply = server.ask(msg)
        for k in ('timeout', 'crash', 'parse_error'):
            if k in reply:
                return k.replace('_', '-'), reply[k]
        if test.get('result_status') == 'failure':
            return ('pass', None) if 'error' in reply else ('fail', 'expected update failure')
        if 'error' in reply:
            return 'error', reply['error']
        if test.get('result_status') == 'success' and not test.get('result_data') and not test.get('result_graph_data'):
            return 'pass', None
        # Compare default graph and named graphs up to isomorphism
        try:
            exp_default = Graph()
            for d in test.get('result_data', []):
                p = uri_path(d)
                exp_default.parse(p, format=rdflib.util.guess_format(str(p)) or 'turtle', publicID=str(d))
            act_default = Graph()
            for s, p, o in reply['default']:
                act_default.add((rdflib_term(s), rdflib_term(p), rdflib_term(o)))
            if not isomorphic(act_default, exp_default):
                return 'fail', 'default graph mismatch'
            exp_named = {}
            for name, src in test.get('result_graph_data', []):
                eg = Graph()
                p = uri_path(src)
                eg.parse(p, format=rdflib.util.guess_format(str(p)) or 'turtle', publicID=str(src))
                exp_named[str(name)] = eg
            act_named = {}
            for iri, triples in reply['named']:
                ag = Graph()
                for s, p, o in triples:
                    ag.add((rdflib_term(s), rdflib_term(p), rdflib_term(o)))
                act_named[iri] = ag
            if set(act_named.keys()) != set(exp_named.keys()):
                return 'fail', {'expected_graphs': sorted(exp_named.keys()), 'actual_graphs': sorted(act_named.keys())}
            for iri, eg in exp_named.items():
                if not isomorphic(act_named[iri], eg):
                    return 'fail', f'named graph mismatch: {iri}'
            return 'pass', None
        except Exception as e:  # noqa: BLE001
            return 'harness-error', f'{type(e).__name__}: {e}'

    info = server.ask({'op': 'parse', 'query': query, 'base': base})
    for k in ('timeout', 'crash', 'error'):
        if k in info:
            return k, info[k]
    if 'parse_error' in info:
        return 'parse-error', info['parse_error']
    try:
        default = [t for d in test['data'] for t in files.graph(d)]
        named = [[str(name), files.graph(src)] for name, src in test['graph_data']]
        pool = []
        for iri in info['from'] + info['from_named']:
            if iri.startswith('file://') and uri_path(iri).exists():
                pool.append([iri, files.graph(URIRef(iri))])
        expect = parse_result_file(test['result']) if test['result'] is not None else None
    except Exception as e:  # noqa: BLE001 - unreadable test inputs are reported, not fatal
        return 'harness-error', f'{type(e).__name__}: {e}'
    msg = {'op': 'query', 'query': query, 'base': base, 'default': default, 'named': named,
           'graphs': pool, 'now': now, 'seed': 1}
    reply = server.ask(msg)
    for k in ('timeout', 'crash', 'parse_error', 'error'):
        if k in reply:
            return k.replace('_', '-'), reply[k]
    if expect is None:
        return 'harness-error', 'no expected result'
    if kind == 'CSVResultFormatTest':
        text = uri_path(test['result']).read_text(encoding='utf-8')
        got = render_csv(reply)
        return ('pass', None) if csv_equal(got, text) else ('fail', {'expected': text, 'actual': got})
    if expect['kind'] == 'ask':
        if reply['kind'] != 'ask':
            return 'fail', f"expected a boolean, got {reply['kind']}"
        ok = reply['boolean'] == expect['boolean']
        return ('pass', None) if ok else ('fail', {'expected': expect['boolean'], 'actual': reply['boolean']})
    if expect['kind'] == 'graph':
        if reply['kind'] != 'graph':
            return 'fail', f"expected a graph, got {reply['kind']}"
        if compare_graph(reply, expect):
            return 'pass', None
        return 'fail', {'expected': sorted(expect['graph'].serialize(format='nt').splitlines()),
                        'actual': [sexp.dumps(t) for t in reply['triples']]}
    if reply['kind'] != 'select':
        return 'fail', f"expected solutions, got {reply['kind']}"
    if expect['vars'] and set(expect['vars']) != set(reply['vars']):
        return 'fail', {'expected_vars': expect['vars'], 'actual_vars': reply['vars']}
    if compare_select(reply, expect, test, info.get('order_vars', []), strict):
        return 'pass', None
    exp_keys = [json.dumps(row_key(r, strict), sort_keys=True, default=str) for r in expect['rows']]
    act_keys = [json.dumps(row_key(r, strict), sort_keys=True, default=str) for r in reply['rows']]
    missing = list((Counter(exp_keys) - Counter(act_keys)).elements())
    extra = list((Counter(act_keys) - Counter(exp_keys)).elements())
    return 'fail', {'missing': missing[:10], 'extra': extra[:10],
                    'expected_count': len(exp_keys), 'actual_count': len(act_keys)}


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--filter', default='')
    p.add_argument('--limit', type=int)
    p.add_argument('--show-failures', type=int, default=0)
    p.add_argument('--out', type=Path)
    p.add_argument('--timeout', type=float, default=30.0, help='Seconds per request')
    p.add_argument('--strict-lexical', action='store_true',
                   help='Compare numeric literals by lexical form instead of by value')
    a = p.parse_args()
    root = upstream_path('rdf-tests') / 'sparql'
    tests = load_manifests([root / 'sparql10/manifest.ttl', root / 'sparql11/manifest-all.ttl'])
    tests = [t for t in tests if a.filter in t['id'] or a.filter in t['dir'] or a.filter in t['name']]
    if a.limit:
        tests = tests[:a.limit]
    server = Server(a.timeout)
    files = Files()
    now = datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%S.%f')[:-3] + 'Z'
    results = []
    for t in tests:
        reason = skip_reason(t)
        if reason:
            status, detail = 'skip: ' + reason, None
        else:
            try:
                status, detail = run_test(t, server, files, a.strict_lexical, now)
            except Exception as e:  # noqa: BLE001
                status, detail = 'harness-error', f'{type(e).__name__}: {e}'
        results.append({'id': t['id'], 'name': t['name'], 'dir': t['dir'], 'type': t['type'],
                        'approval': t['approval'], 'status': status, 'detail': detail,
                        'query': str(t['query']) if t['query'] is not None else None})
    server.kill()

    def table(title, key):
        groups = defaultdict(Counter)
        for r in results:
            s = r['status']
            groups[key(r)]['skip' if s.startswith('skip') else ('pass' if s == 'pass' else 'fail')] += 1
        print(f'\n{title:<34} {"pass":>6} {"fail":>6} {"skip":>6}')
        for k in sorted(groups):
            c = groups[k]
            print(f'{k:<34} {c["pass"]:6d} {c["fail"]:6d} {c["skip"]:6d}')

    counts = Counter(r['status'] for r in results)
    print('status counts:')
    for k, v in sorted(counts.items()):
        print(f'{v:6d}  {k}')
    table('approval', lambda r: r['approval'])
    table('test type', lambda r: r['type'])
    table('directory', lambda r: r['dir'])
    shown = 0
    for r in results:
        if r['status'] != 'pass' and not r['status'].startswith('skip') and shown < a.show_failures:
            print('---', r['id'], r['status'])
            if r['query']:
                try:
                    print(uri_path(r['query']).read_text(encoding='utf-8').strip()[:800])
                except OSError:
                    pass
            print(json.dumps(r['detail'], default=str)[:1500])
            shown += 1
    if a.out:
        a.out.parent.mkdir(parents=True, exist_ok=True)
        a.out.write_text(json.dumps({'counts': counts, 'results': results}, indent=1, default=str))
    return int(any(r['status'] != 'pass' and not r['status'].startswith('skip') for r in results))


if __name__ == '__main__':
    sys.exit(main())
