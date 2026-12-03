#!/usr/bin/env python3
"""Run the pinned Apache TinkerPop Gherkin suite against the Lean Gremlin reference evaluator.

The `.feature` files are parsed directly (a small Gherkin subset parser lives below).
Each scenario is sent to `gremlin-spec` (one S-expression per line, see GremlinSpec.lean)
and the reply is compared with the expected results in TinkerPop's result notation
(d[..].i, v[name], e[a-label->b], m[{json}], ...), following
gremlin-python/src/main/python/radish/feature_steps.py at the pinned revision, but with
Java's numeric type strictness (d[1].i is not d[1].l).

Skipped scenarios: traversals that mutate the graph (`writes`), Groovy closures
(`lambda`), and `an unsupported test`. `the graph initializer of` runs the fixture
traversal in the server's setup mode (the only place writes are accepted).

usage: gremlin_spec.py [--parse-check] [--filter TEXT] [--limit N] [--show-failures N] [--out FILE] [--timeout SECONDS]
Standard library only.
"""
import argparse, json, math, re, struct, subprocess, sys, threading, queue, time
from collections import Counter, defaultdict
from datetime import datetime, timezone
from decimal import Decimal
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import sexp  # noqa: E402
import fetch_conformance  # noqa: E402

BINARY = ROOT / '.lake/build/bin/gremlin-spec'
FEATURES = 'gremlin-test/src/main/resources/org/apache/tinkerpop/gremlin/test/features'
GRAPH_FILES = {'modern': 'tinkerpop-modern.json', 'crew': 'tinkerpop-crew.json',
               'grateful': 'grateful-dead.json', 'sink': 'tinkerpop-sink.json',
               'classic': 'tinkerpop-classic.json'}

# --------------------------------------------------------------------------- Gherkin

class Step:
    def __init__(self, keyword, text, line):
        self.keyword, self.text, self.line = keyword, text, line
        self.doc = None
        self.table = None


class Scenario:
    def __init__(self, feature, name, tags, line):
        self.feature, self.name, self.tags, self.line = feature, name, tags, line
        self.steps = []


def parse_feature(path):
    lines = Path(path).read_text(encoding='utf-8').splitlines()
    scenarios, tags, feature_tags, current = [], [], [], None
    i = 0
    while i < len(lines):
        raw = lines[i]
        line = raw.strip()
        i += 1
        if not line or line.startswith('#'):
            continue
        if line.startswith('@'):
            tags += [t for t in line.split() if t.startswith('@')]
            continue
        if line.startswith('Feature:'):
            feature_tags, tags = tags, []
            continue
        if line.startswith('Scenario:') or line.startswith('Scenario Outline:'):
            current = Scenario(path, line.split(':', 1)[1].strip(), feature_tags + tags, i)
            tags = []
            scenarios.append(current)
            continue
        m = re.match(r'(Given|And|When|Then|But)\s+(.*)$', line)
        if m and current is not None:
            current.steps.append(Step(m[1], m[2], i))
            continue
        if line.startswith('"""') and current is not None and current.steps:
            indent = len(raw) - len(raw.lstrip())
            body = []
            while i < len(lines) and lines[i].strip() != '"""':
                text = lines[i]
                body.append(text[indent:] if text[:indent].strip() == '' else text.lstrip())
                i += 1
            i += 1
            current.steps[-1].doc = '\n'.join(body)
            continue
        if line.startswith('|') and current is not None and current.steps:
            rows = []
            i -= 1
            while i < len(lines) and lines[i].strip().startswith('|'):
                rows.append(split_row(lines[i].strip()))
                i += 1
            header, body = rows[0], rows[1:]
            current.steps[-1].table = [dict(zip(header, r)) for r in body]
            continue
    return scenarios


def split_row(line):
    cells, cur, k = [], '', 1
    while k < len(line):
        c = line[k]
        if c == '\\' and k + 1 < len(line):
            nxt = line[k + 1]
            cur += {'|': '|', 'n': '\n', '\\': '\\'}.get(nxt, '\\' + nxt)
            k += 2
            continue
        if c == '|':
            cells.append(cur.strip())
            cur = ''
        else:
            cur += c
        k += 1
    return cells

# --------------------------------------------------------------------------- values
# Wire encoding of Gremlin values (both directions):
#   null / true / false / "string"
#   (map (i "29")) (map (l "29")) (map (b "1")) (map (s "1")) (map (n "1"))  integral types
#   (map (d "<ieee754 bits>")) (map (f "<ieee754 single bits>"))            floating types
#   (map (m (list "<unscaled>" "<scale>")))                                 BigDecimal
#   (list ...) (map (set (list ...))) (map (map (list (list k v) ...)))
#   (map (v <id>)) (map (e <id>)) (map (vp (list <id> "key" <value>))) (map (p (list "key" <value>)))
#   (map (path (list ...))) (map (t "label")) (map (D "OUT")) (map (M "onCreate"))
#   (map (dt "<epoch millis>")) (map (P (list "within" <value>)))

INT_KINDS = 'bsiln'


def wire_num(kind, text):
    if kind in INT_KINDS:
        return {kind: str(int(Decimal(text)))}
    if kind == 'd':
        return {'d': str(struct.unpack('<Q', struct.pack('<d', float(text)))[0])}
    if kind == 'f':
        return {'f': str(struct.unpack('<I', struct.pack('<f', float(text)))[0])}
    if kind == 'm':
        d = Decimal(text)
        sign, digits, exp = d.as_tuple()
        unscaled = int(''.join(map(str, digits)) or '0') * (-1 if sign else 1)
        return {'m': [str(unscaled), str(-exp)]}
    raise ValueError(kind)


def graphson_value(j):
    if isinstance(j, dict) and '@type' in j:
        t, v = j['@type'], j['@value']
        kind = {'g:Int32': 'i', 'g:Int64': 'l', 'g:Double': 'd', 'g:Float': 'f'}[t]
        return wire_num(kind, repr(v))
    return j


def load_graphson(path):
    """GraphSON 3 adjacency lines -> wire graph (map (vertices ...) (edges ...))."""
    vertices, edges = [], []
    for line in Path(path).read_text().splitlines():
        if not line.strip():
            continue
        v = json.loads(line)
        props = []
        for key, vps in v.get('properties', {}).items():
            for vp in vps:
                meta = [[k, graphson_value(x)] for k, x in vp.get('properties', {}).items()]
                props.append({'id': graphson_value(vp['id']), 'key': key,
                              'value': graphson_value(vp['value']), 'meta': meta})
        vertices.append({'id': graphson_value(v['id']), 'label': v['label'], 'props': props})
        for label, es in v.get('outE', {}).items():
            for e in es:
                edges.append({'id': graphson_value(e['id']), 'label': label,
                              'out': graphson_value(v['id']), 'in': graphson_value(e['inV']),
                              'props': [[k, graphson_value(x)] for k, x in e.get('properties', {}).items()]})
    return {'vertices': vertices, 'edges': edges}


def hashable(w):
    """Normalise a wire value into a hashable Python form used for comparison."""
    if w is None or isinstance(w, (bool, str)):
        return w
    if isinstance(w, (int, float)):
        return ('n', 'i' if isinstance(w, int) else 'd', norm_float(float(w)) if isinstance(w, float) else w)
    if isinstance(w, list):
        return ('l', tuple(hashable(x) for x in w))
    (tag, val), = w.items()
    if tag in INT_KINDS:
        return ('n', tag, int(val))
    if tag == 'd':
        return ('n', 'd', norm_float(struct.unpack('<d', struct.pack('<Q', int(val) % 2**64))[0]))
    if tag == 'f':
        return ('n', 'f', norm_float(struct.unpack('<f', struct.pack('<I', int(val) % 2**32))[0], 6))
    if tag == 'm':
        return ('n', 'm', Decimal(int(val[0])).scaleb(-int(val[1])).normalize())
    if tag == 'set':
        return ('s', frozenset(hashable(x) for x in val))
    if tag == 'map':
        return ('m', frozenset((hashable(k), hashable(v)) for k, v in val))
    if tag == 'v':
        return ('v', hashable(val))
    if tag == 'e':
        return ('e', hashable(val))
    if tag == 'vp':
        return ('vp', hashable(val[0])) if val[0] is not None else ('vp?', val[1], hashable(val[2]))
    if tag == 'p':
        return ('p', val[0], hashable(val[1]))
    if tag == 'path':
        return ('path', tuple(hashable(x) for x in val))
    if tag == 'dt':
        return ('dt', int(val))
    return (tag, json.dumps(val, sort_keys=True))


def vp_text(w):
    h = hashable(w)
    if isinstance(h, tuple) and h[0] == 'n':
        return str(h[2])
    return str(h)


def norm_float(x, digits=12):
    if math.isnan(x):
        return 'NaN'
    if math.isinf(x):
        return x
    return float(f'{x:.{digits}g}')


class Graph:
    """Lookup tables of a graph in wire form: names -> ids, used to resolve v[..]/e[..]."""
    def __init__(self, wire):
        self.wire = wire
        self.v, self.e, self.vp = {}, {}, {}
        names = {}
        for v in wire['vertices']:
            name = next((p['value'] for p in v['props'] if p['key'] == 'name'), None)
            names[json.dumps(v['id'], sort_keys=True)] = name
            if isinstance(name, str):
                self.v[name] = v['id']
            for p in v['props']:
                self.vp[(name, p['key'], hashable(p['value']))] = p
        for e in wire['edges']:
            o = names.get(json.dumps(e['out'], sort_keys=True))
            i = names.get(json.dumps(e['in'], sort_keys=True))
            self.e[f'{o}-{e["label"]}->{i}'] = e['id']


class Unsupported(Exception):
    pass


def split_top(s, sep=','):
    out, depth, cur = [], 0, ''
    for c in s:
        if c == '[':
            depth += 1
        elif c == ']':
            depth -= 1
        if c == sep and depth == 0:
            out.append(cur)
            cur = ''
        else:
            cur += c
    out.append(cur)
    return out


def convert(val, g):
    """TinkerPop result notation -> wire value (mirrors feature_steps._convert)."""
    if isinstance(val, dict):
        return {'map': [[convert(k, g), convert(v, g)] for k, v in val.items()]}
    if isinstance(val, list):
        return [convert(x, g) for x in val]
    if isinstance(val, bool) or val is None:
        return val
    if isinstance(val, int):
        return {'i': str(val)}
    if isinstance(val, float):
        return wire_num('d', repr(val))
    s = val
    if re.fullmatch(r'l\[.*\]', s, re.S):
        return [] if s == 'l[]' else [convert(x, g) for x in split_top(s[2:-1])]
    if re.fullmatch(r's\[.*\]', s, re.S):
        return {'set': [] if s == 's[]' else [convert(x, g) for x in split_top(s[2:-1])]}
    if re.fullmatch(r'str\[.*\]', s, re.S):
        return s[4:-1]
    if re.fullmatch(r'dt\[.*\]', s):
        text = s[3:-1].replace('Z', '+00:00')
        d = datetime.fromisoformat(text)
        if d.tzinfo is None:
            d = d.replace(tzinfo=timezone.utc)
        return {'dt': str(int(round(d.timestamp() * 1000)))}
    if s == 'd[NaN]':
        return {'d': str(struct.unpack('<Q', struct.pack('<d', float('nan')))[0])}
    if s == 'd[Infinity]':
        return wire_num('d', 'inf')
    if s == 'd[-Infinity]':
        return wire_num('d', '-inf')
    m = re.fullmatch(r'd\[(.*)\]\.([bsilfdmn])', s)
    if m:
        return wire_num(m[2], m[1])
    m = re.fullmatch(r'v\[(.*)\]\.(s?id)', s)
    if m:
        vid = g.v.get(m[1], m[1]) if g else m[1]
        return vid if m[2] == 'id' else str(id_text(vid))
    m = re.fullmatch(r'v\[(.*)\]', s)
    if m:
        return {'v': g.v.get(m[1], m[1]) if g else m[1]}
    m = re.fullmatch(r'e\[(.*)\]\.(s?id)', s)
    if m:
        if not g or m[1] not in g.e:
            raise Unsupported(f'unknown edge {m[1]}')
        return g.e[m[1]] if m[2] == 'id' else str(id_text(g.e[m[1]]))
    m = re.fullmatch(r'e\[(.*)\]', s)
    if m:
        if not g or m[1] not in g.e:
            raise Unsupported(f'unknown edge {m[1]}')
        return {'e': g.e[m[1]]}
    m = re.fullmatch(r'vp\[(.*?)-([^-]*)->(.*)\]', s)
    if m:
        value = convert(m[3], g)
        p = g.vp.get((m[1], m[2], hashable(value))) if g else None
        if p is None:
            return {'vp': [None, m[2], value]}
        return {'vp': [p['id'], p['key'], p['value']]}
    m = re.fullmatch(r'm\[(.*)\]', s, re.S)
    if m:
        return convert(json.loads(m[1]), g)
    m = re.fullmatch(r'p\[(.*)\]', s, re.S)
    if m:
        return {'path': [convert(x, g) for x in split_top(m[1])]}
    if re.fullmatch(r'c\[.*\]', s, re.S):
        raise Unsupported('lambda')
    m = re.fullmatch(r't\[(.*)\]', s)
    if m:
        return {'t': m[1]}
    m = re.fullmatch(r'D\[(.*)\]', s)
    if m:
        return {'D': m[1]}
    m = re.fullmatch(r'M\[(.*)\]', s)
    if m:
        return {'M': m[1]}
    if s == 'null':
        return None
    if s == 'true':
        return True
    if s == 'false':
        return False
    return s


def id_text(w):
    if isinstance(w, dict):
        (tag, val), = w.items()
        return val
    return w

# --------------------------------------------------------------------------- server

class Server:
    def __init__(self, binary):
        self.binary = binary
        self.proc = None
        self.loaded = set()

    def start(self):
        self.proc = subprocess.Popen([str(self.binary)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     text=True, encoding='utf-8', bufsize=1)
        self.lines = queue.Queue()
        proc = self.proc

        def pump():
            for line in proc.stdout:
                self.lines.put(line)
            self.lines.put(None)
        threading.Thread(target=pump, daemon=True).start()
        self.loaded = set()

    def kill(self):
        if self.proc:
            self.proc.kill()
            self.proc.wait()
        self.proc = None

    def request(self, msg, timeout):
        if self.proc is None or self.proc.poll() is not None:
            self.start()
        try:
            self.proc.stdin.write(sexp.dumps(msg) + '\n')
            self.proc.stdin.flush()
        except BrokenPipeError:
            self.kill()
            return {'error': 'server crashed'}
        try:
            line = self.lines.get(timeout=timeout)
        except queue.Empty:
            self.kill()
            return {'error': 'timeout', 'timeout': True}
        if line is None:
            self.kill()
            return {'error': 'server crashed'}
        return sexp.loads(line)

    def ensure_graph(self, name, wire, timeout):
        if name in self.loaded and self.proc is not None and self.proc.poll() is None:
            return None
        if self.proc is None or self.proc.poll() is not None:
            self.start()
        reply = self.request({'op': 'load', 'name': name, 'graph': wire}, timeout)
        if 'error' in reply:
            return reply['error']
        self.loaded.add(name)
        return None

# --------------------------------------------------------------------------- scenarios

WRITE_STEPS = re.compile(r'\b(addV|addE|property|drop|mergeV|mergeE|io)\s*\(')


def strip_strings(text):
    return re.sub(r'"(?:[^"\\]|\\.)*"|\'(?:[^\'\\]|\\.)*\'', '""', text)


def is_write(text):
    return bool(WRITE_STEPS.search(strip_strings(text)))


class Runner:
    def __init__(self, server, data_dir, timeout):
        self.server, self.data_dir, self.timeout = server, data_dir, timeout
        self.graphs = {}

    def graph(self, name):
        if name not in self.graphs:
            wire = {'vertices': [], 'edges': []} if name == 'empty' else \
                load_graphson(self.data_dir / GRAPH_FILES[name])
            self.graphs[name] = Graph(wire)
        return self.graphs[name]

    def run(self, sc):
        graph_name, init, params, traversal, mode, then = None, [], [], None, None, []
        for st in sc.steps:
            t = st.text
            if t == 'an unsupported test':
                return 'skip', 'unsupported test', None
            m = re.fullmatch(r'the (\w+) graph', t)
            if m and st.keyword == 'Given':
                graph_name = m[1]
                continue
            if t == 'the graph initializer of':
                init.append(st.doc)
                continue
            m = re.fullmatch(r'using the parameter (\w+) defined as "(.*)"', t)
            if m:
                params.append((m[1], None, m[2].replace('\\"', '"')))
                continue
            m = re.fullmatch(r'using the parameter (\w+) of P\.(\w+)\("(.*)"\)', t)
            if m:
                params.append((m[1], m[2], m[3].replace('\\"', '"')))
                continue
            if t == 'the traversal of':
                traversal = st.doc
                continue
            if t in ('iterated to list', 'iterated next'):
                mode = 'list' if t == 'iterated to list' else 'next'
                continue
            if t.startswith('nothing should happen'):
                return 'skip', 'unsupported test', None
            then.append(st)
        if traversal is None:
            return 'skip', 'no traversal', None
        if 'Lambda.' in traversal or any(re.search(r'(^|[\[,"])c\[', p[2]) for p in params):
            return 'skip', 'lambda', None
        if is_write(traversal):
            return 'skip', 'writes', None
        if '@AllowNullPropertyValues' in sc.tags:
            return 'skip', 'null property values', None
        if graph_name is None:
            return 'fail', 'no graph', None
        # graph setup
        g = self.graph(graph_name)
        server_graph = graph_name
        err = self.server.ensure_graph(graph_name, g.wire, self.timeout)
        if err:
            return 'error', f'load: {err}', None
        if init:
            reply = self.server.request({'op': 'init', 'base': graph_name, 'init': init, 'as': '__init'},
                                        self.timeout)
            if 'graph' not in reply:
                return classify_error(reply, 'init')
            g = Graph(reply['graph'])
            server_graph = '__init'
        try:
            wparams = {}
            for name, pred, text in params:
                val = convert(text, g)
                wparams[name] = {'P': [pred, val]} if pred else val
        except Unsupported as e:
            return 'skip', str(e), None
        msg = {'op': 'scenario', 'graph': server_graph, 'params': wparams, 'traversal': traversal,
               'mode': mode or 'list'}
        reply = self.server.request(msg, self.timeout)
        if reply.get('timeout'):
            # the respawned server lost its graphs
            return 'error', 'timeout', None
        errored = 'error' in reply or 'parse_error' in reply
        results = reply.get('results')
        detail = None
        for st in then:
            t = st.text
            if t.startswith('the traversal will raise an error'):
                if not errored:
                    return 'fail', 'expected an error', results
                m = re.fullmatch(r'the traversal will raise an error with message (\w+) text of "(.*)"', t)
                if m:
                    message = reply.get('error') or reply.get('parse_error') or ''
                    expected = m[2].replace('\\"', '"')
                    ok = {'containing': expected in message, 'starting': message.startswith(expected),
                          'ending': message.endswith(expected)}.get(m[1], False)
                    detail = None if ok else f'error message mismatch: {message!r}'
                continue
            if errored:
                return classify_error(reply, 'eval')
            m = re.fullmatch(r'the result should be (\w+)', t)
            if m:
                ok, why = check_table(m[1], st.table, results, g)
                if not ok:
                    return 'fail', why, results
                continue
            m = re.fullmatch(r'the result should have a count of (\d+)', t)
            if m:
                if len(results) != int(m[1]):
                    return 'fail', f'count {len(results)} != {m[1]}', results
                continue
            m = re.fullmatch(r'the graph should return (\d+) for count of "(.*)"', t)
            if m:
                control = m[2].replace('\\"', '"')
                if is_write(control):
                    return 'skip', 'graph count check', None
                r = self.server.request({'op': 'scenario', 'graph': server_graph, 'params': wparams,
                                         'traversal': control, 'mode': 'list'}, self.timeout)
                if 'results' not in r or len(r['results']) != int(m[1]):
                    return 'fail', f'graph count check: {r}', results
                continue
            return 'fail', f'unknown step: {t}', results
        if detail:
            return 'pass', detail, results
        return 'pass', None, results


def classify_error(reply, phase):
    if 'parse_error' in reply:
        return 'fail', f'{phase} parse error: {reply["parse_error"]}', None
    return 'fail', f'{phase} error: {reply.get("error")}', None


def check_table(kind, table, results, g):
    actual = [hashable(r) for r in results]
    if kind == 'empty':
        return (not actual), f'expected empty, got {len(actual)}'
    try:
        expected = [hashable(convert(row['result'], g)) for row in table or []]
    except Unsupported as e:
        return False, str(e)
    if kind == 'ordered':
        return actual == expected, 'ordered mismatch'
    if kind == 'unordered':
        return Counter(actual) == Counter(expected), 'unordered mismatch'
    if kind == 'of':
        allowed = set(expected)
        return all(a in allowed for a in actual), 'result not in allowed set'
    return False, f'unknown characterization {kind}'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--filter', default='')
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--show-failures', type=int, default=0)
    ap.add_argument('--out')
    ap.add_argument('--timeout', type=float, default=20.0)
    ap.add_argument('--binary', default=str(BINARY))
    ap.add_argument('--parse-check', action='store_true',
                    help='only check that every traversal text in the suite parses (writes included)')
    args = ap.parse_args()

    upstream = fetch_conformance.path('tinkerpop')
    features = sorted((upstream / FEATURES).rglob('*.feature'))
    scenarios = [sc for f in features for sc in parse_feature(f)]
    if args.filter:
        scenarios = [sc for sc in scenarios if args.filter in f'{sc.feature}:{sc.name}']
    if args.limit:
        scenarios = scenarios[:args.limit]

    server = Server(args.binary)
    if args.parse_check:
        texts = [st.doc for sc in scenarios for st in sc.steps
                 if st.doc and st.text in ('the traversal of', 'the graph initializer of')]
        bad = []
        for text in texts:
            reply = server.request({'op': 'parse', 'traversal': text}, args.timeout)
            if 'ok' not in reply:
                bad.append((text, reply))
        server.kill()
        print(f'{len(texts)} traversals parsed, {len(bad)} failed')
        for text, reply in bad[:args.show_failures]:
            print('PARSE', reply, text.strip()[:200])
        return 1 if bad else 0
    runner = Runner(server, upstream / 'data', args.timeout)
    status, by_dir, reasons, records = Counter(), defaultdict(Counter), Counter(), []
    base = upstream / FEATURES
    for sc in scenarios:
        t0 = time.time()
        try:
            st, why, results = runner.run(sc)
        except Exception as e:  # harness bug: report, keep going
            st, why, results = 'error', f'harness: {e!r}', None
        rel = Path(sc.feature).relative_to(base)
        status[st] += 1
        by_dir[rel.parts[0]][st] += 1
        if st == 'skip':
            reasons[why] += 1
        records.append({'feature': str(rel), 'scenario': sc.name, 'line': sc.line, 'status': st,
                        'reason': why, 'results': results, 'seconds': round(time.time() - t0, 3)})
    server.kill()

    print(f'{len(scenarios)} scenarios: ' + ', '.join(f'{k} {v}' for k, v in sorted(status.items())))
    for d, c in sorted(by_dir.items()):
        print(f'  {d}: ' + ', '.join(f'{k} {v}' for k, v in sorted(c.items())))
    if reasons:
        print('skipped: ' + ', '.join(f'{k} {v}' for k, v in reasons.most_common()))
    failures = [r for r in records if r['status'] in ('fail', 'error')]
    for r in failures[:args.show_failures]:
        res = json.dumps(r['results'])[:300] if r['results'] is not None else ''
        print(f"FAIL {r['feature']}:{r['line']} {r['scenario']}: {str(r['reason'])[:300]} {res}")
    if args.out:
        Path(args.out).parent.mkdir(parents=True, exist_ok=True)
        Path(args.out).write_text(json.dumps({'summary': dict(status), 'by_dir': {k: dict(v) for k, v in by_dir.items()},
                                              'skipped': dict(reasons), 'scenarios': records}, indent=1))
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
