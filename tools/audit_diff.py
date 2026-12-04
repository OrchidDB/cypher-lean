"""Summarize a lean_native_tck run against a previous one: lost passes and failure groups."""
import json, re, sys
from collections import Counter, defaultdict

new = {r['id']: r for r in json.load(open(sys.argv[1]))['results']}
old = {r['id']: r for r in json.load(open(sys.argv[2]))['results']} if len(sys.argv) > 2 else {}
lost = [i for i in old if old[i]['status'] == 'pass' and new[i]['status'] != 'pass']
print('lost', len(lost))
for i in lost[:40]:
    print('  ', i.split('/')[-1], new[i]['status'], str(new[i].get('detail'))[:200].replace('\n', ' '))
groups = defaultdict(list)
for r in new.values():
    if r['status'] in ('pass',):
        continue
    detail = str(r.get('detail'))
    detail = re.sub(r'.*unsupported in \w+: ', '', detail)
    key = (r['status'], re.sub(r'\d+', 'N', detail)[:70])
    groups[key].append(r)
for key, rs in sorted(groups.items(), key=lambda kv: -len(kv[1]))[:int(sys.argv[3]) if len(sys.argv) > 3 else 40]:
    print(len(rs), key[0], '|', key[1], '|', re.sub(r'\s+', ' ', rs[0]['query'])[:110], '|', rs[0]['id'].split('/')[-1])
