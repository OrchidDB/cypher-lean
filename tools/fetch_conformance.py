#!/usr/bin/env python3
"""Fetch the pinned Gremlin and SPARQL conformance suites.

Sparse, shallow checkouts land in `target/upstream/<name>` (override with
CONFORMANCE_CACHE). The revisions match orchiddb/conformance/upstream/sources.json.

usage: fetch_conformance.py [tinkerpop] [rdf-tests]
"""
import os, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CACHE = Path(os.environ.get('CONFORMANCE_CACHE', ROOT / 'target/upstream'))

SOURCES = {
    'tinkerpop': {
        'url': 'https://github.com/apache/tinkerpop.git',
        'revision': 'fa698ba2aba8967dcd17eb61cb13648b934fab5b',  # 3.7.4
        'paths': ['gremlin-test/src/main/resources/org/apache/tinkerpop/gremlin/test/features',
                  'data'],
    },
    'rdf-tests': {
        'url': 'https://github.com/w3c/rdf-tests.git',
        'revision': '369a90d1a60c021b746df2e411da0ff36258a758',
        'paths': ['sparql/sparql10', 'sparql/sparql11'],
    },
    'flink': {
        'url': 'https://github.com/apache/flink.git',
        'revision': 'd0c1816e2f3c2b3f9de782e093e231d04409369a',  # release-1.20.6
        'paths': [
            'flink-table/flink-sql-parser/src/main/codegen/includes/parserImpls.ftl',
            'flink-table/flink-table-common/src/main/java/org/apache/flink/table/functions/BuiltInFunctionDefinitions.java',
            'flink-table/flink-table-planner/src/test/resources/org/apache/flink/table/planner/plan/stream/sql',
        ],
    },
    'flink2': {
        'url': 'https://github.com/apache/flink.git',
        'revision': 'ae887b4ee203565e859a7008a23dd4b86a6bbcfc',  # release-2.3.1
        'paths': [
            'flink-table/flink-sql-parser/src/main/codegen/includes/parserImpls.ftl',
            'flink-table/flink-table-common/src/main/java/org/apache/flink/table/functions/BuiltInFunctionDefinitions.java',
            'flink-table/flink-table-planner/src/test/resources/org/apache/flink/table/planner/plan/stream/sql',
        ],
    },
    'spark': {
        'url': 'https://github.com/apache/spark.git',
        'revision': '5a48a37b2dbd7b51e3640cd1d947438459556cc6',  # v3.5.8
        'paths': [
            'sql/api/src/main/antlr4/org/apache/spark/sql/catalyst/parser/SqlBaseParser.g4',
            'sql/catalyst/src/main/scala/org/apache/spark/sql/catalyst/analysis/FunctionRegistry.scala',
            'sql/core/src/test/resources/sql-tests/inputs',
            'sql/core/src/test/resources/sql-tests/results',
        ],
    },
}


def git(dest, *args, **kw):
    return subprocess.run(['git', '-C', str(dest), *args], check=True, **kw)


def fetch(name):
    src = SOURCES[name]
    dest = CACHE / name
    if not (dest / '.git').exists():
        dest.mkdir(parents=True, exist_ok=True)
        git(dest, 'init', '-q')
        git(dest, 'remote', 'add', 'origin', src['url'])
    git(dest, 'sparse-checkout', 'set', '--no-cone', *src['paths'])
    head = subprocess.run(['git', '-C', str(dest), 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    if head != src['revision']:
        git(dest, 'fetch', '-q', '--depth', '1', '--filter=blob:none', 'origin', src['revision'])
        git(dest, 'checkout', '-q', '--detach', src['revision'])
    dirty = subprocess.check_output(['git', '-C', str(dest), 'status', '--porcelain'], text=True).strip()
    if dirty:
        sys.exit(f'modified upstream checkout: {dest}')
    print(name, src['revision'], dest)
    return dest


def path(name):
    """Checkout directory for `name`, fetching it on first use."""
    dest = CACHE / name
    return dest if (dest / '.git').exists() else fetch(name)


if __name__ == '__main__':
    for name in sys.argv[1:] or SOURCES:
        fetch(name)
