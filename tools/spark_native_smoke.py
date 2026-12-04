#!/usr/bin/env python3
"""Execute native SQL against Spark 3.5+ (spark-sql/SPARK_HOME must be configured).
Run after `lake build cypher-lean`; no Python Spark dependency is needed.
"""
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CASES = [
    ("RETURN [1, 2][-1] AS x, [1][20] AS missing", "2\tNULL"),
    ("UNWIND [3, 1, 2] AS x RETURN collect(x) AS xs", "[3,1,2]"),
    ("RETURN [x IN [1, 2, 3] WHERE x > 1 | x + 1] AS xs", "[3,4]"),
    ("RETURN {a: [1, 2], b: 'hello'} AS m", '{"a":[1,2],"b":"hello"}'),
    ("UNWIND [2024] AS y RETURN date({year: y, month: 2, day: 29}) AS d", "2024-02-29"),
    ("UNWIND [2020] AS y RETURN date({year: y, week: 53, dayOfWeek: 7}) AS d", "2021-01-03"),
    ("UNWIND [12] AS h RETURN localtime({hour: h, nanosecond: 1}) AS t", '{"$localtime":"12:00:00.000000001"}'),
    ("UNWIND [12] AS h RETURN localdatetime({year: 2024, hour: h, nanosecond: 1}) AS t", '{"$localdatetime":"2024-01-01T12:00:00.000000001"}'),
    ("RETURN split('a.b.', '.') AS xs, 'abc' STARTS WITH 'a' AS a, 'abc' CONTAINS 'b' AS b", '["a","b",""]\ttrue\ttrue'),
    ("RETURN range(3, 1, -1) AS xs, range(1, 0) AS empty", "[3,2,1]\t[]"),
    ("RETURN toInteger('1.5') AS i, 1.5 % 1.0 AS r", "1\t0.5"),
    ("UNWIND [3, 1, 2] AS x RETURN x ORDER BY x SKIP 1 LIMIT 1", "2"),
    ("RETURN [1, 'a', null] AS xs", '[1,"a",null]'),
    ("RETURN head([]) AS h, last([1, 2]) AS t, [1][9223372036854775807] AS x", 'NULL\t2\tNULL'),
    ("RETURN [1, 2, 3][1..3] AS xs, reverse([1, 2]) AS ys", '[2,3]\t[2,1]'),
    ("RETURN trim('  a  ') AS x, toString(1.5) AS y", 'a\t1.5'),
    ("UNWIND [3, 1, 3] AS x RETURN collect(DISTINCT x) AS xs, sum(x) AS s, avg(x) AS a", '[3,1]\t7\t2.3333333333333335'),
    ("UNWIND [[2], [1], []] AS x RETURN x ORDER BY x", '[]\n[1]\n[2]'),
    ("RETURN [1] AS x UNION ALL RETURN [2] AS x", '[1]\n[2]'),
    ("RETURN 'a\\'b\\\\c' AS `a``b`", "a'b\\c"),
    ("UNWIND range(1, 2) AS x UNWIND range(4, 5) AS y RETURN x, y", "1\t4\n1\t5\n2\t4\n2\t5"),
    ("RETURN {a: 1, b: 'hello'}.a AS x, keys({a: 1, b: 2}) AS ks", "1\t[\"a\",\"b\"]"),
    ("RETURN toBoolean(' TRUE ') AS b, toInteger('-2.75') AS i, toFloat('1.25e2') AS f", "true\t-2\t125.0"),
    ("RETURN substring('hello', 1, 2) AS s, left('hello', 2) AS l, right('hello', 2) AS r, replace('a.b', '.', '!') AS x", "el\the\tlo\ta!b"),
    ("RETURN date('2021-01-03').weekYear AS wy, date('2021-01-03').week AS w, date('2024-02-29').dayOfQuarter AS q", "2020\t53\t60"),
    ("RETURN toString(localtime({hour: 12, nanosecond: 120000000})) AS t", "12:00:00.12"),
    ("RETURN [[1, 2], [3]] AS xs", "[[1,2],[3]]"),
    ("UNWIND [3, null, 1] AS x RETURN collect(x) AS xs", "[3,1]"),
    ("UNWIND range(1, 3) AS x RETURN sum(x) AS s, avg(x) AS a, min(x) AS lo, max(x) AS hi", "6\t2.0\t1\t3"),
]


def compile_sql(query):
    result = subprocess.run(
        [str(ROOT / '.lake/build/bin/cypher-lean'), str(ROOT / 'examples/mapping.sexp'),
         '--emit', 'sql', '--dialect', 'spark', '--no-fold'],
        input=query, text=True, capture_output=True, check=True)
    return result.stdout.strip().rstrip(';') + ';'


def run_spark(sql, tmp):
    common = ['--master', 'local[1]', '--conf', 'spark.sql.ansi.enabled=true',
              '--conf', 'spark.sql.session.timeZone=UTC', '-S', '-f']
    image = os.environ.get('SPARK_DOCKER_IMAGE')
    if image:
        return subprocess.run(
            ['docker', 'run', '--rm', '-v', f'{tmp}:/work', '-w', '/work', image,
             '/opt/spark/bin/spark-sql', *common, f'/work/{sql.name}'],
            text=True, capture_output=True)
    return subprocess.run(
        [os.environ.get('SPARK_SQL', 'spark-sql'), *common, str(sql)],
        cwd=tmp, text=True, capture_output=True)


def main():
    mapping = (ROOT / 'examples/mapping.sexp').read_text().strip()
    request = f'(map (query "RETURN 1 AS x") (mapping {mapping}) (dialect "sparksql"))'
    cli = subprocess.run([str(ROOT / '.lake/build/bin/cypher-lean'), '--compile-request'],
                         input=request, text=True, capture_output=True)
    if cli.returncode or '`_top`' not in cli.stdout:
        raise SystemExit(f'Spark compile-request CLI failed: {cli.stderr}')
    statements = [compile_sql(query) for query, _ in CASES]
    with tempfile.TemporaryDirectory(prefix='cypher-spark-') as tmp:
        sql = Path(tmp) / 'smoke.sql'
        sql.write_text('\n'.join(statements))
        result = run_spark(sql, tmp)
        actual = result.stdout.strip().splitlines()
        expected = [row for _, value in CASES for row in value.splitlines()]
        if result.returncode or actual != expected:
            print(result.stderr)
            for expected_row, actual_row in zip(expected, actual):
                if actual_row != expected_row:
                    print(f' expected: {expected_row!r}\n actual:   {actual_row!r}')
            raise SystemExit(f'Spark smoke failed: {len(actual)}/{len(expected)} result rows')
        for query, code in [
            ('UNWIND [0] AS x RETURN 1 / x AS y', 'DivisionByZero'),
            ('UNWIND [2023] AS y RETURN date({year: y, month: 2, day: 29}) AS d', 'InvalidArgumentValue'),
        ]:
            sql.write_text(compile_sql(query))
            failed = run_spark(sql, tmp)
            if f'CypherError:{code}' not in failed.stderr:
                raise SystemExit(f'Expected {code} for {query}\n{failed.stderr}')
    print(f'Spark native smoke: {len(CASES)} value cases and 2 error cases passed')


if __name__ == '__main__':
    main()
