#!/usr/bin/env python3
"""Execute representative Lean-rendered SQLite SQL and register its helper contract.

Requires Python's stdlib and SQLite >= 3.44 with JSON1. See SQLITE_NATIVE.md.
"""
import json
import math
import random
import re
import sqlite3
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NS = 1_000_000_000
DAY_NS = 86_400 * NS
ZONES = [
    "America/New_York", "Australia/Eucla", "Etc/GMT", "Etc/UTC",
    "Europe/London", "Europe/Stockholm", "GMT", "Pacific/Honolulu", "UTC", "Z",
]


def dump(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


def tdiv(a, b):
    return abs(a) // abs(b) * (-1 if (a < 0) != (b < 0) else 1)


def tmod(a, b):
    return a - tdiv(a, b) * b


def civil_days(year, month, day):
    y = year - (month <= 2)
    era = y // 400
    yoe = y - era * 400
    mp = month + (-3 if month > 2 else 9)
    doy = (153 * mp + 2) // 5 + day - 1
    doe = yoe * 365 + yoe // 4 - yoe // 100 + doy
    return era * 146097 + doe - 719468


def civil_from_days(days):
    z = days + 719468
    era = z // 146097
    doe = z - era * 146097
    yoe = (doe - doe // 1460 + doe // 36524 - doe // 146096) // 365
    y = yoe + era * 400
    doy = doe - (365 * yoe + yoe // 4 - yoe // 100)
    mp = (5 * doy + 2) // 153
    day = doy - (153 * mp + 2) // 5 + 1
    month = mp + (3 if mp < 10 else -9)
    year = y + (month <= 2)
    return year, month, day


def format_year(year):
    if year < 0:
        return "-" + str(-year).zfill(4)
    if year > 9999:
        return "+" + str(year)
    return str(year).zfill(4)


def format_date(year, month, day):
    return f"{format_year(year)}-{month:02d}-{day:02d}"


def parse_date(value):
    m = re.fullmatch(r"([+-]?\d{4,})-(\d{2})-(\d{2})", value)
    if not m:
        raise ValueError("invalid ISO date")
    y, mo, d = map(int, m.groups())
    if not 1 <= mo <= 12:
        raise ValueError("invalid month")
    leap = y % 4 == 0 and (y % 100 != 0 or y % 400 == 0)
    lengths = [31, 29 if leap else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    if not 1 <= d <= lengths[mo - 1]:
        raise ValueError("invalid day")
    return y, mo, d


def iso_fields(year, month, day):
    days = civil_days(year, month, day)
    weekday = (days + 3) % 7 + 1

    def week1(y):
        jan4 = civil_days(y, 1, 4)
        return jan4 - ((jan4 + 3) % 7)

    start = week1(year)
    if days < start:
        week_year = year - 1
        start = week1(week_year)
    elif days >= week1(year + 1):
        week_year = year + 1
        start = week1(week_year)
    else:
        week_year = year
    week = (days - start) // 7 + 1
    ordinal = days - civil_days(year, 1, 1) + 1
    quarter = (month - 1) // 3 + 1
    day_quarter = days - civil_days(year, ((quarter - 1) * 3 + 1), 1) + 1
    return {
        "YEAR": year, "MONTH": month, "DAY": day, "QUARTER": quarter,
        "DOY": ordinal, "WEEK": week, "ISOYEAR": week_year,
        "ISODOW": weekday, "EPOCHDAYS": days, "DAYOFQUARTER": day_quarter,
    }


def format_local_time(nanos):
    nanos %= DAY_NS
    total_seconds, nano = divmod(nanos, NS)
    hour, rem = divmod(total_seconds, 3600)
    minute, second = divmod(rem, 60)
    base = f"{hour:02d}:{minute:02d}"
    if second == 0 and nano == 0:
        return base
    base += f":{second:02d}"
    if nano:
        base += "." + f"{nano:09d}".rstrip("0")
    return base


def format_offset(offset):
    if offset == 0:
        return "Z"
    sign = "-" if offset < 0 else "+"
    offset = abs(offset)
    hour, rem = divmod(offset, 3600)
    minute, second = divmod(rem, 60)
    suffix = f"{hour:02d}:{minute:02d}"
    return sign + suffix + (f":{second:02d}" if second else "")


def format_duration(values):
    months, days, seconds, nanos = map(int, values)
    years, months = tdiv(months, 12), tmod(months, 12)
    total_nanos = seconds * NS + nanos
    sec, nano = tdiv(total_nanos, NS), tmod(total_nanos, NS)
    hours, rem = tdiv(sec, 3600), tmod(sec, 3600)
    minutes, seconds = tdiv(rem, 60), tmod(rem, 60)
    parts = (f"{years}Y" if years else "") + (f"{months}M" if months else "") + (f"{days}D" if days else "")
    time = (f"{hours}H" if hours else "") + (f"{minutes}M" if minutes else "")
    if seconds or nano:
        if nano:
            frac = f"{abs(nano):09d}".rstrip("0")
            sign = "-" if total_nanos < 0 else ""
            time += f"{sign}{abs(seconds)}.{frac}S"
        else:
            time += f"{seconds}S"
    if time:
        parts += "T" + time
    return "P" + (parts or "T0S")


def json_array(value):
    return json.loads(value) if isinstance(value, str) else value


def register_helpers(db):
    """Register exact cypher_* SQL helper names emitted by the SQLite dialect."""

    def register(name, arity, fn):
        def call(*args):
            if any(value is None for value in args):
                return None
            try:
                return fn(*args)
            except Exception as exc:
                raise ValueError(str(exc)) from exc
        db.create_function(name, arity, call)

    def list_at(value, index):
        values = json_array(value)
        index = int(index)
        pos = index - 1 if index > 0 else len(values) + index
        if not 0 <= pos < len(values):
            return None
        item = values[pos]
        return dump(item) if isinstance(item, (list, dict)) else item

    def list_slice(value, start, count):
        values = json_array(value)
        start, count = int(start), max(0, int(count))
        begin = start - 1 if start > 0 else max(0, len(values) + start)
        return dump(values[begin:begin + count])

    def list_distinct(value):
        values = json_array(value)
        out, seen = [], set()
        for item in values:
            marker = dump(item)
            if marker not in seen:
                seen.add(marker)
                out.append(item)
        return dump(out)

    def list_join(value, separator):
        def text(item):
            if isinstance(item, bool):
                return "true" if item else "false"
            if item is None:
                return "null"
            return str(item)
        return separator.join(text(item) for item in json_array(value))

    def cypher_range(start, end, step):
        start, end, step = int(start), int(end), int(step)
        if step == 0:
            raise ValueError("CypherError:NumberOutOfRange")
        stop = end + (1 if step > 0 else -1)
        return dump(list(range(start, stop, step)))

    def to_integer(value):
        try:
            value = value.strip()
            if re.fullmatch(r"[+-]?\d+", value):
                n = int(value)
            elif re.fullmatch(r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?", value):
                n = math.trunc(float(value))
            else:
                return None
            return n if -(2**63) <= n < 2**63 else None
        except (ValueError, OverflowError):
            return None

    register("cypher_list_at", 2, list_at)
    register("cypher_list_concat", 2, lambda a, b: dump(json_array(a) + json_array(b)))
    register("cypher_list_slice", 3, list_slice)
    register("cypher_list_join", 2, list_join)
    register("cypher_list_reverse", 1, lambda a: dump(json_array(a)[::-1]))
    register("cypher_list_distinct", 1, list_distinct)
    register("cypher_range", 3, cypher_range)
    register("cypher_split", 2, lambda text, sep: dump(list(text) if sep == "" else text.split(sep)))
    register("cypher_regex", 2, lambda text, pattern: int(re.search(pattern, text) is not None))
    register("cypher_to_integer", 1, to_integer)
    register("cypher_reverse", 1, lambda text: text[::-1])
    register("cypher_fail", 1, lambda message: (_ for _ in ()).throw(ValueError(message)))
    register("cypher_floor", 1, math.floor)
    register("cypher_trunc", 1, math.trunc)
    register("cypher_math_power", 2, math.pow)
    register("cypher_math_atan2", 2, math.atan2)
    register("cypher_pi", 0, lambda: math.pi)
    register("cypher_random", 0, random.random)

    unary_math = {
        "sign": lambda x: (x > 0) - (x < 0), "ceil": math.ceil, "sqrt": math.sqrt,
        "exp": math.exp, "log": math.log, "log10": math.log10, "sin": math.sin,
        "cos": math.cos, "tan": math.tan, "asin": math.asin, "acos": math.acos,
        "atan": math.atan, "degrees": math.degrees, "radians": math.radians,
    }
    for name, fn in unary_math.items():
        register("cypher_math_" + name, 1, fn)

    register("cypher_epoch_date", 1, lambda days: format_date(*civil_from_days(int(days))))
    register("cypher_epoch_days", 1, lambda date: civil_days(*parse_date(date)))

    def date_part(part, date):
        key = part.upper()
        if key not in iso_fields(*parse_date(date)):
            raise ValueError("unknown date part " + part)
        return iso_fields(*parse_date(date))[key]

    register("cypher_date_part", 2, date_part)
    register("cypher_format_time", 1, format_local_time)
    register("cypher_format_zoned_time", 1, lambda value: (
        format_local_time(int(json_array(value)[0])) + format_offset(int(json_array(value)[1]))))

    def format_datetime(value):
        days, nanos, offset, zone = json_array(value)
        y, mo, day = civil_from_days(int(days))
        text = format_date(y, mo, day) + "T" + format_local_time(int(nanos)) + format_offset(int(offset))
        if int(zone):
            text += "[" + ZONES[int(zone) - 1] + "]"
        return text

    register("cypher_format_datetime", 1, format_datetime)
    register("cypher_format_duration", 1, lambda value: format_duration(json_array(value)))

    def timestamp_nanos(timestamp):
        match = re.search(r"[T ](\d{2}):(\d{2}):(\d{2})(?:\.(\d+))?", timestamp)
        if not match:
            raise ValueError("timestamp has no local time")
        hour, minute, second = map(int, match.groups()[:3])
        fraction = (match.group(4) or "")[:9].ljust(9, "0")
        return ((hour * 60 + minute) * 60 + second) * NS + int(fraction or "0")

    register("cypher_timestamp_nanos", 1, timestamp_nanos)

    db.create_collation("CYPHER_ORD", lambda a, b: (json.loads(a) > json.loads(b)) - (json.loads(a) < json.loads(b)))


def compile_sql(query, fold=False, mapping="examples/mapping.sexp"):
    args = [str(ROOT / ".lake/build/bin/cypher-lean"), str(ROOT / mapping),
            "--emit", "sql", "--dialect", "sqlite"]
    if not fold:
        args.append("--no-fold")
    return subprocess.check_output(args, input=query, text=True)


def main():
    if sqlite3.sqlite_version_info < (3, 44, 0):
        raise SystemExit(f"SQLite 3.44+ required, found {sqlite3.sqlite_version}")
    db = sqlite3.connect(":memory:")
    register_helpers(db)
    cases = [
        ("RETURN 42 AS x", [(42,)]),
        ("RETURN [1,2,3] AS x", [("[1,2,3]",)]),
        ("RETURN [[1,2],[3]] AS x", [("[[1,2],[3]]",)]),
        ("RETURN [true,false,null] AS x", [("[true,false,null]",)]),
        ("RETURN {a: [1,2], b: 'x'} AS x", [(('{"a":[1,2],"b":"x"}'),)]),
        ("UNWIND range(1,12) AS x RETURN x", [(i,) for i in range(1, 13)]),
        ("UNWIND [3,1,2] AS x RETURN x ORDER BY x SKIP 1", [(2,), (3,)]),
        ("RETURN [x IN [1,2,3] WHERE x > 1 | x * 2] AS x", [("[4,6]",)]),
        ("RETURN [1,2] + [3] AS x", [("[1,2,3]",)]),
        ("RETURN [1,2] + 3 AS x", [("[1,2,3]",)]),
        ("RETURN [1,2,3][-1] AS x", [(3,)]),
        ("RETURN [1,2,3][1..3] AS x", [("[2,3]",)]),
        ("RETURN 2 IN [1,null,2] AS x, 3 IN [1,null,2] AS y", [(1, None)]),
        ("RETURN reverse([1,2]) AS x, split('a,b', ',') AS y", [("[2,1]", '["a","b"]')]),
        ("RETURN reverse('abc') AS x, 'abc' STARTS WITH 'a' AS y, 'abc' CONTAINS 'b' AS z", [("cba", 1, 1)]),
        ("UNWIND [3,1,3,2] AS x RETURN collect(x) AS xs", [("[3,1,3,2]",)]),
        ("UNWIND [3,1,3,2] AS x RETURN collect(DISTINCT x) AS xs", [("[3,1,2]",)]),
        ("RETURN toInteger('bad') AS x, toInteger('12') AS y, toInteger('1.9') AS z", [(None, 12, 1)]),
        ("RETURN 2 ^ 3 AS x, round(1.5) AS y, toString(1.23) AS s", [(8.0, 2.0, "1.23")]),
        ("RETURN pi() AS p, e() AS e, atan2(1,1) AS a", [(math.pi, math.e, math.atan2(1, 1))]),
        ("RETURN 1 AS x UNION ALL RETURN 2 AS x", [(1,), (2,)]),
        ("RETURN date('2024-02-29') AS x", [("2024-02-29",)]),
        ("RETURN date({year: 2024, month: 2, day: 29}) AS x", [("2024-02-29",)]),
        ("RETURN date({year: 2023, month: 2, day: 28}).dayOfWeek AS x", [(2,)]),
        ("RETURN localtime({hour: 12, minute: 30, second: 5, nanosecond: 123000000}).nanosecond AS x", [(123000000,)]),
        ("RETURN tostring(localtime({hour: 12, minute: 30, second: 5, nanosecond: 123000000})) AS x", [("12:30:05.123",)]),
        ("RETURN tostring(localdatetime({year: 2024, month: 2, day: 29, hour: 12, minute: 30})) AS x", [("2024-02-29T12:30",)]),
        ("RETURN date.truncate('month', date('2024-02-29')) AS x", [("2024-02-01",)]),
        ("RETURN date('+10000-01-01') > date('9999-12-31') AS x", [(1,)]),
        ("UNWIND [date('+10000-01-01'), date('9999-12-31')] AS d RETURN min(d) AS d", [("9999-12-31",)]),
    ]
    for query, expected in cases:
        sql = compile_sql(query)
        try:
            actual = db.execute(sql).fetchall()
            assert actual == expected, (query, actual, expected)
        except Exception:
            print(query, sql, sep="\n")
            raise

    folded_temporals = [
        ("RETURN datetime('2024-02-29T12:30:05.123456789Z') AS x",
         [("{\"$datetime\":\"2024-02-29T12:30:05.123456789Z\"}",)]),
        ("RETURN time('12:00:00.123+01:00') AS x",
         [("{\"$time\":\"12:00:00.123+01:00\"}",)]),
        ("RETURN datetime('2024-07-01T12:00:00+01:00[Europe/London]') AS x",
         [("{\"$datetime\":\"2024-07-01T12:00+01:00[Europe/London]\"}",)]),
        ("RETURN duration('P1Y2M3DT4H5M6.123S') AS x",
         [("{\"$duration\":\"P1Y2M3DT4H5M6.123S\"}",)]),
    ]
    for query, expected in folded_temporals:
        sql = compile_sql(query, fold=True)
        actual = db.execute(sql).fetchall()
        assert actual == expected, (query, actual, expected)

    db.executescript("""
        CREATE TABLE events(id INTEGER NOT NULL, at TEXT);
        INSERT INTO events VALUES (1, '2015-07-21T20:40:32.142000007'), (2, NULL),
                                  (3, '1969-12-31 23:59:59.000000001');
        CREATE TABLE people(tenant INTEGER NOT NULL, id INTEGER NOT NULL, display_name TEXT);
        CREATE TABLE follows(id INTEGER NOT NULL, tenant INTEGER NOT NULL, src INTEGER NOT NULL, dst INTEGER);
        INSERT INTO people VALUES (1, 1, 'a'), (1, 2, 'b'), (1, 3, 'c'), (1, 4, 'd');
        INSERT INTO follows VALUES (1, 1, 1, 2), (2, 1, 2, 3), (3, 1, 3, 1), (4, 1, 3, 4);
    """)
    timestamps = "MATCH (e:Event) RETURN e.id AS id, e.at.year AS year, e.at.nanosecond AS ns, toString(e.at) AS stamp ORDER BY id"
    timestamp_sql = compile_sql(timestamps, mapping="tests/fixtures/sqlite-time.sexp")
    assert db.execute(timestamp_sql).fetchall() == [
        (1, 2015, 142000007, "2015-07-21T20:40:32.142000007"),
        (2, None, None, None),
        (3, 1969, 1, "1969-12-31T23:59:59.000000001"),
    ]

    reach = "MATCH (a:Person) WHERE EXISTS { MATCH (a)-[:FOLLOWS*]->(b:Person) WHERE b.id = 4 } RETURN a.id AS id ORDER BY id"
    reach_sql = compile_sql(reach, mapping="tests/fixtures/trails.sexp")
    assert "WITH RECURSIVE \"__reach\"" in reach_sql
    assert db.execute(reach_sql).fetchall() == [(1,), (2,), (3,)]
    trail = subprocess.run(
        [str(ROOT / ".lake/build/bin/cypher-lean"), str(ROOT / "tests/fixtures/trails.sexp"),
         "--emit", "sql", "--dialect", "sqlite", "--no-fold"],
        input="MATCH path = (a:Person)-[:FOLLOWS*0..2]->(b:Person) RETURN nodes(path) AS path",
        text=True, capture_output=True,
    )
    assert trail.returncode != 0 and "unsupported in SQLite:" in trail.stderr

    invalid = compile_sql("RETURN date({year: 2023, month: 2, day: 30}) AS x")
    try:
        db.execute(invalid).fetchall()
        raise AssertionError("invalid date unexpectedly succeeded")
    except sqlite3.OperationalError:
        pass
    print(f"Passed {len(cases) + 7} SQLite execution tests (SQLite {sqlite3.sqlite_version})")


if __name__ == "__main__":
    main()
