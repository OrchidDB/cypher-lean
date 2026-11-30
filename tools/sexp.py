"""Encode and decode the cypher-lean wire format.

Run this file with JSON on stdin to convert a mapping or request.
"""

import json
import re
import sys


_BARE_KEY = re.compile(r"[A-Za-z0-9_$-]+")
_NUMBER = re.compile(r"-?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?")
_TOKEN = re.compile(r'\s*("(?:[^"\\]|\\.)*"|[()]|[^\s()"]+)')


def _key(name):
    return name if _BARE_KEY.fullmatch(name) else json.dumps(name, ensure_ascii=False)


def dumps(value):
    if isinstance(value, dict):
        fields = "".join(f" ({_key(k)} {dumps(v)})" for k, v in value.items())
        return "(map" + fields + ")"
    if isinstance(value, list):
        return "(list" + "".join(" " + dumps(v) for v in value) + ")"
    return json.dumps(value, ensure_ascii=False, allow_nan=False)


def loads(text):
    def tokens():
        offset = 0
        while offset < len(text):
            match = _TOKEN.match(text, offset)
            if match is None:
                if text[offset:].isspace():
                    return
                raise ValueError(f"invalid S-expression at character {offset + 1}")
            offset = match.end()
            yield match[1]

    stream = iter(tokens())

    def take():
        token = next(stream, None)
        if token is None:
            raise ValueError("unexpected end of S-expression")
        return token

    def read(token):
        if token != "(":
            if token.startswith('"') or token in ("true", "false", "null"):
                return json.loads(token)
            if _NUMBER.fullmatch(token):
                return float(token) if any(c in token for c in ".eE") else int(token)
            raise ValueError(f"invalid S-expression atom {token!r}")
        kind = take()
        if kind == "list":
            values = []
            while (item := take()) != ")":
                values.append(read(item))
            return values
        if kind == "map":
            fields = {}
            while (item := take()) != ")":
                if item != "(":
                    raise ValueError("expected a map entry")
                key = take()
                if key.startswith('"'):
                    key = json.loads(key)
                elif not _BARE_KEY.fullmatch(key):
                    raise ValueError("expected a map key")
                if key in fields:
                    raise ValueError(f"duplicate map key {key}")
                fields[key] = read(take())
                if take() != ")":
                    raise ValueError("expected the end of a map entry")
            return fields
        raise ValueError("expected 'map' or 'list'")

    result = read(take())
    if next(stream, None) is not None:
        raise ValueError("unexpected trailing input")
    return result


if __name__ == "__main__":
    print(dumps(json.load(sys.stdin)))
