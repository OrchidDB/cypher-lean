#!/usr/bin/env python3
"""Compare the OrchidDB Lean/PostgreSQL probe with the pinned openCypher TCK."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import struct
import subprocess

from tck_spec import BINARY, CATALOG, judge, scenario


def parameter(value):
    if isinstance(value, list):
        return [parameter(item) for item in value]
    if isinstance(value, dict):
        if value.keys() == {"$bits"}:
            return struct.unpack("<d", int(value["$bits"]).to_bytes(8, "little"))[0]
        return {key: parameter(item) for key, item in value.items()}
    return value


def postgres_value(value, sql_type):
    if value is None:
        return value
    if sql_type.endswith("[]") and isinstance(value, list):
        return [postgres_value(item, sql_type[:-2]) for item in value]
    if sql_type in ("real", "double precision"):
        if value in ("NaN", "Infinity", "-Infinity"):
            return {"$float": value}
        return float(value)
    if sql_type in ("time without time zone", "time with time zone",
                    "timestamp without time zone", "timestamp with time zone"):
        match = re.fullmatch(r"(.*\d\d:\d\d):00([+-]\d\d(?::\d\d(?::\d\d)?)?)?", value)
        if match:
            value = match[1] + (match[2] or "")
        if sql_type in ("time with time zone", "timestamp with time zone"):
            if re.search(r"[+-]\d\d$", value):
                value += ":00"
            if value.endswith("+00:00"):
                value = value[:-6] + "Z"
    return value


def run_cases(command, cases):
    results = []
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as probe:
        for case_id, request, expected in cases:
            probe.stdin.write(json.dumps(request, allow_nan=False) + "\n")
            probe.stdin.flush()
            line = probe.stdout.readline()
            if not line:
                raise RuntimeError(f"OrchidDB probe stopped during {case_id}")
            reply = json.loads(line)
            stage = reply.get("stage", reply.get("validation", "fixture-error"))
            if stage == "executed":
                reply["rows"] = [[postgres_value(value, sql_type)
                                 for value, sql_type in zip(row, reply["types"], strict=True)]
                                 for row in reply["rows"]]
                status, detail = judge(reply, expected)
                if status != "pass" and expected["kind"] != "error":
                    status = "result-mismatch"
            elif expected["kind"] == "error" and any(key in reply for key in ("parse_error", "compile_error", "runtime_error")):
                status, detail = judge(reply, expected)
                if status == "pass" and "parse_error" in reply and expected["phase"] == "runtime":
                    status, detail = "error-phase", "parse error, expected a runtime error"
                if status == "pass" and expected["detail"] != "*" and (
                    "runtime_error" in reply or "parse_error" in reply
                ):
                    code = (reply.get("runtime_error_code") if "runtime_error" in reply
                            else reply.get("parse_error_code"))
                    if code != expected["detail"]:
                        status, detail = "wrong-error", f"{code!r} != {expected['detail']!r}"
            else:
                status = stage
                detail = reply.get("error", reply.get("panic"))
            result = {
                "id": case_id, "query": request["query"], "status": status,
                "stage": stage, "detail": detail, "sql": reply.get("sql"),
            }
            if expected["kind"] == "error":
                result["expected_error"] = {
                    "phase": expected["phase"], "code": expected["detail"],
                }
                result["error_code"] = reply.get("compile_error", reply.get(
                    "parse_error_code", reply.get("runtime_error_code")))
            results.append(result)
        probe.stdin.close()
        if probe.wait():
            raise RuntimeError("OrchidDB probe exited with an error")
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--probe", type=Path, required=True)
    parser.add_argument("--lean", type=Path, default=BINARY)
    parser.add_argument("--catalog", type=Path, default=CATALOG)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--filter", default="")
    parser.add_argument("--row-results-only", action="store_true", help="Use the historical benchmark scope")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    schemas = json.loads((args.catalog.parent / "cypher_sql_schemas.json").read_text())
    command = [str(args.probe.resolve()), "--lean", str(args.lean.resolve())]
    work, skipped = [], []
    for case in json.loads(args.catalog.read_text())["cases"]:
        if case["suite"] != "opencypher" or args.filter not in case["id"]:
            continue
        case_id = case["id"]
        built, skip = scenario(case)
        if skip:
            skipped.append({"id": case_id, "status": f"skip: {skip}"})
            continue
        message, expected = built
        if args.row_results_only and expected["kind"] == "error":
            skipped.append({"id": case_id, "status": "skip: expected error"})
            continue
        if args.row_results_only and message["procedures"]:
            skipped.append({"id": case_id, "status": "procedures unsupported"})
            continue
        request = {
            "query": message["query"], "setup": message["setup"],
            "parameters": parameter(message["params"]),
            "lean_procedures": parameter(message["procedures"]),
        }
        if case_id in schemas:
            request["schema"] = schemas[case_id]
        work.append((case_id, request, expected))
    work_chunks = [work[index::args.jobs] for index in range(args.jobs)]
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        groups = executor.map(lambda cases: run_cases(command, cases), work_chunks)
        results = sorted(skipped + [row for group in groups for row in group], key=lambda row: row["id"])
    counts = dict(sorted(Counter(row["status"] for row in results).items()))
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps({"counts": counts, "results": results}, indent=2) + "\n")
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    main()
