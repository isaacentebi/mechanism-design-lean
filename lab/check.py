"""Check one Incentive Lab specification and emit one JSON verdict."""

import argparse
import json
import sys
from pathlib import Path

from .grade import CHECKER, grade


class Parser(argparse.ArgumentParser):
    def error(self, message):
        raise ValueError(message)


def verdict(bound):
    if bound is None:
        return "pass"  # No alternative report or outcome exists.
    return "unresolved" if bound["verdict"] == "uncertain" else bound["verdict"]


def check(spec):
    if not isinstance(spec, dict):
        raise ValueError("Expected a JSON object describing a mechanism.")
    if not CHECKER.is_file():
        raise RuntimeError("Missing Lean checker. Run lake build checkIC first.")
    result = grade(spec, error=spec.get("error"))
    bounds, scope, raw = result["bounds"], result["scope"], result["raw"]
    normalized = result["spec"]
    if "error" in spec:
        normalized = dict(normalized, error=bounds["error"])
    exploit = None
    if scope["lie"] is not None:
        case = result["cases"][scope["lie"]]
        exploit = dict(agent=case["agent"], truth=case["truth"], report=case["best"], gain=case["gain"])
        if normalized["info"] == "seen":
            exploit["profile"] = case["states"][0][1]
        elif case["clue"] is not None:
            exploit["clue"] = case["clue"]
    return dict(
        ok=True,
        verdicts=dict(
            truthful=verdict(bounds["lie"]),
            participates=verdict(bounds["exit"]),
            efficient=verdict(bounds["efficiency"]),
        ),
        bounds=bounds,
        failing_cases=scope["failing"],
        total_cases=len(result["cases"]),
        exploit=exploit,
        cycle=raw["cycle"],
        min_regret=raw["limit"],
        repairable=raw["cycle"] is None,
        repair_sample=raw["repair"][:3],
        spec=normalized,
    )


def main():
    parser = Parser(description=__doc__)
    parser.add_argument("--file", type=Path, help="Read JSON from this file instead of stdin.")
    try:
        path = parser.parse_args().file
        data = path.read_text(encoding="utf-8") if path else sys.stdin.read()
        # Keep all decimal digits until the market compiler converts them to fractions.
        result = check(json.loads(data, parse_float=str))
    except (ValueError, TypeError, KeyError, AttributeError, OSError, RuntimeError, OverflowError) as err:
        result = dict(ok=False, error=str(err))
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
