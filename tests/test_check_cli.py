"""Exercise the same subprocess and JSON interface used by external callers."""

import io
import json
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from lab.check import main
from lab.market import ROOT

VALUE = dict(kind="value", types=[1, 2], payment="free")


def invoke(text, *args, success=True):
    process = subprocess.run(
        [sys.executable, "-m", "lab.check", *args], cwd=ROOT, input=text, capture_output=True, text=True
    )
    if process.stderr or (process.returncode == 0) != success:
        raise AssertionError((process.returncode, process.stderr, process.stdout))
    return json.loads(process.stdout)


class CheckCLI(unittest.TestCase):
    def grade(self, spec):
        result = invoke(json.dumps(spec))
        self.assertTrue(result["ok"])
        return result

    def test_free_and_second_price(self):
        free = self.grade(VALUE)
        self.assertEqual(free["verdicts"], dict(truthful="fail", participates="pass", efficient="pass"))
        self.assertEqual((free["failing_cases"], free["total_cases"]), (4, 8))
        self.assertEqual(free["exploit"], dict(agent=0, truth=0, profile=[0, 0], report=1, gain="1/2"))
        self.assertTrue(free["repairable"])
        self.assertEqual(free["min_regret"], "0")
        self.assertIsNone(free["cycle"])
        self.assertEqual(free["repair_sample"][0], dict(profile=[0, 0], charges=["1/2", "1/2"]))
        second = self.grade(dict(VALUE, payment="second"))
        self.assertEqual(set(second["verdicts"].values()), {"pass"})
        self.assertIsNone(second["exploit"])
        self.assertEqual(second["failing_cases"], 0)

    def test_forecast(self):
        spec = dict(kind="forecast", types=["20%", "60%", "80%"], payment="linear")
        linear = self.grade(spec)
        self.assertEqual(linear["verdicts"]["truthful"], "fail")
        self.assertEqual(linear["exploit"]["gain"], "1/25")
        brier = self.grade(dict(spec, payment="brier"))
        self.assertEqual(set(brier["verdicts"].values()), {"pass"})
        self.assertIsNone(brier["exploit"])

    def test_auditor_table(self):
        # The auditor values a correct decision at 1. A reward of 2 for approval
        # induces approval even on a bad file. A flat reward restores honesty.
        table = """agents auditor
types bad good
outcomes reject approve
value auditor bad 1 0
value auditor good 0 1
rule bad reject 0
rule good approve -2
"""
        coupled = self.grade(dict(kind="table", table=table))
        self.assertEqual(coupled["verdicts"]["truthful"], "fail")
        self.assertEqual(coupled["exploit"]["gain"], "1")
        flat = self.grade(dict(kind="table", table=table.replace("reject 0", "reject -2")))
        self.assertEqual(set(flat["verdicts"].values()), {"pass"})

    def test_negative_cycle(self):
        result = self.grade(dict(VALUE, allocation="lowest"))
        self.assertEqual(result["verdicts"]["efficient"], "fail")
        self.assertFalse(result["repairable"])
        self.assertEqual(result["cycle"]["cost"], "-1/2")
        self.assertEqual(result["min_regret"], "1/4")

    def test_noise(self):
        result = self.grade(dict(VALUE, error="0.5"))
        self.assertEqual(set(result["verdicts"].values()), {"unresolved"})
        bounds = result["bounds"]
        self.assertEqual(bounds["error"], "1/2")
        self.assertEqual((bounds["lie"]["low"], bounds["lie"]["high"]), ("-1/2", "3/2"))
        self.assertEqual(result["failing_cases"], 4)
        self.assertEqual(self.grade(result["spec"]), result)

    def test_exact_decimal_input(self):
        result = invoke('{"kind":"value","payment":"free","types":[1,1.00000000000000001]}')
        self.assertEqual(result["spec"]["types"][1], "100000000000000001/100000000000000000")

    def test_file_and_participation(self):
        spec = dict(kind="cost", types=[1], payment="free", count=1)
        with TemporaryDirectory() as folder:
            path = Path(folder) / "spec.json"
            path.write_text(json.dumps(spec))
            result = invoke("", "--file", path)
        self.assertEqual(result, self.grade(spec))
        self.assertEqual(result["verdicts"], dict(truthful="pass", participates="fail", efficient="pass"))

    def test_information_scope(self):
        hidden = self.grade(dict(kind="value", payment="shifted", info="hidden"))
        self.assertIsNone(hidden["exploit"])
        self.assertEqual(hidden["verdicts"]["truthful"], "pass")
        signal = self.grade(dict(hidden["spec"], info="signal", accuracy="75%"))
        self.assertEqual(signal["exploit"]["gain"], "1/8")
        self.assertIn("clue", signal["exploit"])
        self.assertNotIn("profile", signal["exploit"])

    def test_bad_input(self):
        cases = [
            ("{", []),
            ("[]", []),
            ("{}", []),
            ('{"kind":"table"}', []),
            ("", ["--file"]),
            ("", ["--file", "missing-spec.json"]),
        ]
        for text, args in cases:
            with self.subTest(text=text, args=args):
                result = invoke(text, *args, success=False)
                self.assertFalse(result["ok"])
                self.assertTrue(result["error"])

    def test_missing_checker(self):
        with (
            patch("lab.check.CHECKER", ROOT / "missing-checker"),
            patch.object(sys, "argv", ["lab.check"]),
            patch.object(sys, "stdin", io.StringIO(json.dumps(VALUE))),
            patch.object(sys, "stdout", io.StringIO()) as output,
        ):
            self.assertNotEqual(main(), 0)
        result = json.loads(output.getvalue())
        self.assertFalse(result["ok"])
        self.assertIn("lake build checkIC", result["error"])
