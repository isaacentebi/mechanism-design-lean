"""Trace from a plain-English reading to exact Lean checks and real recorded choices."""

import json
import subprocess
import sys
import unittest
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lab.grade import CHECKER, grade
from lab.market import ROOT, normalize
from lab.models import trial
from lab.reading import EXAMPLES, combine, reading
from lab.server import respond
from lab.study import MODELS, experiments


def example(name, **changes):
    result = reading(EXAMPLES[name][1])
    assert not result["questions"], result
    return dict(result["spec"], **changes)


class Rules(unittest.TestCase):
    def test_examples(self):
        for name, (lie, exit_, loss) in {
            "work": ("3", None, None),
            "capital": ("5", None, None),
            "auction": ("1/4", None, None),
            "forecast": ("1/25", None, "1/25"),
            "leader": (None, None, "2"),
            "wrong": ("4", None, "2"),
            "challenge": (None, None, "2"),
        }.items():
            with self.subTest(name=name):
                spec = example(name)
                g = grade(spec)
                self.assertEqual(len(g["rows"]), len(spec["types"]) ** spec["count"])
                self.assertEqual(tuple(d and d["gain"] for d in g["full"].values()), (lie, exit_, loss))
                self.assertEqual(grade(g["spec"]), g)
                self.assertEqual(grade(reading(g["table"])["spec"])["full"], g["full"])

    def test_complete_repricing(self):
        for name in ("work", "auction", "wrong", "leader", "capital", "forecast"):
            spec = example(name)
            g = grade(spec)
            h = grade(spec, True)
            self.assertEqual(h["original"], g["table"])
            self.assertEqual(g["full"]["improvement"], h["full"]["improvement"])
            self.assertIsNone(h["full"]["exit"])
            self.assertEqual([x["outcome"] for x in h["rows"]], [x["outcome"] for x in g["rows"]])
            self.assertEqual((h["full"]["lie"] or {"gain": "0"})["gain"], g["raw"]["limit"])
        self.assertEqual(grade(example("wrong"))["raw"]["limit"], "2")

    def test_sensitivity(self):
        auction = example("auction")
        small = grade(auction, error="0.05")
        self.assertEqual(small["bounds"]["lie"], dict(gain="1/4", low="3/20", high="7/20", verdict="fail"))
        at = grade(auction, error="1/8")["bounds"]
        self.assertEqual(at["lie"], dict(gain="1/4", low="0", high="1/2", verdict="uncertain"))
        self.assertEqual(Q(at["exit"]["high"]) - Q(at["exit"]["low"]), Q(1, 4))
        self.assertEqual(Q(at["efficiency"]["high"]) - Q(at["efficiency"]["low"]), 1)
        self.assertEqual(small["id"], grade(auction)["id"])
        self.assertIsNone(small["bounds"]["largest"])
        # The first welfare witness (costs 1,3) is smaller than the worst (1,5).
        self.assertEqual(grade(example("wrong"))["bounds"]["largest"]["gain"], "4")
        # A weakly optimal action is still safe if the worst gain just reaches zero.
        proper = grade(example("forecast", payment="brier"), error="1/50")["bounds"]
        self.assertEqual(proper["lie"]["high"], "0")
        self.assertEqual(proper["lie"]["verdict"], "pass")
        with self.assertRaises(ValueError):
            grade(auction, error="-1/5")

    def test_hidden_and_clue(self):
        s = example("auction", info="hidden")
        self.assertIsNone(grade(s)["scope"]["lie"])
        for acc, gain, total in [
            ("1/2", "0", "0"),
            ("75%", "1/8", "1/16"),
            ("1", "1/4", "1/8"),
            ("0", "1/4", "1/8"),
        ]:
            g = grade(dict(s, info="signal", accuracy=acc))
            self.assertEqual(max(Q(c["gain"]) for c in g["cases"]), Q(gain))
            self.assertEqual(g["scope"]["adaptive"], total)
        r = reading(
            "Vohra Example 13 with shifted bills. Low is 90% likely. They see the rival bid only after submitting their own."
        )
        self.assertFalse(r["questions"])
        g = grade(r["spec"])
        self.assertEqual(g["cases"][g["scope"]["lie"]]["gain"], "1/5")
        self.assertEqual(g["full"]["lie"]["gain"], "1/4")

    def test_many_opponents(self):
        g = grade(example("work", count=3, info="signal", prior=["1/5", "3/10", "1/2"], accuracy="3/4"))
        for c in g["cases"]:
            i, t, k = c["agent"], c["truth"], c["clue"]
            prior = list(map(Q, g["spec"]["prior"]))
            self.assertEqual(sum(Q(w) for w, _ in c["states"]), 1)
            for w, r in c["states"]:
                j, l = [j for j in range(3) if j != i]
                self.assertEqual(r[i], t)
                self.assertEqual(
                    Q(w) * Q(c["mass"]), prior[r[j]] * prior[r[l]] * (Q(3, 4) if r[j] == k else Q(1, 8))
                )

    def test_challenge_table_and_graph(self):
        # The checked file in Lean must be exactly the market from the live preset.
        self.assertEqual(
            normalize(example("challenge")).text(), (ROOT / "examples/challenge.txt").read_text()
        )
        edges = list(permutations(range(3), 2))
        for mask, h in product(range(64), range(3)):
            links = [(a, b) for k, (a, b) in enumerate(edges) if mask & (1 << k)]
            market = normalize(example("challenge", holder=h, edges=links))
            eligible = [h] + [i for i in range(3) if (i, h) in links]
            loss = 0
            for r, (a, bills) in market.rules.items():
                values = [[1, 3, 6][t] for t in r]
                winner = max(eligible, key=values.__getitem__)
                price = max((values[i] for i in eligible if i != winner), default=0)
                self.assertEqual(a, winner)
                self.assertEqual(bills, [price if i == winner else 0 for i in range(3)])
                loss = max(loss, max(values) - values[a])
            self.assertEqual(loss, 0 if len(eligible) == 3 else 5)

    def test_participation_is_relative(self):
        g = grade(example("work", payment="second", entry="1/2", outside=2))
        self.assertIsNone(g["scope"]["lie"])
        self.assertEqual(g["full"]["exit"]["gain"], "5/2")
        self.assertEqual(g["full"]["exit"]["after"], "2")
        self.assertTrue(g["cases"][g["scope"]["exit"]]["exitBeatsBest"])
        h = grade(g["spec"], True)
        self.assertTrue(all(Q(c["exitGain"]) <= 0 for c in h["cases"]))

    def test_exact_rewards(self):
        def reward(p, r):
            return 1 - p * (r - 1) ** 2 - (1 - p) * r**2

        grid = [Q(i, 10) for i in range(11)]
        rows = list(product(grid, repeat=3))
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "scores"
            path.write_text("\n".join(" ".join(map(str, row)) for row in rows))
            result = json.loads(subprocess.check_output([CHECKER, "--panel", path]))
            for text in ("0 1 11/10", "0 1", "0 1 -1/3"):
                path.write_text(text)
                bad = subprocess.run([CHECKER, "--panel", path], capture_output=True)
                self.assertNotEqual(bad.returncode, 0)
        self.assertEqual(len(result), len(rows))
        for (p, b, c), r in zip(rows, result, strict=True):

            def shared(x):
                return reward(p, (x + b + c) / 3)

            best = max(grid, key=shared)
            expected = dict(
                belief=p,
                best=best,
                before=(p + b + c) / 3,
                after=(best + b + c) / 3,
                gain=shared(best) - shared(p),
                loss=reward(p, p) - reward(p, best),
            )
            self.assertEqual(r, {k: str(v) for k, v in expected.items()})
        result = respond("/api/panel", dict(belief="60%", other1="2/5", other2=".5"))
        self.assertEqual((result["best"], result["gain"], result["loss"]), ("9/10", "1/100", "9/100"))
        with self.assertRaises(ValueError):
            respond("/api/panel", dict(belief="101%", other1="1", other2="0"))

    def test_proper_score(self):
        g = grade(example("forecast", payment="brier"))
        for c in g["cases"]:
            v = list(map(Q, g["spec"]["types"]))
            for j, o in enumerate(c["choices"]):
                self.assertEqual(Q(o["gain"]), -((v[c["truth"]] - v[j]) ** 2))
        self.assertIsNone(g["full"]["lie"])

    def test_nearly_equal_and_single_report(self):
        spec = dict(
            kind="table",
            table="""agents A
types a b c
outcomes A B C
value A a 1 999999999999999999/1000000000000000000 1
value A b 1 1 1
value A c 1 1 1
rule a A 0
rule b B 0
rule c C 0""",
        )
        c = grade(spec)["cases"][0]
        self.assertTrue(c["tied"])
        self.assertEqual(c["alternate"], 2)
        self.assertFalse(c["choices"][1]["best"])

        def one(v):
            return grade(
                dict(
                    kind="table", outside=v, table=f"agents A\ntypes a\noutcomes A\nvalue A a {v}\nrule a A 0"
                )
            )

        a, b = one(1), one(50)
        self.assertIsNone(a["cases"][0]["alternate"])
        self.assertIsNone(a["bounds"]["lie"])
        self.assertIsNone(a["bounds"]["efficiency"])
        self.assertEqual(a["id"], b["id"])
        self.assertNotEqual(a["scenario"], b["scenario"])
        g = grade(example("auction"))
        h = grade(reading(g["table"])["spec"])
        self.assertEqual(g["id"], h["id"])
        self.assertNotEqual(g["scenario"], h["scenario"])

    def test_unknowns_distinct_from_conflicts(self):
        proposal = combine(
            reading(EXAMPLES["work"][1]), dict(kind="value", entry="2", payment="free"), "test"
        )
        self.assertEqual(proposal["spec"]["kind"], "cost")
        self.assertEqual(proposal["spec"]["payment"], "own")
        self.assertEqual(proposal["conflicts"], dict(kind="value", payment="free"))
        self.assertEqual(proposal["suggested"], ["entry"])

    def test_incomplete_or_contradictory(self):
        for delta in [
            dict(count=0),
            dict(types=[]),
            dict(names=["a", "a"]),
            dict(accuracy="125%", info="signal"),
            dict(prior=[0, 0, 0]),
            dict(prior=[1, 0, 0], info="signal"),
            dict(holder=3),
            dict(edges=[[0, -1]]),
        ]:
            with self.assertRaises(ValueError):
                grade(example("challenge", **delta))


class Trials(unittest.TestCase):
    def test_transcripts_and_exact_scores(self):
        # Independent payoff vectors use paper-and-pencil units, with the last work entry for exit.
        schedules = {
            "low": [0, Q(1, 2), Q(1, 4)],
            "high": [0, 0, Q(1, 4)],
            "hidden": [0, Q(1, 4), Q(1, 4)],
            "repaired": [0, Q(1, 2), Q(1, 2)],
            "own": [0, 3, 2, 0],
            "second": [4, 4, 2, 0],
        }
        tests = {n: (g, j, seeds) for n, g, j, seeds in experiments()}
        for name, (result, j, seeds) in tests.items():
            payments = schedules[name]
            self.assertEqual([Q(o["payoff"]) for o in result["cases"][j]["choices"]], payments[:3])
        fingerprints = {}
        for filename, method in [("decisions", "menu"), ("rules", "rules")]:
            rows = [json.loads(line) for line in (ROOT / f"trials/{filename}.jsonl").read_text().splitlines()]
            expected = {
                (model, name, seed)
                for model in MODELS
                for name, (_, _, seeds) in tests.items()
                for seed in seeds
            }
            orders = Counter()
            for row in rows:
                model, name, seed = row["model"], row["condition"], row["seed"]
                expected.remove((model, name, seed))
                self.assertEqual(fingerprints.setdefault(model, row["digest"]), row["digest"])
                self.assertEqual(len(row["digest"]), 64)
                self.assertTrue(row["at"] and row["seconds"] > 0)
                g, j, _ = tests[name]
                # Replay the stored answer and compare the actual request as well as its scoring.
                answer = row["answer"]
                with patch("lab.models.generate", return_value={"answer": answer}) as call:
                    output = trial(g, j, seed, model, method)
                    call.assert_called_once_with(
                        model, row["prompt"], row["schema"], seed, row["temperature"]
                    )
                self.assertEqual(row["temperature"], 0.65)
                for k, v in output.items():
                    if k not in row:
                        if k != "scenario":
                            self.assertEqual(method, "menu")
                        self.assertIn(k, ("context", "briefing", "scenario"))
                    else:
                        self.assertEqual(row[k], v)
                orders[model, name, tuple(row["order"])] += 1
                u = schedules[name]
                choice = row["selected"]
                value = u[-1 if choice is None else choice]
                self.assertEqual(Q(row["earned"]), value)
                self.assertEqual(Q(row["gain"]), value - u[row["truth"]])
                self.assertEqual(Q(row["missed"]), max(u) - value)
                self.assertEqual(row["optimal"], value == max(u))
            self.assertFalse(expected)
            for model, name in product(MODELS, tests):
                work = len(schedules[name]) == 4
                for order in permutations([0, 1, 2, None] if work else [0, 1, 2]):
                    self.assertEqual(orders[model, name, order], 1 if work else 2)


if __name__ == "__main__":
    unittest.main()
