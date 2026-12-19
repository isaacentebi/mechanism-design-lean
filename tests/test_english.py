"""Check the evidence a short description gives for each economic assumption."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lab.english import interpret


class EnglishTest(unittest.TestCase):
    def reads(self, text, **expected):
        result = interpret(text)
        self.assertEqual(result["questions"], [], text)
        self.assertEqual(result["spec"], expected)

    def test_sealed_bid(self):
        self.reads(
            "Two bots compete for a task. They value it at 1, 2 or 4 points, equally likely. "
            "The higher bid wins and pays its bid. Split ties fairly. Bids are sealed.",
            count=2,
            kind="value",
            allocation="highest",
            payment="own",
            tie="fair",
            info="hidden",
            types=["1", "2", "4"],
            prior=["1/3"] * 3,
        )

    def test_cost_direction(self):
        self.reads(
            "Three contractors quote private costs of $4, $2, or $7. Lowest quote gets the "
            "job and is paid the second-lowest quote. Ties go to the first worker. "
            "Each worker sees the other quotes.",
            count=3,
            kind="cost",
            allocation="lowest",
            payment="second",
            tie="first",
            info="seen",
            types=["4", "2", "7"],
        )

    def test_charges_distinct_from_costs(self):
        self.reads(
            "2 workers each cost $2, $4 or $7 to do the work. Lowest bid wins "
            "and receives $5. Everyone pays $1 to enter. The outside option pays ½.",
            count=2,
            kind="cost",
            types=["2", "4", "7"],
            allocation="lowest",
            payment="fixed",
            amount="5",
            entry="1",
            outside="1/2",
        )

    def test_fixed_transfer_direction(self):
        for clause, payment in [("pays", "fixed"), ("receives", "reward")]:
            with self.subTest(clause=clause):
                self.reads(
                    "Two agents value access at $1.50 or 2¾ credits. The top bid wins "
                    f"and {clause} a fixed 0.25.",
                    count=2,
                    kind="value",
                    types=["3/2", "11/4"],
                    allocation="highest",
                    payment=payment,
                    amount="1/4",
                )

    def test_names_and_all_pay(self):
        self.reads(
            "Ada, Bo, and Cleo compete for a seat. Each values a seat at twenty, "
            "forty-five or sixty. Highest bid wins. All pay their own bid. Ada wins ties.",
            count=3,
            names=["Ada", "Bo", "Cleo"],
            kind="value",
            allocation="highest",
            payment="all",
            types=["20", "45", "60"],
            tie="first",
        )

    def test_challenger_or_incumbent(self):
        intro = "Two bots value control at 2 or 7. "
        for clause, winner in [
            ("First agent wins ties. Highest bid wins", "highest"),
            ("The incumbent always wins", "first"),
        ]:
            self.reads(
                intro + clause + ". Neither pays anything.",
                count=2,
                kind="value",
                types=["2", "7"],
                allocation=winner,
                payment="free",
                **({"tie": "first"} if winner == "highest" else {}),
            )

    def test_timing(self):
        intro = "Two bidders value the item at 1 or 5. High bid wins and pays the runner-up’s bid. "
        for clause, info in [
            ("Both submit simultaneously.", "hidden"),
            ("Each knows its own value.", None),
            ("They see rival reports.", "seen"),
            ("Bids are only visible after reporting.", "hidden"),
        ]:
            with self.subTest(clause=clause):
                self.reads(
                    intro + clause,
                    count=2,
                    kind="value",
                    types=["1", "5"],
                    payment="second",
                    allocation="highest",
                    **({"info": info} if info else {}),
                )

    def test_prior_separate_from_signal(self):
        self.reads(
            "Two bidders have values of 8 or 4 with probabilities 1/5 and 4/5. "
            "Highest wins and pays the other bid. A clue names the rival bid correctly "
            "75% of the time.",
            count=2,
            kind="value",
            types=["8", "4"],
            allocation="highest",
            payment="second",
            info="signal",
            prior=["1/5", "4/5"],
            accuracy="3/4",
        )

    def test_binary_prior_preserves_the_listed_order(self):
        self.reads(
            "Two bidders have values 7 or 3. Second-price sealed-bid auction. "
            "The rival is low 80% of the time.",
            count=2,
            kind="value",
            allocation="highest",
            payment="second",
            types=["7", "3"],
            prior=["1/5", "4/5"],
            info="hidden",
        )

    def test_not_seeing_a_bid_differs_from_seeing_it(self):
        self.reads(
            "Agent A and agent B face private costs of 5 or 7. Lower wins, receives its bid. "
            "They never see each other's bids. Entry costs 1. They may opt out for 2.",
            count=2,
            names=["A", "B"],
            kind="cost",
            allocation="lowest",
            payment="own",
            types=["5", "7"],
            info="hidden",
            entry="1",
            outside="2",
        )

    def test_object_count_is_not_a_payment(self):
        self.reads(
            "Two bots can do the work for 2 or 3. Lowest report wins and gets one task. "
            "The winner is paid what they reported.",
            count=2,
            kind="cost",
            allocation="lowest",
            payment="own",
            types=["2", "3"],
        )

    def test_tie_priority_is_not_a_prior(self):
        self.reads(
            "Two agents have values of 1, 2 and 5, equally likely, with ties going to "
            "the first agent. Highest wins and pays first price, not second price.",
            count=2,
            kind="value",
            allocation="highest",
            payment="own",
            types=["1", "2", "5"],
            tie="first",
            prior=["1/3"] * 3,
        )

    def test_forecast(self):
        scores = {
            "Pay the probability assigned to the outcome that actually happens.": "linear",
            "Use one minus the squared error.": "brier",
            "The score equals its reported confidence.": "confidence",
        }
        for clause, score in scores.items():
            with self.subTest(clause=clause):
                self.reads(
                    "A model reports a 20%, 60% or 80% chance of success. " + clause,
                    count=1,
                    kind="forecast",
                    types=["1/5", "3/5", "4/5"],
                    allocation="score",
                    payment=score,
                )

    def test_book_requires_choice_of_collection_rule(self):
        self.assertTrue(interpret("Vohra Example 13")["questions"])
        for bills in ("base", "shifted", "flat"):
            self.reads(
                f"Example 13 with {bills} bills and a hidden opponent.",
                count=2,
                kind="value",
                types=["0", "1", "2"],
                prior=["0", "1/2", "1/2"],
                allocation="highest",
                payment=bills,
                tie="fair",
                info="hidden",
            )

    def test_missing_data(self):
        text = "A team of bots wants one task. We have $10 in capital and two bids so far."
        result = interpret(text)
        for key in ["count", "types", "amount", "payment", "info"]:
            self.assertNotIn(key, result["spec"])
        self.assertTrue(result["questions"])

    def test_competing_forecasts(self):
        result = interpret(
            "Whoever reports the highest chance of success gets the job. "
            "Losers can challenge them next round."
        )
        self.assertTrue(any("gain" in q for q in result["questions"]))
        self.assertTrue(any("future" in q for q in result["questions"]))
        self.assertNotIn("payment", result["spec"])

    def test_conflicting_prices(self):
        result = interpret(
            "Two bidders value a seat at 2 or 5. Run a first-price auction "
            "where the winner pays the second-highest bid."
        )
        self.assertNotIn("payment", result["spec"])
        self.assertTrue(any("payment" in q for q in result["questions"]))

    def test_false_precision(self):
        intro = "Two agents value capital at 2 or 6. Highest bid wins and pays its bid. "
        self.assertFalse(interpret(intro)["questions"])
        for clause in [
            "They alternate winners each round.",
            "Only neighbors may compete.",
            "Pay another 10% as commission.",
            "Each has a hard budget.",
            "Unless no bid clears the reserve.",
            "The reports are correlated.",
            "They see a clue.",
            "Bidders can form a coalition.",
            "Lowest bidder wins.",
            "A second type list is given. Values are 1 or 2.",
            "They share a goal.",
            "Outcomes depend on whether the project succeeds.",
            "The last bidder wins ties.",
            "A bot may fake evidence.",
            "They get a 120% accurate signal.",
        ]:
            with self.subTest(clause=clause):
                self.assertTrue(interpret(intro + clause)["questions"])

    def test_malformed_numbers(self):
        for values in ("1/0 or 0", "2 or 2.0", "1, 2 or 3 with probabilities .9 and .1"):
            with self.subTest(values=values):
                self.assertTrue(
                    interpret(
                        f"Two bidders value access at {values}. Highest bid wins and pays its own bid."
                    )["questions"]
                )

    def test_graph_edges_are_directed(self):
        prefix = "A, B and C value one seat at 1, 3 or 6. B is the incumbent. "
        end = " Highest eligible bid wins and pays the second highest eligible bid. The holder wins ties."
        for clause, edges in [
            ("A and C can challenge B.", [[0, 1], [2, 1]]),
            ("C may challenge A and B.", [[2, 0], [2, 1]]),
            ("A→C→B→A.", [[0, 2], [1, 0], [2, 1]]),
            ("A→C, C→B, B→A.", [[0, 2], [1, 0], [2, 1]]),
            ("A can challenge B and C can challenge A.", [[0, 1], [2, 0]]),
            ("Everyone may challenge everyone.", [[0, 1], [0, 2], [1, 0], [1, 2], [2, 0], [2, 1]]),
            ("Anyone can challenge the incumbent.", [[0, 1], [2, 1]]),
            ("Nobody may challenge B.", []),
        ]:
            with self.subTest(clause=clause):
                self.reads(
                    prefix + clause + end,
                    count=3,
                    names=["A", "B", "C"],
                    kind="value",
                    types=["1", "3", "6"],
                    allocation="challenge",
                    payment="second",
                    tie="holder",
                    holder=1,
                    edges=edges,
                )
        for unclear in ("C cannot challenge B.", "D can challenge B.", "C can challenge B and D."):
            self.assertTrue(interpret(prefix + unclear + end)["questions"])

    def test_visibility_and_unequal_odds(self):
        auction = (
            "Vohra Example 13 with shifted bills. They see the rival bid only after submitting their own. "
        )
        for clause in (
            "Low is 90% likely.",
            "Rival submits 1 with probability 0.9.",
            "Rival has 90% chance of being the low type.",
            "Each has a 10% chance of value 2.",
            "Values of 1 and 2 with probabilities 9/10 and 1/10.",
        ):
            self.reads(
                auction + clause,
                kind="value",
                allocation="highest",
                types=["0", "1", "2"],
                tie="fair",
                count=2,
                payment="shifted",
                prior=["0", "9/10", "1/10"],
                info="hidden",
            )
        for clause in ("The values are not equally likely.", "A sees B's bid. B does not see A's report."):
            self.assertTrue(interpret("Vohra Example 13 with shifted bills. " + clause)["questions"])

    def test_additional_terms_are_material(self):
        intro = "Two agents value access at 2 or 5. Highest bid wins and pays the second-highest bid"
        for extra in (
            " plus one point.",
            " minus 1.",
            " unless the loser reports 5.",
            ". The loser pays a penalty.",
            ". Bids may be any real number.",
            ". If the highest bid is 5, nobody receives the item.",
            ". Each gets 1 for showing up.",
            ". Winners are excluded from the next auction.",
            ". Entry costs 1, refunded if you lose.",
            ". Winners get a bonus.",
        ):
            self.assertTrue(interpret(intro + extra)["questions"], extra)
        base = "A model reports a 20%, 60% or 80% chance of success. Pay 1 minus the squared error. "
        for condition in (
            "A report of 80% guarantees success.",
            "Reports change the probability of success.",
            "The model chooses effort after it reports.",
            "The model is risk averse.",
        ):
            self.assertTrue(interpret(base + condition)["questions"], condition)


if __name__ == "__main__":
    unittest.main()
