"""Translate a finite economic model into the same rational files that checkIC accepts."""

import re
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BOOK = ("base", "shifted", "flat")
SCORES = ("brier", "linear", "confidence")


def number(x):
    s = str(x).strip().replace("−", "-")
    try:
        return Q(s[:-1]) / 100 if s.endswith("%") else Q(s)
    except (ValueError, ZeroDivisionError):
        raise ValueError(f"Enter a number or a fraction instead of “{x}”.") from None


def items(x):
    if isinstance(x, str):
        return [s for s in re.split(r"[\s,;]+", x.strip()) if s]
    if not isinstance(x, (list, tuple)):
        raise ValueError("Give a list of possible reports.")
    return x


def digits(index):
    label = ""
    while index >= 0:
        label = chr(65 + index % 26) + label
        index = index // 26 - 1
    return label


def replace(r, i, s):
    return r[:i] + (s,) + r[i + 1 :]


def grid(m, n):
    return product(range(n), repeat=m)


def score(rule, p, r):
    # The outcome of the event is independent of the forecast.
    if rule == "brier":
        return 1 - p * (1 - r) ** 2 - (1 - p) * r**2
    if rule == "linear":
        return p * r + (1 - p) * (1 - r)
    return r


def information(spec, data):
    n, m = len(spec["types"]), spec["count"]
    info = "seen" if m == 1 else data.get("info", "seen")
    if info not in ("seen", "hidden", "signal"):
        raise ValueError("Choose whether the other reports are visible, hidden or signaled.")
    prior = data.get("prior")
    if not prior and spec["payment"] in BOOK:
        prior = ["0", "1/2", "1/2"]
    probs = [number(x) for x in items(prior)] if prior else [Q(1, n)] * n
    if len(probs) != n or any(v < 0 for v in probs) or sum(probs) != 1:
        raise ValueError("Give one nonnegative probability per type, adding to 1.")
    spec.update(info=info, prior=list(map(str, probs)))
    if info == "signal":
        if sum(p > 0 for p in probs) < 2:
            raise ValueError("An uncertain clue needs at least two possible rival types.")
        if "accuracy" not in data:
            raise ValueError("How often does the clue name the correct report for each rival type?")
        a = number(data["accuracy"])
        if not 0 <= a <= 1:
            raise ValueError("Use a clue accuracy between 0 and 1.")
        spec["accuracy"] = str(a)


def normalize(data):
    """Make every modeling choice explicit. The original prose stays outside this compiler."""
    kind = data.get("kind")
    if kind == "table":
        return from_table(data)
    if kind not in ("cost", "value", "forecast"):
        raise ValueError("Is the private number a value, a cost or a probability?")
    forecast = kind == "forecast"
    pay = data.get("payment")
    if not pay:
        raise ValueError("How are reports rewarded or charged?")
    is_book = pay in BOOK
    try:
        m = int(str(data.get("count", 1 if forecast else 2)))
    except ValueError:
        raise ValueError("Enter the number of participants as a whole number.") from None
    if m < 1:
        raise ValueError("A decision needs at least one participant.")
    types = [number(x) for x in items(data.get("types", ["0", "1", "2"] if is_book else []))]
    if not types or len(set(types)) != len(types):
        raise ValueError("List distinct possible values, costs or probabilities.")
    allocation = data.get("allocation", {"cost": "lowest", "value": "highest", "forecast": "score"}[kind])
    tie = data.get("tie", "fair")
    if forecast:
        if pay not in SCORES or allocation != "score" or m != 1:
            raise ValueError("Use one forecaster and choose a scoring rule for the event.")
        if any(not 0 <= t <= 1 for t in types):
            raise ValueError("Each probability must be between 0 and 1. You can also use percentages.")
    else:
        if pay not in ("own", "second", "free", "fixed", "reward", "all", *BOOK):
            raise ValueError("Choose how the winner pays or gets paid.")
        if allocation not in ("highest", "lowest", "first", "challenge") or tie not in (
            "fair",
            "first",
            "holder",
        ):
            raise ValueError("Choose a winner rule and a way to resolve ties.")
        if tie == "holder" and allocation != "challenge":
            raise ValueError("Only a challenge has a current holder.")
        if pay == "second" and (m < 2 or allocation == "first"):
            raise ValueError("A runner-up price needs a ranked contest with at least two people.")
    outside = number(data.get("outside", 0))
    fee = number(data.get("entry", 0))
    if is_book:
        if (kind, m, types, allocation, tie) != ("value", 2, [0, 1, 2], "highest", "fair"):
            raise ValueError(
                "The three book schedules use two bidders, bids 0, 1, 2, the highest positive bid and fair ties."
            )
        if fee or outside:
            raise ValueError(
                "Example 13 uses free entry and exit. Edit the charge table to change the example."
            )
    names = [str(x).strip() for x in data.get("names") or []]
    if not names:
        names = [digits(i) for i in range(m)]
    if (
        not isinstance(data.get("names", []), list)
        or len(names) != m
        or not all(names)
        or len(set(names)) != m
    ):
        raise ValueError("Give each participant a different name.")
    spec = dict(
        kind=kind,
        count=m,
        types=list(map(str, types)),
        names=names,
        allocation=allocation,
        tie=tie,
        payment=pay,
        entry=str(fee),
        outside=str(outside),
    )
    if allocation == "challenge":
        if kind != "value" or min(types) < 0:
            raise ValueError("A challenge uses private, nonnegative values for one seat.")
        if "holder" not in data or "edges" not in data:
            raise ValueError("Name the holder and the agents allowed to challenge each holder.")
        holder = int(data["holder"])
        edges = sorted({(int(i), int(j)) for i, j in data["edges"] if i != j})
        if not 0 <= holder < m or any(min(i, j) < 0 or max(i, j) >= m for i, j in edges):
            raise ValueError("Use the names of the current participants in the challenge graph.")
        if pay not in ("own", "second", "free", "fixed", "reward"):
            raise ValueError("Choose the payment for the winner of the seat.")
        spec.update(holder=holder, edges=[list(x) for x in edges], tie=data.get("tie", "holder"))
    if pay in ("fixed", "reward"):
        if data.get("amount") in (None, ""):
            raise ValueError("Enter the fixed amount for the winner.")
        spec["amount"] = str(number(data["amount"]))
    information(spec, data)
    return compile_market(spec)


@dataclass
class Market:
    spec: dict
    outcomes: list
    values: list  # [agent][type][outcome], before the bill and the outside option
    rules: dict  # profile -> (outcome index, expected bills)
    weights: list | None = None  # optional assignment probabilities for the outcome
    original: str | None = None

    @property
    def m(self):
        return self.spec["count"]

    @property
    def n(self):
        return len(self.spec["types"])

    @property
    def outside(self):
        return Q(self.spec["outside"])

    def text(self):
        """Tokens are internal IDs when the visible labels contain natural language."""
        if self.original is not None:
            return self.original
        agents = [digits(i) for i in range(self.m)]
        ts = self.spec["types"] if self.spec["kind"] != "table" else [f"t{j}" for j in range(self.n)]
        opts = [f"o{j}" for j in range(len(self.outcomes))]
        lines = ["agents " + " ".join(agents), "types " + " ".join(ts), "outcomes " + " ".join(opts), ""]
        for name, rows in zip(agents, self.values):
            for t, vals in zip(ts, rows):
                lines.append(f"value {name} {t} " + " ".join(str(v - self.outside) for v in vals))
        lines.append("")
        for r, (k, bills) in self.rules.items():
            lines.append(" ".join(["rule", *(ts[t] for t in r), opts[k], *map(str, bills)]))
        return "\n".join(lines) + "\n"

    def with_bills(self, rows):
        rules = {
            tuple(row["profile"]): (self.rules[tuple(row["profile"])][0], [Q(x) for x in row["charges"]])
            for row in rows
        }
        if rules.keys() != self.rules.keys():
            raise RuntimeError("The returned schedule does not cover the whole market.")
        return Market(self.spec, self.outcomes, self.values, rules, self.weights)


def compile_market(spec):
    m = spec["count"]
    v = list(map(Q, spec["types"]))
    kind, pay = spec["kind"], spec["payment"]
    fee = Q(spec["entry"])
    if kind == "forecast":
        values = [[[score(pay, t, s) for s in v] for t in v]]
        return Market(spec, [f"Report {s}" for s in v], values, {(j,): (j, [fee]) for j in range(len(v))})
    if pay in BOOK:
        text = (ROOT / "examples" / f"13-{pay}.txt").read_text()
        market = from_table(dict(table=text))
        market.spec = spec
        market.outcomes = ["No award", *spec["names"], "Fair draw"]
        market.weights = [(Q(0), Q(0)), (Q(1), Q(0)), (Q(0), Q(1)), (Q(1, 2), Q(1, 2))]
        return market
    awards = {(i,): i for i in range(m)}  # every single winner is feasible
    rules = {}
    sign = -1 if kind == "cost" else 1
    eligible = list(range(m))
    if spec["allocation"] == "challenge":
        h = spec["holder"]
        eligible = [h] + [i for i, j in spec["edges"] if j == h]
        if spec["tie"] != "holder":
            eligible.sort()
    for r in grid(m, len(v)):
        reports = [v[j] for j in r]
        order = sorted(eligible, key=reports.__getitem__, reverse=spec["allocation"] != "lowest")
        winners = (
            (0,)
            if spec["allocation"] == "first"
            else tuple(i for i in order if reports[i] == reports[order[0]])
        )
        if spec["tie"] in ("first", "holder"):
            winners = winners[:1]
        k = awards.setdefault(winners, len(awards))
        bills = [fee] * m
        if pay == "all":
            bills = [fee + sign * t for t in reports]
        else:
            amount = Q(spec.get("amount", "0"))
            if pay == "own":
                amount = reports[winners[0]]
            if pay == "second":
                amount = reports[order[1]] if len(order) > 1 else Q(0)
            for i in winners:
                bills[i] += (-1 if pay == "reward" else sign) * amount / len(winners)
        rules[r] = k, bills
    weights = [tuple(Q(int(i in a), len(a)) for i in range(m)) for a in awards]
    names = spec["names"]
    labels = [names[a[0]] if len(a) == 1 else "Draw among " + ", ".join(names[i] for i in a) for a in awards]
    values = [[[sign * t * w[i] for w in weights] for t in v] for i in range(m)]
    return Market(spec, labels, values, rules, weights)


def from_table(data):
    """Accept an arbitrary checkIC full-profile market, including asymmetric values."""
    text = data.get("table", "")
    rows = [s.split() for s in text.splitlines() if s.strip()]
    if len(rows) < 3 or [r[0] for r in rows[:3]] != ["agents", "types", "outcomes"]:
        raise ValueError("A full table starts with agents, types and outcomes.")
    names, types, labels = [r[1:] for r in rows[:3]]
    if any(not r or len(set(r)) != len(r) for r in (names, types, labels)):
        raise ValueError("Use distinct names in each of the three headers.")
    m, n = len(names), len(types)
    vs, rules = {}, {}
    for fields in rows[3:]:
        if fields[0] == "value" and len(fields) == len(labels) + 3:
            _, i, t, *numbers = fields
            if (i, t) in vs or i not in names or t not in types:
                raise ValueError("A value row is duplicated or names an unknown agent or type.")
            vs[i, t] = list(map(number, numbers))
        elif fields[0] == "rule" and len(fields) == 2 * m + 2:
            r = tuple(types.index(s) for s in fields[1 : m + 1])
            if r in rules:
                raise ValueError("Two rules specify the same profile.")
            rules[r] = labels.index(fields[m + 1]), list(map(number, fields[m + 2 :]))
        else:
            raise ValueError("Each row needs one value for every outcome or one charge per agent.")
    if len(vs) != m * n or len(rules) != n**m:
        raise ValueError("Give a value for every type and a rule for every report profile.")
    spec = dict(
        kind="table",
        count=m,
        names=names,
        types=types,
        outside=str(number(data.get("outside", 0))),
        payment="table",
        allocation="table",
        entry="0",
        table=text,
    )
    information(spec, data)
    return Market(
        spec,
        labels,
        [[vs[i, t] for t in types] for i in names],
        rules,
        original=text
        if not number(spec["outside"])
        and all(
            re.fullmatch(r"-?\d+(?:/-?\d+)?", v)
            for row in rows[3:]
            for v in (row[3:] if row[0] == "value" else row[m + 2 :])
        )
        else None,
    )
