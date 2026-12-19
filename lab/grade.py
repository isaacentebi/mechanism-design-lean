"""Report only payoffs that the compiled Lean checker returned for the requested decision."""

import hashlib
import json
import subprocess
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory

from .market import ROOT, grid, normalize, number, replace

CHECKER = ROOT / ".lake/build/bin/checkIC"


def situations(market):
    """Enumerate exactly what is observed. Each state supplies all rival reports."""
    spec = market.spec
    m, n = market.m, market.n
    if spec["info"] == "seen":
        for r in grid(m, n):
            for i, t in enumerate(r):
                yield i, t, None, Q(1), [(Q(1), r)]
        return
    prior = list(map(Q, spec["prior"]))
    support = [t for t, p in enumerate(prior) if p]
    for i, t in product(range(m), range(n)):
        states = [
            (prod((prior[s] for s in r), start=Q(1)), r[:i] + (t,) + r[i:])
            for r in product(support, repeat=m - 1)
        ]
        if spec["info"] == "hidden":
            yield i, t, None, Q(1), states
        else:
            acc = Q(spec["accuracy"])
            rival = 1 if i == 0 else 0
            miss = (1 - acc) / (len(support) - 1)
            for clue in support:
                joint = [(w * (acc if clue == r[rival] else miss), r) for w, r in states]
                mass = sum(w for w, _ in joint)
                if mass:
                    yield i, t, clue, mass, [(w / mass, r) for w, r in joint if w]


def run(table, beliefs):
    with TemporaryDirectory() as folder:
        source, weights = Path(folder) / "market.txt", Path(folder) / "beliefs.txt"
        source.write_text(table)
        weights.write_text(beliefs)
        result = subprocess.run([CHECKER, "--profiles-json", source, weights], text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stderr.strip() or "The checker could not finish this table.")
    return json.loads(result.stdout)


def panel(data):
    """Best probability to announce when all three forecasts earn one shared score."""
    ps = [number(data[k]) for k in ("belief", "other1", "other2")]
    if any(p < 0 or p > 1 for p in ps):
        raise ValueError("Give each probability as a percentage or a number between 0 and 1.")
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "forecasts"
        path.write_text(" ".join(map(str, ps)))
        return json.loads(subprocess.check_output([CHECKER, "--panel", path], text=True))[0]


def belief_text(cases):
    lines = []
    for i, t, _, _, states in cases:
        fields = [i, t]
        for w, r in states:
            fields.extend([w, *r])
        lines.append(" ".join(map(str, fields)))
    return "\n".join(lines) + "\n"


def decision(market, case, response):
    i, t, clue, mass, states = case
    best = response["best"]
    net = [Q(u) + market.outside for u in response["payoffs"]]
    if net[best] != max(net) or (net[t] == max(net) and t != best):
        raise RuntimeError("The chosen report does not match the returned payoffs.")
    choices = []
    for s, u in enumerate(net):
        gross, bill, chance = Q(0), Q(0), Q(0)
        for w, r in states:
            a, p = market.rules[replace(r, i, s)]
            gross += w * market.values[i][t][a]
            bill += w * p[i]
            if market.weights is not None:
                chance += w * market.weights[a][i]
        if gross - bill != u:
            raise RuntimeError("The payoff breakdown differs from the Lean result.")
        choices.append(
            dict(
                gross=str(gross),
                bill=str(bill),
                payoff=str(u),
                gain=str(u - net[t]),
                best=u == net[best],
                win=str(chance) if market.weights is not None else None,
            )
        )
    alternate = max((s for s in range(len(net)) if s != t), key=net.__getitem__, default=None)
    return dict(
        agent=i,
        truth=t,
        clue=clue,
        mass=str(mass),
        states=[[str(w), list(r)] for w, r in states],
        alternate=alternate,
        exitBeatsBest=market.outside > net[best],
        best=best,
        choices=choices,
        gain=str(net[best] - net[t]),
        exitGain=str(market.outside - net[t]),
        tied=net.count(net[t]) > 1 and best == t,
    )


def welfare(market, report):
    if not report:
        return None
    r = tuple(report["profile"])
    old = market.rules[r][0]
    new = report["outcome"]

    def total(a):
        return sum(market.values[i][t][a] for i, t in enumerate(r))

    return dict(
        profile=r,
        old=old,
        new=new,
        before=str(total(old)),
        after=str(total(new)),
        gain=str(total(new) - total(old)),
    )


def visible_move(market, report):
    if not report:
        return None
    i, r = report["agent"], tuple(report["profile"])
    t = r[i]

    def u(s):
        a, bills = market.rules[replace(r, i, s)]
        return market.values[i][t][a] - bills[i]

    before = u(t)
    after = u(report["report"]) if "report" in report else market.outside
    return dict(report, before=str(before), after=str(after), gain=str(after - before))


def summary(cases, signaled):
    worst = max(range(len(cases)), key=lambda j: Q(cases[j]["gain"]))
    loss = max(range(len(cases)), key=lambda j: Q(cases[j]["exitGain"]))
    # The value before seeing the clue must weight the conditional gains by its frequency.
    adaptive = {}
    if signaled:
        for c in cases:
            key = c["agent"], c["truth"]
            adaptive[key] = adaptive.get(key, Q(0)) + Q(c["mass"]) * Q(c["gain"])
    return dict(
        lie=worst if Q(cases[worst]["gain"]) else None,
        exit=loss if Q(cases[loss]["exitGain"]) > 0 else None,
        ties=sum(c["tied"] for c in cases),
        failing=sum(Q(c["gain"]) > 0 for c in cases),
        adaptive=str(max(adaptive.values())) if adaptive else None,
    )


def sensitivity(market, cases, error):
    """Apply Interpretation.gain_bounds to distinct alternatives, including losing ones.

    The error is per agent and per expected value. Bills and the outside option are exact.
    No independent errors are needed for these sufficient bounds.
    """

    def interval(change, width):
        if change is None:
            return None
        low, high = change - width, change + width
        return dict(
            gain=str(change),
            low=str(low),
            high=str(high),
            verdict="fail" if low > 0 else "pass" if high <= 0 else "uncertain",
        )

    def alternatives():
        for r, (a, _) in market.rules.items():
            totals = [
                sum(market.values[i][t][b] for i, t in enumerate(r)) for b in range(len(market.outcomes))
            ]
            for b, v in enumerate(totals):
                if b != a:
                    yield v - totals[a], r, b

    gain, r, b = max(alternatives(), key=lambda x: x[0], default=(None, None, None))
    switch = max(
        (Q(c["choices"][c["alternate"]]["gain"]) for c in cases if c["alternate"] is not None), default=None
    )
    exit_gain = max(Q(c["exitGain"]) for c in cases)
    return dict(
        error=str(error),
        lie=interval(switch, 2 * error),
        exit=interval(exit_gain, error),
        efficiency=interval(gain, 2 * market.m * error),
        largest=welfare(market, dict(profile=r, outcome=b)) if gain is not None and gain > 0 else None,
    )


def grade(data, repaired=False, error=None):
    """Lean checks the full rule and every information-specific decision, before display."""
    e = number(error) if error not in (None, "") else Q(0)
    if e < 0:
        raise ValueError("An absolute error must be zero or positive.")
    market = normalize(data)
    situations_ = list(situations(market))
    beliefs = belief_text(situations_)
    original = market.text()
    report = run(original, beliefs)
    if repaired:
        market = market.with_bills(report["repair"])
        report = run(market.text(), beliefs)
    table = market.text()
    digest = hashlib.sha256((table + "\0" + beliefs).encode()).hexdigest()
    decisions = [
        decision(market, case, pay) for case, pay in zip(situations_, report["beliefs"], strict=True)
    ]
    spec = market.spec
    scope = summary(decisions, spec["info"] == "signal")
    if spec["info"] == "seen":
        for key in ("lie", "exit"):
            if (report[key] is None) != (scope[key] is None):
                raise RuntimeError("The fixed-profile and point-mass checks disagree.")
    full = dict(
        lie=visible_move(market, report["lie"]),
        exit=visible_move(market, report["exit"]),
        improvement=welfare(market, report["improvement"]),
    )
    bounds = sensitivity(market, decisions, e)
    for k, witness in [("lie", scope["lie"]), ("exit", scope["exit"]), ("efficiency", report["improvement"])]:
        if (witness is not None) != (bounds[k] is not None and Q(bounds[k]["gain"]) > 0):
            raise RuntimeError("The estimated margins disagree with the checker.")
    rows = [dict(profile=r, outcome=a, bills=list(map(str, p))) for r, (a, p) in market.rules.items()]
    # Two descriptions can have the same normalized incentives but different absolute
    # payoffs, available actions, or participant labels in a model prompt.
    scenario = hashlib.sha256(json.dumps([digest, spec, repaired], sort_keys=True).encode()).hexdigest()
    return dict(
        id=digest,
        scenario=scenario,
        spec=spec,
        cases=decisions,
        scope=scope,
        bounds=bounds,
        full=full,
        outcomes=market.outcomes,
        rows=rows,
        repaired=repaired,
        raw=report,
        table=table,
        beliefs=beliefs,
        original=original,
        changed=sum(
            row["charges"] != [str(p) for p in market.rules[tuple(row["profile"])][1]]
            for row in report["repair"]
        ),
    )
