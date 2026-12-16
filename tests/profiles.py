"""Cross-check checkIC --profiles with exact payoffs, simple cycles and paths."""

import os
import random
import re
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples/5.4.6.txt"


def run(path, error=None):
    result = subprocess.run(
        [ROOT / ".lake/build/bin/checkIC", "--profiles", path],
        text=True, capture_output=True, env={**os.environ, "LEAN_NUM_THREADS": "1"},
    )
    if error:
        assert result.returncode != 0 and not result.stdout and error in result.stderr, result
    else:
        assert result.returncode == 0 and not result.stderr, result
    return result.stdout


def change(r, i, s):
    return r[:i] + (s,) + r[i + 1:]


def optimum(values, rule):
    # Closing each simple path gives a cycle whose mean gain is independent
    # of payments. One common bound must cover every agent and opponent report.
    n = len(values[0])
    caps = {r: [values[i][t][a] for i, t in enumerate(r)] for r, a in rule.items()}
    # Break ties by profile with own report zero, then agent, then cycle length.
    bound, witness, paths = Q(0), None, []
    for r in sorted(rule):
        for i, v in enumerate(values):
            if r[i] != 0:
                continue
            rows = [change(r, i, s) for s in range(n)]
            u = [[v[t][rule[row]] for row in rows] for t in range(n)]
            for size in range(2, n + 1):
                for path in permutations(range(n), size):
                    x, y = path[0], path[-1]
                    cost = sum(u[t][t] - u[t][s] for t, s in zip(path, path[1:]))
                    if (mean := Q(u[y][x] - u[y][y] - cost, size)) > bound:
                        bound, witness = mean, (r, i, size)
                    paths.append((rows[x], i, size - 1, cost + u[y][y]))
    # Every edge allows the global bound, even where local honesty is possible.
    for r, i, length, ceiling in paths:
        caps[r][i] = min(caps[r][i], ceiling + length * bound)
    return bound, caps, witness


def check(output, names, values, rule, prices):
    agents, types, outcomes = names
    I, T, K = [range(len(group)) for group in names]
    rows = {r: "(" + ", ".join(f"{agents[i]}={types[t]}" for i, t in enumerate(r)) + ")"
            for r in rule}
    lines = output.splitlines()

    def expect(text):
        actual = lines.pop(0) if lines else None
        assert actual == text, (text, output)

    def pay(p, r, i, s):
        q = change(r, i, s)
        return values[i][r[i]][rule[q]] - p[q][i]

    def lies(p):
        for r in rule:
            for i, t in enumerate(r):
                u = pay(p, r, i, t)
                for s in T:
                    v = pay(p, r, i, s)
                    if u < v:
                        q = change(r, i, s)
                        yield (r, i, s), (v - u, [
                            f"At {rows[r]}, {agents[i]} gains {v-u} by reporting "
                            f"{types[s]} instead of {types[t]}.",
                            f"  Honest · {outcomes[rule[r]]}, charge {p[r][i]}, payoff {u}",
                            f"  Lie    · {outcomes[rule[q]]}, charge {p[q][i]}, payoff {v}",
                        ])

    def largest(gains, bound=None):
        # Among equal gains choose the earliest profile, agent and report in header order.
        first = min(gains, key=lambda move: (-gains[move][0], move))
        best, detail = gains[first]
        assert bound is None or best == bound, output
        assert lines[:3] == detail, output
        del lines[:3]

    def refusal(p):
        return next(((r, i, u) for r in rule for i in I if (u := pay(p, r, i, r[i])) < 0), None)

    def schedule(p):
        def charges(r):
            return ", ".join(f"{agents[i]} pays {p[r][i]}" for i in I)
        first = next(iter(p))
        if all(row == p[first] for row in p.values()):
            expect(f"  All profiles · {charges(first)}")
        else:
            for r in rule:
                expect(f"  {rows[r]} · {charges(r)}")

    expect(f"{len(I)} agents · {len(rows)} report profiles · {len(K)} feasible outcomes")
    gains = dict(lies(prices))
    if gains:
        expect("Honesty fails at the supplied charges. This is the most a lie can gain.")
        largest(gains)
    else:
        expect("Honesty passes. No unilateral misreport improves payoff.")
    if failed := refusal(prices):
        r, i, u = failed
        expect(f"Participation fails. At {rows[r]}, {agents[i]} gets {u} "
               f"and gains {-u} by opting out for zero.")
    else:
        expect("Participation passes. Every truthful payoff is at least zero.")

    totals = {r: [sum(values[i][r[i]][a] for i in I) for a in K] for r in rule}
    bad = next((r for r in rule if totals[r][rule[r]] < max(totals[r])), None)
    if bad is None:
        expect("Efficiency passes. Total value is maximal at every profile.")
    else:
        old, best = rule[bad], max(K, key=totals[bad].__getitem__)
        expect(f"Efficiency fails. At {rows[bad]}, {outcomes[old]} gives total value "
               f"{totals[bad][old]}. Switching to {outcomes[best]} gives {totals[bad][best]}.")

    bound, upper, witness = optimum(values, rule)
    assert not refusal(upper), output
    if bound > 0:
        assert bad is not None
        expect("No charges can make this allocation truthful.")
        m = re.fullmatch(r"Cycle for (\S+) starting at (\(.*\)) · (.*)", lines.pop(0))
        assert m, output
        i = agents.index(m[1])
        r = next(r for r in rule if rows[r] == m[2])
        path = [types.index(t) for t in m[3].split(" → ")]
        assert len(path) > 1 and path[0] == path[-1] == r[i], output
        edges = [(change(r, i, t), i, s) for t, s in zip(path, path[1:])]
        assert len(set(path[:-1])) == len(edges), output
        assert (change(r, i, 0), i, len(edges)) == witness, output
        gain = sum(pay(prices, q, i, s) - pay(prices, q, i, q[i]) for q, i, s in edges)
        assert gain == bound * len(edges) > 0, output
        assert all(pay(upper, q, i, s) - pay(upper, q, i, q[i]) == bound
                   for q, i, s in edges), output
        expect(f"Cycle cost {-gain}. The gains add to {gain} at any prices.")
        expect("A profitable lie on this cycle at the supplied charges")
        first = next(edge for edge in edges if edge in gains)
        assert lines[:3] == gains[first][1], output
        del lines[:3]
        expect(f"Smallest possible maximum gain from lying · {bound}")
        expect("Highest charges at that bound with nonnegative honest payoffs")
        schedule(upper)
        expect("A lie that gains the full amount at these charges")
        largest(dict(lies(upper)), bound)
        assert not lines, output
        return "cycle"

    assert not dict(lies(upper)), output
    expect("Highest truthful and voluntary charges for this allocation")
    schedule(upper)
    if bad is None:
        pivot = {}
        for r in rule:
            others = [[totals[r][a] - values[i][r[i]][a] for a in K] for i in I]
            pivot[r] = [max(v) - v[rule[r]] for v in others]
        assert not dict(lies(pivot))
        if upper == pivot:
            expect("These are also the VCG charges.")
        else:
            expect("VCG charges for this allocation")
            schedule(pivot)
            if exit_case := refusal(pivot):
                r, i, _ = exit_case
                expect(f"At {rows[r]}, {agents[i]} would prefer to opt out under VCG.")
    assert not lines, output
    return "efficient" if bad is None else "inefficient"


def cases():
    # All placements of two goods with an unsold option and four buyers.
    placements = list(product("-0123", repeat=2))
    names = ([f"buyer{i}" for i in range(4)], ["0", "1"], [x + "+" + y for x, y in placements])
    values = [[[int((x == y == "0", y == "1", y == "2", x == "3" and t)[i])
                for x, y in placements] for t in range(2)] for i in range(4)]
    give = [placements.index(("3", "1"))] * 16
    yield values, give, [(0, 1, 0, r[3]) for r in product(range(2), repeat=4)], names, EXAMPLE
    yield values, give, [(0, 1, 0, 0)] * 16, names

    # A strict three-cycle even though no swap is profitable in aggregate.
    yield [[[0, 1, -2], [-2, 0, 1], [1, -2, 0]]], range(3), [(Q(10, 3),), (Q(-1, 2),), (Q(2, 3),)], None
    # The first agent needs a subsidy to stay, even at an efficient allocation.
    signed = [[[Q(-1, 2), Q(-5, 2)], [Q(-7, 2), 0]], [[0, 0], [0, 1]]]
    yield signed, [0, 0, 1, 1], [(Q(-1, 2), 0)] * 2 + [(0, 0)] * 2, None
    # A comparison that binary floats would round to a tie.
    z = 10**40
    yield [[[Q(z, z+1), 1]]], [0], [(1,)], None
    for bits in product(range(2), repeat=6):
        yield [[bits[:2], bits[2:4]]], bits[4:], [(0,), (0,)], None
    fees = [(a - b, Q(a + b - 1, 3)) for a, b in product(range(2), repeat=2)]
    for allocation in product(range(2), repeat=4):
        yield [[[0, 1], [1, 0]], [[1, 0], [0, 1]]], allocation, fees, None

    rng = random.Random(2011)

    def amount():
        return Q(rng.randrange(-17, 26), rng.randrange(1, 11))

    for j in range(60):
        m, n, k = 1 + j % 3, rng.randrange(1, 5), rng.randrange(1, 6)
        v = [[[amount() for _ in range(k)] for _ in range(n)] for _ in range(m)]
        reports = list(product(range(n), repeat=m))
        choices = [rng.randrange(k) if j % 2 else max(range(k), key=lambda a: sum(
            v[i][t][a] for i, t in enumerate(r))) for r in reports]
        yield v, choices, [[amount() for _ in range(m)] for _ in reports], None


def trial(path, rng, v, choices, charges, names, fixture=None):
    m, n, k = len(v), len(v[0]), len(v[0][0])
    reports = list(product(range(n), repeat=m))
    rule, prices = dict(zip(reports, choices, strict=True)), dict(zip(reports, charges, strict=True))
    labels = names or [[f"{p}{i}" for i in reversed(range(s))] for p, s in zip("ato", (m, n, k))]
    agents, types, outcomes = labels
    head = [[key, *row] for key, row in zip(("agents", "types", "outcomes"), labels)]
    data = [["value", agents[i], types[t], *vals] for i, vv in enumerate(v) for t, vals in enumerate(vv)]
    data += [["rule", *(types[t] for t in r), outcomes[rule[r]], *prices[r]] for r in reports]
    if fixture:
        actual = [line.split() for line in fixture.read_text().splitlines() if line.strip()]
        assert actual[:3] == head and sorted(actual[3:]) == sorted([list(map(str, row)) for row in data])
    rng.shuffle(data)

    # Include unreduced fractions with a negative denominator, tabs and blank lines.
    def token(q):
        return f"{-2*q.numerator}/{-2*q.denominator}" if isinstance(q, Q) and rng.randrange(2) else str(q)

    path.write_text("\r\n\r\n".join("\t".join(map(token, row)) for row in head + data))
    output = run(path)
    if fixture:
        assert output == run(fixture), "Shuffling input rows changed the result"
    return check(output, labels, v, rule, prices)


def malformed(path):
    base = "agents a\ntypes t\noutcomes x y\nvalue a t 0 1\nrule t y 0\n"
    edits = [
        ("agents a", "agents a a", "repeated names in agents"),
        ("types t", "types", "Expected types followed by names"),
        ("types t", "types t t", "repeated names in types"),
        ("outcomes x y", "outcomes x x", "repeated names in outcomes"),
        ("value a t 0 1", "", "Missing row 'value a t'"),
        ("rule t y 0", "", "Missing row 'rule t'"),
        ("rule t y 0", "rule t x 1\nrule t y 0", "Duplicate row 'rule t'"),
        ("value a t 0 1", "value a t 0 1\nvalue a t 1 0", "Duplicate row 'value a t'"),
        ("rule t y 0", "rule t y 0\nrule u y 0", "unrecognized agent or report"),
        ("value a t 0 1", "value a t 0 1\nvalue b t 0 1", "unrecognized agent or report"),
        ("value", "other", "Each row must begin with value or rule"),
        ("rule t y", "rule t z", "Unknown outcome 'z'"),
        ("rule t y 0", "rule t", "Give the assigned outcome"),
        ("rule t y 0", "rule t y 0 1", "Expected 1 numbers, got 2"),
        ("value a t 0 1", "value a t 0", "Expected 2 numbers, got 1"),
        *[("rule t y 0", "rule t y " + bad, f"nonzero denominator, got '{bad}'")
          for bad in ("1/0", "1/2/3", "0.5", "q/3")],
    ]
    for old, new, error in edits:
        path.write_text(base.replace(old, new))
        run(path, error)
    return len(edits)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        path, rng = Path(tmp) / "market.txt", random.Random(546)
        counts = Counter(trial(path, rng, *case) for case in cases())
        # At zero charges every report ties, then both agents can gain one
        # with either false report at the first profile and at later profiles.
        rows = list(product(range(3), repeat=2))
        choices = [(a + b) % 3 for a, b in rows]
        zero = [[0] * 3] * 3
        tied = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
        for values in (zero, tied):
            trial(path, rng, [values, values], choices, [(0, 0)] * 9, None)
        # The second bidder at (0, 1) beats the first bidder at (1, 0) on order.
        fees = [(int(r == (1, 0)), int(r == (0, 1))) for r in rows]
        trial(path, rng, [zero, zero], choices, fees, None)
        # Both agents attain mean 1 at the first profile. The first agent has
        # lengths 3 and 4 and must win the tie despite the second agent's swap.
        first = [[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 1], [1, 0, 0, 0]]
        second = [[0, 1, 0, 0], [1, 0, 0, 0], [0] * 4, [0] * 4]
        rule = [(a + b) % 4 for a, b in product(range(4), repeat=2)]
        trial(path, rng, [first, second], rule, [(0, 0)] * 16, None)
        rejected = malformed(path)
    print(f"Passed {sum(counts.values())} markets including the 5.4.6 example. Checked "
          f"{counts['cycle']} shortest cycles with maximum average gain for the selected bidder "
          f"and opponent reports, {counts['efficient']+counts['inefficient']} highest "
          f"truthful charge tables, {counts['efficient']} VCG tables and {rejected} malformed inputs. "
          "Verified the largest gain across all profiles and the highest voluntary charges "
          "at the smallest achievable bound. An additional tie test verified that bidder "
          "order takes priority over cycle length.")
