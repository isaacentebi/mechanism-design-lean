"""Cross-check the CLI with exact permutations, simple cycles and price bounds."""

import os
import random
import re
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path


def amounts(line):
    return [Q(z) for z in re.findall(r"t\d+ pays ([^,\s]+)", line)]


def minimum_gain(u):
    # Charges cancel around a cycle, so its mean gain is a lower bound.
    # Start at the smallest type to examine each simple cycle just once.
    bound, shortest = Q(0), 0
    for size in range(2, len(u) + 1):
        for cycle in permutations(range(len(u)), size):
            if cycle[0] != min(cycle):
                continue
            gain = sum(u[i][j] - u[i][i] for i, j in zip(cycle, cycle[1:] + cycle[:1]))
            # Sizes increase, so the first cycle attaining the maximum is shortest.
            if (mean := Q(gain, size)) > bound:
                bound, shortest = mean, size
    return bound, shortest


def highest(u, bound):
    # Shift each difference by the allowed gain and propagate participation
    # caps along paths of at most n−1 edges, retaining shorter paths too.
    types = range(len(u))
    caps = [u[i][i] for i in types]
    for _ in range(len(u) - 1):
        next_caps = [
            min(caps[i], min(caps[j] + u[i][i] - u[i][j] + bound for j in types))
            for i in types
        ]
        if next_caps == caps:
            break
        caps = next_caps
    return caps


def trial(path, values, allocation, prices, *, grid_cycle=None):
    types = range(len(values))
    outcomes = range(len(values[0]))
    rows = [" ".join(f"o{i}" for i in outcomes)]
    for i, a in enumerate(allocation):
        rows.append(f"t{i} o{a} " + " ".join(map(str, values[i])))
    path.write_text("\n".join(rows) + "\n")
    output = subprocess.check_output(
        [".lake/build/bin/checkIC", path, *map(str, prices)],
        text=True,
        env={**os.environ, "LEAN_NUM_THREADS": "1"},
    )
    u = [[row[a] for a in allocation] for row in values]

    def gain(i, j, p):
        return u[i][j] - p[j] - (u[i][i] - p[i])

    def honest(p):
        return all(gain(i, j, p) <= 0 for i in types for j in types)

    def willing(p):
        return all(u[i][i] >= p[i] for i in types)

    def largest(line, title, p):
        # max keeps the first pair in true-type order, then report order.
        i, j = max(product(types, repeat=2), key=lambda pair: gain(*pair, p))
        best = gain(i, j, p)
        assert best > 0 and line == (
            f"Largest gain at {title} · {best} · t{i} reporting t{j} "
            f"(payoff {u[i][i] - p[i]} → {u[i][j] - p[j]})"
        ), output
        return best

    if grid_cycle is None:
        # Every permutation is a collection of cycles. Any single cycle can be
        # completed to a permutation by leaving all other types at the truth.
        possible = all(
            sum(u[i][j] - u[i][i] for i, j in enumerate(perm)) <= 0
            for perm in permutations(types)
        )
        bound, shortest = minimum_gain(u)
    else:
        # On the two large grids every swap passes. At the explicit prices the
        # only moves earning the maximum form exactly one cycle. Its average
        # cannot change with prices, so the bound and cycle length are sharp.
        bound, cycle = grid_cycle
        shortest = len(cycle)
        possible = False
        assert willing(prices) and len(set(cycle)) == shortest
        assert all(u[i][j] + u[j][i] <= u[i][i] + u[j][j] for i in types for j in types)
        gains = {(i, j): gain(i, j, prices) for i in types for j in types}
        assert max(gains.values()) == bound > 0
        assert {k for k, g in gains.items() if g == bound} == set(zip(cycle, cycle[1:] + cycle[:1]))
    assert possible == (bound == 0), output
    upper = highest(u, bound)
    assert willing(upper), output
    actual, success, proposed = output.partition("Honesty is possible")
    assert bool(success) == possible, output
    assert amounts(actual.splitlines()[0]) == prices, output
    assert ("Honesty is optimal" in actual) == honest(prices), output
    assert ("Every type gets at least zero" in actual) == willing(prices), output

    lies = re.findall(
        r"Type t(\d+) gets (\S+) by telling the truth and (\S+) by reporting t(\d+)\. "
        r"The lie gains (\S+)\.", actual
    )
    assert len(lies) == int(not honest(prices)), output
    assert output.count("Largest gain at the given prices") == len(lies), output
    for i, truth, lie, j, change in lies:
        i, j = int(i), int(j)
        assert Q(change) == gain(i, j, prices) > 0, output
        assert Q(truth) == u[i][i] - prices[i] and Q(lie) == u[i][j] - prices[j], output
        largest(actual.splitlines()[2], "the given prices", prices)
    opt_out = re.findall(
        r"Type t(\d+) gets (\S+) when truthful and gains (\S+) by opting out", actual
    )
    assert len(opt_out) == int(not willing(prices)), output
    for i, utility, change in opt_out:
        i = int(i)
        assert Q(utility) == u[i][i] - prices[i] == -Q(change) < 0, output

    if possible:
        assert "Smallest possible maximum gain" not in output, output
        assert "Highest charges at that bound" not in output, output
        assert "Largest gain at these charges" not in output, output
        p = amounts(proposed.splitlines()[0])
        assert len(p) == len(types) and honest(p), output
        assert ("Every type gets at least zero" in proposed) == willing(p), output
        if "These are also the highest" in proposed:
            best = p
        else:
            best = amounts(proposed.split("Highest truthful charges with voluntary participation · ")[1])
        assert best == upper and honest(best) and willing(best), output
        if honest(prices) and willing(prices):
            assert all(a <= b for a, b in zip(prices, best)), output
    else:
        reports = output.split("Reports · ")[1].splitlines()[0]
        assert re.fullmatch(r"t\d+(?: → t\d+)+", reports), output
        moves = [int(t[1:]) for t in reports.split(" → ")]
        weight, total = re.search(
            r"Cycle cost (\S+)\. The gains add to (\S+) at any prices", output
        ).groups()
        assert moves[0] == moves[-1], output
        edges = list(zip(moves, moves[1:]))
        assert len(set(moves[:-1])) == len(edges) == shortest, output
        actual_gain = sum(gain(i, j, prices) for i, j in edges)
        assert actual_gain == Q(total) == -Q(weight) == bound * len(edges) > 0, output
        assert all(gain(i, j, upper) == bound for i, j in edges), output
        summary, charges, witness = output.splitlines()[-3:]
        assert summary == f"Smallest possible maximum gain from lying · {bound}", output
        schedule = ", ".join(f"t{i} pays {upper[i]}" for i in types)
        assert charges == ("Highest charges at that bound with nonnegative honest payoffs · "
                           + schedule), output
        assert largest(witness, "these charges", upper) == bound, output
    if lies:
        # The first profitable move follows the displayed cycle when there is one.
        moves = product(types, repeat=2) if possible else edges
        first = next((i, j) for i, j in moves if gain(i, j, prices) > 0)
        [(i, _, _, j, _)] = lies
        assert (int(i), int(j)) == first, output
    return possible


def cases():
    for bits in product(range(2), repeat=9):
        rows = [bits[i:i + 3] for i in range(0, 9, 3)]
        yield rows, [0, 1, 2], [Q(2, 3), Q(-1, 4), Q(0)]
    rng = random.Random(2011)

    def value():
        return Q(rng.randrange(-17, 25), rng.randrange(1, 10))

    for _ in range(128):
        n, m = rng.randrange(1, 8), rng.randrange(1, 9)
        rows = [[value() for _ in range(m)] for _ in range(n)]
        yield rows, [rng.randrange(m) for _ in range(n)], [value() for _ in range(n)]


def grids(path):
    # Example 5. A report (a,b) buys chances (a+2b)/3 and b/3 in an additive market.
    h = Q(1, 2)
    square = list(product([Q(i, 8) for i in range(9)], repeat=2))
    values = [[(x * (a + 2 * b) + y * b) / 3 for a, b in square] for x, y in square]
    prices = [((x + y - h)**2 + y * (x + y + 2)) / 9 - Q(1, 18) for x, y in square]
    cycle = [square.index(t) for t in [(1, 0), (1, h), (h, 1), (0, 1), (0, h), (h, 0)]]
    trial(path, values, range(len(square)), prices, grid_cycle=(Q(1, 18), cycle))
    print("Example 5 passed on 81 reports. Only the six cycle moves gain 1/18 at the quadratic prices.")

    # Example 11. Mix the three pure valuation rows and let each report be its lottery.
    simplex = [(Q(i, 12), Q(j, 12), Q(12 - i - j, 12)) for i in range(13) for j in range(13 - i)]
    values = [
        [(2*x + 3*z)*a + (3*x + 2*y)*b + (3*y + 2*z)*c for a, b, c in simplex]
        for x, y, z in simplex
    ]
    cycle = [simplex.index(t) for t in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    trial(path, values, range(len(simplex)), [Q(5, 3)] * len(simplex), grid_cycle=(Q(1), cycle))
    print("Example 11 passed on 91 reports. Only the three vertex moves gain 1 at a common price of 5/3.")


def example13():
    # A truthful rival bids 1 or 2 with equal chances. Only the high bill changes.
    chance = [Q(0), Q(1, 4), Q(3, 4)]
    for step in range(17):
        high = Q(step, 8)
        prices = [Q(0), Q(1, 4), high]
        rows = subprocess.check_output(
            [".lake/build/bin/checkIC", "examples/13.txt", *map(str, prices)], text=True
        ).split("Honesty is possible")[0]
        pay = [[t * q - p for q, p in zip(chance, prices)] for t in range(3)]
        gain, t, s = max((pay[t][s] - pay[t][t], t, s) for t, s in product(range(3), repeat=2))
        assert ("Honesty is optimal" in rows) == (gain == 0) == (Q(3, 4) <= high <= Q(5, 4))
        assert ("Every type gets at least zero" in rows) == (high <= Q(3, 2))
        if gain > 0:
            assert (f"Largest gain at the given prices · {gain} · {t} reporting {s} "
                    f"(payoff {pay[t][t]} → {pay[t][s]})") in rows
        if high > Q(3, 2):
            assert f"Type 2 gets {pay[2][2]} when truthful and gains {-pay[2][2]} by opting out" in rows
    print("Example 13 passed at 17 high charges from 0 to 2 in eighths. With free exit and a low charge "
          "of 1/4, the truthful prices tested are 3/4, 7/8, 1, 9/8 and 5/4.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        table = Path(tmp) / "table.txt"
        table.write_text("a b\nx a 0 1\nx b 1 0\n")
        duplicate = subprocess.check_output([".lake/build/bin/checkIC", table], text=True)
        cycle = re.search(r"^Reports · #([12])\(x\) → #([12])\(x\) → #\1\(x\)$",
                          duplicate, re.M)
        assert cycle and cycle[1] != cycle[2], duplicate
        assert "Cycle cost -2. The gains add to 2 at any prices." in duplicate, duplicate
        assert (f"Type #{cycle[1]}(x) gets 0 by telling the truth and 1 by reporting "
                f"#{cycle[2]}(x). The lie gains 1.") in duplicate, duplicate
        assert "Largest gain at the given prices" not in duplicate, duplicate
        zero, summary, charges, witness = duplicate.splitlines()[-4:]
        assert summary == "Smallest possible maximum gain from lying · 1", duplicate
        assert charges == ("Highest charges at that bound with nonnegative honest payoffs · "
                           "#1(x) pays 0, #2(x) pays 0"), duplicate
        for title, line in [("zero prices", zero), ("these charges", witness)]:
            assert line == (f"Largest gain at {title} · 1 · #1(x) reporting #2(x) "
                            "(payoff 0 → 1)"), duplicate
        # All choices tie at zero, then every false report ties for a gain of one.
        trial(table, [[0] * 3] * 3, range(3), [0] * 3)
        trial(table, [[0, 1, 1], [1, 0, 1], [1, 1, 0]], range(3), [0] * 3)
        counts = Counter(trial(table, *data) for data in cases())
        print(f"Passed {sum(counts.values())} cases. Verified {counts[True]} truthful schedules "
              f"and {counts[False]} shortest cycles with maximum average gain. Checked the "
              "largest gain, its smallest achievable bound and the highest voluntary charges "
              "at that bound.")
        grids(table)
        example13()
