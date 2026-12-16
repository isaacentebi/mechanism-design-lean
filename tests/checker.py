"""Cross-check the built CLI by enumerating report permutations with exact fractions."""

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


def trial(path, values, allocation, prices):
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

    # Every permutation is a collection of cycles. Any single cycle can be
    # completed to a permutation by leaving all other types at the truth.
    possible = all(
        sum(u[i][j] - u[i][i] for i, j in enumerate(perm)) <= 0
        for perm in permutations(types)
    )
    actual, success, proposed = output.partition("Honesty is possible")
    assert bool(success) == possible, output
    assert amounts(actual.splitlines()[0]) == prices, output
    assert ("Honesty is optimal" in actual) == honest(prices), output
    assert ("Every type gets at least zero" in actual) == willing(prices), output

    lies = re.findall(
        r"Type t(\d+) gets (\S+) by telling the truth and (\S+) by reporting t(\d+)\. "
        r"The lie gains (\S+)\.", actual
    )
    assert bool(lies) == (not honest(prices)), output
    for i, truth, lie, j, change in lies:
        i, j = int(i), int(j)
        assert Q(change) == gain(i, j, prices) > 0, output
        assert Q(truth) == u[i][i] - prices[i] and Q(lie) == u[i][j] - prices[j], output
    for i, utility, change in re.findall(
        r"Type t(\d+) gets (\S+) when truthful and gains (\S+) by opting out", actual
    ):
        i = int(i)
        assert Q(utility) == u[i][i] - prices[i] == -Q(change) < 0, output

    if possible:
        p = amounts(proposed)
        assert len(p) == len(types) and honest(p), output
        assert ("Every type gets at least zero" in proposed) == willing(p), output
    else:
        reports = output.split("Reports · ")[1].splitlines()[0]
        moves = [int(i) for i in re.findall(r"t(\d+)", reports)]
        weight, total = re.search(
            r"Cycle cost (\S+)\. The gains add to (\S+) at any prices", output
        ).groups()
        assert len(moves) > 1 and moves[0] == moves[-1], output
        actual_gain = sum(gain(i, j, prices) for i, j in zip(moves, moves[1:]))
        assert actual_gain == Q(total) == -Q(weight) > 0, output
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


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        counts = Counter(trial(Path(tmp) / "table.txt", *data) for data in cases())
    print(f"Passed {sum(counts.values())} cases. Verified {counts[True]} schedules "
          f"and {counts[False]} negative cycles.")
