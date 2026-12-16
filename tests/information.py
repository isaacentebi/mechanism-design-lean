"""Recompute the Example 13 comparisons from the actual full-market inputs."""

from fractions import Fraction as Q
from itertools import product

from profiles import ROOT, check, run


def read(name):
    path = ROOT / f"examples/13-{name}.txt"
    rows = [s.split() for s in path.read_text().splitlines() if s.strip()]
    agents, types, outcomes = labels = [r[1:] for r in rows[:3]]
    v = [[None] * len(types) for _ in agents]
    rule, bills = {}, {}
    for kind, a, b, *rest in rows[3:]:
        if kind == "value":
            v[agents.index(a)][types.index(b)] = list(map(Q, rest))
        else:
            assert kind == "rule"
            key = int(a), int(b)
            rule[key] = outcomes.index(rest[0])
            bills[key] = list(map(Q, rest[1:]))
    assert check(run(path), labels, v, rule, bills) == "efficient"
    return v, rule, bills


def compare(name, v, rule, bills, i):
    def profile(bid, rival):
        return (bid, rival) if i == 0 else (rival, bid)

    def net(t, bid, rival):
        r = profile(bid, rival)
        return v[i][t][rule[r]] - bills[r][i]

    def mean(t, bid, q):
        return q * net(t, bid, 1) + (1 - q) * net(t, bid, 2)

    for b, price in enumerate([0, Q(1, 4), Q(5, 4)]):
        assert sum(bills[profile(b, s)][i] for s in (1, 2)) / 2 == price
        for t in range(3):
            assert mean(t, t, Q(1, 2)) >= max(0, mean(t, b, Q(1, 2)))
    assert min(net(t, t, s) for t, s in product((1, 2), repeat=2)) == (
        Q(-1, 4) if name == "flat" else 0)
    if name == "flat":
        return

    d = Q(1, 4) if name == "shifted" else 0
    for pct in range(101):
        q = Q(pct, 100)
        assert mean(2, 1, q) - mean(2, 2, q) == d * (2*q - 1)
        assert all(mean(t, t, q) >= mean(t, b, q)
                   for t, b in product(range(3), repeat=2)) == (d == 0 or q <= Q(1, 2))

    # A clue says "low" with probabilities a and b under rival bids 1 and 2.
    # All nine responses include the possibility of exit after either clue.
    for a, b in product([Q(j, 20) for j in range(21)], repeat=2):
        for t in range(3):
            def gain(low, high):
                return sum(p * (net(t, low, s) - net(t, t, s)) +
                           (1-p) * (net(t, high, s) - net(t, t, s))
                           for s, p in enumerate((a, b), 1)) / 2
            best = max(gain(*act) for act in product(range(3), repeat=2))
            assert best == (d * abs(a-b) / 2 if t == 2 else 0)
            if t == 2:
                assert gain(1 if a > b else 2, 1 if a < b else 2) == best
                if i == 1 and name == "shifted" and b == 1-a and a in (Q(1, 2), Q(3, 4), 1):
                    print(f"{int(a*100)}% correct in either state · gain {best} per auction")
    if i == 1 and name == "shifted":
        print("\nPayoff after a clue, for a bidder worth 2 with shifted bills")
        print("Chance of rival bid 1     Bid 2     Bid 1     Gain from switching")
        for pct in range(0, 101, 25):
            q = Q(pct, 100)
            x, y = mean(2, 2, q), mean(2, 1, q)
            print(f"{str(pct)+'%':<26}{str(x):<10}{str(y):<10}{y-x}")


if __name__ == "__main__":
    print("Value of seeing a clue before bidding, for a bidder worth 2 with shifted bills")
    print("The rival is initially equally likely to bid 1 or 2.")
    markets = {name: read(name) for name in ("base", "shifted", "flat")}
    for name, market in markets.items():
        assert market[:2] == markets["base"][:2]
        for i in (0, 1):
            compare(name, *market, i)
    print("\nAll three tables give the same allocation and average bills.")
    print("With a hidden fair rival, all three pass honesty and participation in expectation.")
    print("Verified both bidders, 101 beliefs and all nine responses to each of 441 binary")
    print("clue distributions under the base and shifted bills, using exact fractions.")
