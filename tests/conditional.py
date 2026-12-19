"""Checked wire contract for checkIC --profiles-json, including all current markets."""

import json
import random
import subprocess
import tempfile
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

import profiles as p

cmd = [p.ROOT / ".lake/build/bin/checkIC", "--profiles-json"]


def run(*files):
    b = subprocess.run([*cmd, *files], capture_output=True, check=True)
    assert not b.stderr and b.stdout.count(b"\n") == 1
    return json.loads(b.stdout)


def reject(*files):
    b = subprocess.run([*cmd, *files], capture_output=True)
    assert b.returncode and not b.stdout and b.stderr and b"PANIC" not in b.stderr, (b.stdout, b.stderr)


def check(path, w, randomness, case):
    v, choice, charge, labels, *_ = case
    I, T, K = range(len(v)), range(len(v[0])), range(len(v[0][0]))
    rows = list(product(T, repeat=len(I)))
    rule = dict(zip(rows, choice, strict=True))
    prices = dict(zip(rows, charge, strict=True))
    p.trial(path, randomness, *case)

    def payoff(r, i, t, s):
        q = p.change(r, i, s)
        return v[i][t][rule[q]] - prices[q][i]

    beliefs = []
    rows_txt = []
    for i, t in product(I, T):
        for count in (1, 3, 7):
            rivals = randomness.choices(rows, k=count)
            weights = [randomness.randint(0, 200000) for _ in rivals]
            weights[-1] += 1
            prob = [Q(w, sum(weights)) for w in weights]
            expected = [sum(a * payoff(r, i, t, s) for a, r in zip(prob, rivals)) for s in T]
            top = max([t, *T], key=expected.__getitem__)
            beliefs.append({"payoffs": [str(e) for e in expected], "best": top})
            rows_txt.append(
                " ".join([str(i), str(t), *[x for a, r in zip(prob, rivals) for x in (str(a), *map(str, r))]])
            )
    w.write_text("\r\n\r\n".join(rows_txt))
    z = run(path, w)
    assert set(z) == {"lie", "exit", "improvement", "cycle", "limit", "repair", "beliefs"}
    assert z["beliefs"] == beliefs
    best, lie = Q(0), None
    out = imp = None
    for r in rows:
        for i, t in enumerate(r):
            u = payoff(r, i, t, t)
            if out is None and u < 0:
                out = {"agent": i, "profile": list(r)}
            for s in T:
                gain = payoff(r, i, t, s) - u
                if gain > best:
                    best, lie = gain, {"agent": i, "profile": list(r), "report": s}
        totals = [sum(v[i][t][a] for i, t in enumerate(r)) for a in K]
        if imp is None and max(totals) > totals[rule[r]]:
            imp = {"outcome": totals.index(max(totals)), "profile": list(r)}
    assert (z["lie"], z["exit"], z["improvement"]) == (lie, out, imp)
    bound, caps, wit = p.optimum(v, rule)
    assert z["limit"] == str(bound)
    assert z["repair"] == [{"profile": list(r), "charges": list(map(str, caps[r]))} for r in rows]
    if not wit:
        assert z["cycle"] is None
    else:
        rr, i, length = wit
        c = z["cycle"]
        assert set(c) == {"profile", "agent", "reports", "cost"}
        r = tuple(c["profile"])
        assert c["agent"] == i and p.change(r, i, 0) == rr
        path = c["reports"]
        assert len(path) == length + 1 and r[i] == path[0] == path[-1]
        assert len(set(path[:-1])) == length
        u = sum((payoff(r, i, a, a) - payoff(r, i, a, b) for a, b in zip(path, path[1:])), Q(0))
        assert u == -bound * length and str(u) == c["cost"]
    return len(beliefs)


with tempfile.TemporaryDirectory() as work:
    path, w = Path(work) / "market.txt", Path(work) / "beliefs.txt"
    rng = random.Random(236)
    n = 0
    count = 0
    for count, case in enumerate(p.cases(), 1):
        n += check(path, w, rng, case)
    print(f"JSON and text independently verified on {count} markets with {n} random conditional decisions.")
    ex = p.ROOT / "examples/13-shifted.txt"
    reject()
    reject(ex, w, w)
    errors = [
        "x",
        "-1 0 1 1 1",
        "3 1 1 0 1",
        "1 4 1 0 0",
        "0 0 1 0 4",
        "0 0 1 -1 0",
        "0 0",
        "0 0 1 1",
        "1 2 1/2 0 0",
        "1 2 -1/2 0 0 3/2 1 0",
        "0 0 1/0 1 1",
        "1 2 1/2 0 0 0 1 1",
        "0 0 1.0 0 0",
        "1 0 1/2 1 1 1/2 2 0 1",
        "0 0 1 1 0\n1 2 1 1 1\n2 1 1 1 1",
    ]
    for case in errors:
        w.write_text(case)
        reject(ex, w)
    w.write_text("   \n\t")
    assert run(ex) == run(ex, w)
    print(
        f"Rejected {len(errors)} malformed beliefs and two incorrect CLI calls. Blank beliefs match omitted beliefs."
    )
    z = 10**100
    w.write_text(
        f"1 2 {z + 1}/{2 * z} 1 0 {z - 1}/{2 * z} 2 0\n1 2 {z - 1}/{2 * z} 1 0 {z + 1}/{2 * z} 2 0\n1 2 1/2 1 0 1/2 2 0"
    )
    assert run(ex, w)["beliefs"] == [
        {"best": 1 if x > 0 else 2, "payoffs": ["0", str(Q(z + x, 4 * z)), "1/4"]} for x in (1, -1, 0)
    ]
    print("Distinguished changes in the prior smaller than 10^-100 from a true tie.")

    def malformed(file, error):
        result = subprocess.run([*cmd, file], capture_output=True, text=True)
        assert not result.stdout and result.returncode and error in result.stderr

    p.run = malformed
    print("Rejected", p.malformed(path), "malformed market descriptions.")
    sizes = (1024, 32768)
    for n in sizes:
        w.write_text("1 2" + f" 1/{n} 1 1 1/{n} 2 2" * (n // 2))
        assert run(ex, w)["beliefs"] == [{"best": 2, "payoffs": ["0", "1/4", "1/4"]}]
    print("Large belief rows passed.", sizes)
