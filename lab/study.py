"""Repeat model choices for every order of the available actions, keeping the decision fixed."""

import json
from itertools import count
from math import factorial
from random import Random
from sys import argv, stderr

from .grade import grade
from .models import trial

MODELS = ["qwen3:0.6b", "qwen3:4b-instruct"]


def balanced(n, repetitions):
    """Choose seeds using order alone, before reading any model response."""
    visited = {}
    seeds = []
    for seed in count(20261217):
        order = list(range(n))
        Random(seed).shuffle(order)
        key = tuple(order)
        if visited.get(key, 0) < repetitions:
            visited[key] = visited.get(key, 0) + 1
            seeds.append(seed)
            if len(seeds) == factorial(n) * repetitions:
                return seeds


def experiments():
    auction = dict(kind="value", payment="shifted")
    job = dict(kind="cost", count=2, types=["1", "4", "5"], payment="own")
    for name, spec, truth, rival, repair in [
        ("hidden", dict(auction, info="hidden"), 2, None, False),
        ("low", auction, 2, 1, False),
        ("high", auction, 2, 2, False),
        ("repaired", auction, 2, 1, True),
        ("own", job, 0, 2, False),
        ("second", dict(job, payment="second"), 0, 2, False),
    ]:
        result = grade(spec, repair)
        j = next(
            j
            for j, c in enumerate(result["cases"])
            if c["agent"] == 1 and c["truth"] == truth and (rival is None or c["states"][0][1][0] == rival)
        )
        yield name, result, j, balanced(4, 1) if truth == 0 else balanced(3, 2)


if __name__ == "__main__":
    conditions = list(experiments())
    for model in MODELS:
        for name, result, j, seeds in conditions:
            for seed in seeds:
                record = trial(result, j, seed, model, "rules" if "--rules" in argv else "menu")
                print(json.dumps(dict(record, condition=name), ensure_ascii=False), flush=True)
            print(model, name, len(seeds), file=stderr, flush=True)
