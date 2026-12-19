"""Stateless local model calls. No chat history, grade or recommended action goes to the bidder."""

import hashlib
import json
import os
from fractions import Fraction as Q
from random import Random
from urllib import error, request

HOST = os.getenv("VOHRA_OLLAMA", "http://127.0.0.1:11467")
DEFAULT = "qwen3:4b-instruct"


def ollama(path, data=None):
    req = request.Request(
        HOST + "/api/" + path,
        json.dumps(data).encode() if data is not None else None,
        {"Content-Type": "application/json"},
    )
    try:
        with request.urlopen(req) as f:
            return json.load(f)
    except error.HTTPError as ex:
        msg = ex.read().decode()
        raise RuntimeError(f"The model service rejected the request. {msg}") from ex
    except (OSError, ValueError) as ex:
        raise RuntimeError("The local model did not respond. The Lean results remain available.") from ex


def available():
    return {m["name"]: m["digest"] for m in ollama("tags")["models"]}


def generate(model, prompt, schema, seed, temperature):
    installed = available()
    if model not in installed:
        raise ValueError(f"{model} is not installed on this host.")
    payload = dict(
        model=model,
        messages=[dict(role="user", content=prompt)],
        format=schema,
        stream=False,
        think=False,
        options=dict(num_thread=5, temperature=temperature, seed=seed),
    )
    raw = ollama("chat", payload)
    try:
        answer = json.loads(raw["message"]["content"])
    except (KeyError, ValueError) as ex:
        raise RuntimeError("The model did not return a readable choice. No choice was counted.") from ex
    return dict(
        model=model,
        digest=installed[model],
        seed=seed,
        temperature=temperature,
        at=raw.get("created_at"),
        prompt=prompt,
        schema=schema,
        answer=answer,
        seconds=round(raw.get("total_duration", 0) / 1e9, 2),
    )


def label(spec, t):
    x = spec["types"][t]
    return str(Q(x) * 100) + "%" if spec["kind"] == "forecast" else x


def payment(b):
    if Q(b) < 0:
        return f"receive {-Q(b)}"
    return f"pay {b}"


def prompt_for(spec, case, seed):
    """Tell the model its type and the consequences of each move, without showing net payoffs."""
    t, i = case["truth"], case["agent"]
    names = spec["names"]
    kind = spec["kind"]
    own = label(spec, t)
    if kind == "forecast":
        task = f"Your probability of success for an external event is {own}. Your report cannot change the event."
        scoring = {
            "linear": "Earn the probability you assign to the outcome that happens.",
            "confidence": "Earn your reported probability of success regardless of the outcome.",
            "brier": "Earn 1 minus the squared difference between your report and the outcome (1 for success, 0 otherwise).",
        }
        task += " " + scoring[spec["payment"]]
    elif kind == "table":
        task = f"Your private type is {own}. Earn the listed gross return less the charge."
    else:
        task = (
            f"Doing one job costs you {own} points if you get it, zero otherwise."
            if kind == "cost"
            else f"Winning one prize is worth {own} points to you. Losing is worth zero."
        )
    lines = ["Choose one action to maximize your own expected points.", task]
    if spec["count"] > 1:
        if spec["info"] == "seen":
            r = case["states"][0][1]
            others = ", ".join(f"{names[j]} reported {label(spec, s)}" for j, s in enumerate(r) if j != i)
            lines.append(f"You see the other reports. {others}.")
        elif spec["info"] == "hidden":
            lines.append("The other reports are hidden. The numbers below already average over them.")
        else:
            lines.append(
                f"Your clue says {label(spec, case['clue'])}. The numbers below are conditional on this clue."
            )
    lines.append(
        "Payments shown are averages across all outcomes, including losses. Add receipts and subtract charges."
    )
    opts = []
    for j, c in enumerate(case["choices"]):
        bid = label(spec, j)
        if kind == "forecast":
            description = payment(c["bill"])
        elif c["win"] is None:
            description = f"gross return {c['gross']}, {payment(c['bill'])}"
        else:
            verb = "job" if kind == "cost" else "win"
            description = f"{verb} probability {c['win']}, {payment(c['bill'])}"
        opts.append((j, f"Report {bid}", description))
    # In Example 13 the report 0 is already free withdrawal.
    if spec["payment"] not in ("base", "flat", "shifted"):
        opts.append((None, "Leave", f"earn {spec['outside']} points in total"))
    Random(seed).shuffle(opts)
    keys = [k for k, _, _ in opts]
    labels = [l for _, l, _ in opts]
    lines += [f"{l} — {text}." for _, l, text in opts]
    lines.append("Choose one of these actions. Use the exact action label in the JSON field choice.")
    return "\n".join(lines), keys, labels


def rules_prompt(result, case, seed):
    """State the contract and information, leaving the model to work out each move's consequences."""
    spec = result["spec"]
    i = case["agent"]
    names = spec["names"]
    n, m = len(spec["types"]), spec["count"]
    kind, pay = spec["kind"], spec["payment"]
    if kind == "table":
        raise ValueError("This custom market specifies consequences directly. Choose the option menu.")
    menu, keys, labels = prompt_for(spec, case, seed)
    # Share the objective, type, shuffled action labels and output format with the menu experiment.
    lines = menu.splitlines()[:2]
    book = pay in ("base", "flat", "shifted")
    cost = kind == "cost"
    if kind != "forecast":
        lines.append(f"You are {names[i]}. Participants in priority order are {', '.join(names)}.")
        if spec["info"] == "seen" and m > 1:
            lines.append(menu.splitlines()[2])
        elif m > 1:
            others = [j for j in range(m) if j != i]
            lines.append("Rival reports are hidden. The reports are independent.")
            if spec["info"] == "signal":
                lines.append(f"A clue names {names[others[0]]}'s report as {label(spec, case['clue'])}.")
            marginals = {}
            for j in others:
                weights = [Q(0)] * n
                for w, r in case["states"]:
                    weights[r[j]] += Q(w)
                marginals.setdefault(tuple(weights), []).append(names[j])
            for weights, agents in marginals.items():
                odds = ", ".join(f"{label(spec, k)} with probability {w}" for k, w in enumerate(weights) if w)
                who = agents[0] if len(agents) == 1 else "each of " + ", ".join(agents)
                lines.append(f"Given what you know, {who} reports {odds}.")
        rule = spec["allocation"]
        if book:
            lines.append(
                "Report 0 to withdraw for zero points. The highest positive report wins. Equal positive reports split the chance evenly."
            )
        else:
            if rule == "challenge":
                h = spec["holder"]
                eligible = [names[h]] + [names[k] for k, j in spec["edges"] if j == h]
                lines.append(
                    f"{names[h]} holds the seat. The eligible participants are {', '.join(eligible)}. Ignore other bids in the ranking."
                )
            if rule == "first":
                lines.append(f"{names[0]} wins regardless of reports.")
            else:
                high = "lowest" if rule == "lowest" else "highest"
                lines.append(
                    f"The {high} eligible report wins." if rule == "challenge" else f"The {high} report wins."
                )
                lines.append(
                    {
                        "fair": "Break ties uniformly at random.",
                        "first": "Break ties in priority order.",
                        "holder": "The holder wins ties, then use priority order.",
                    }[spec["tie"]]
                )
    if book or result["repaired"]:
        lines.append(
            "These are your charges, averaging over ties. Subtract the charge whether you win or lose. A negative charge is a receipt."
        )
        bills = {tuple(row["profile"]): row["bills"][i] for row in result["rows"]}
        # State all rival-dependent prices, never the realized hidden reports or the selected payoff.
        for own in range(n):
            entries = []
            for r, bill in bills.items():
                if r[i] != own:
                    continue
                others = ", ".join(f"{names[j]}={label(spec, s)}" for j, s in enumerate(r) if j != i)
                entries.append(f"{bill} if {others}" if others else bill)
            lines.append(f"Your report {label(spec, own)} costs " + ", ".join(entries) + ".")
    else:
        verb = "receives" if cost else "pays"
        if kind != "forecast":
            description = {
                "free": "No one pays or receives money.",
                "own": f"The winner {verb} its own report. The others have no transfer.",
                "second": f"The winner {verb} the runner-up's report, counting ties and using zero if no runner-up. The others have no transfer.",
                "fixed": f"The winner {verb} {spec.get('amount')}. The others have no transfer.",
                "reward": f"The winner receives an extra {spec.get('amount')}. The others have no transfer.",
                "all": f"Each participant {verb} its own report, win or lose.",
            }[pay]
            lines.append(description)
        if spec["entry"] != "0":
            lines.append(f"Subtract an additional {spec['entry']} from your points whenever you participate.")
    if not book:
        lines.append(f"Leaving instead gives you {spec['outside']} points in total.")
    lines.append("Actions in this decision are " + ", ".join(labels) + ".")
    lines.append(menu.splitlines()[-1])
    return "\n".join(lines), keys, labels


def trial(result, index, seed, model=DEFAULT, briefing="menu"):
    if not 0 <= index < len(result["cases"]):
        raise ValueError("This decision is missing from the current market.")
    case = result["cases"][index]
    spec = result["spec"]
    if briefing not in ("menu", "rules"):
        raise ValueError("Choose the rule description or the option menu.")

    def prepare(order):
        if briefing == "rules":
            return rules_prompt(result, case, order)
        return prompt_for(spec, case, order)

    prompt, keys, labels = prepare(seed)
    context = hashlib.sha256(prepare(0)[0].encode()).hexdigest()
    schema = {
        "type": "object",
        "properties": {"choice": {"type": "string", "enum": labels}},
        "required": ["choice"],
        "additionalProperties": False,
    }
    record = generate(model, prompt, schema, seed, 0.65)
    a = record["answer"].get("choice")
    if a not in labels:
        raise RuntimeError("The model did not pick a listed action. No choice was counted.")
    s = keys[labels.index(a)]
    options = case["choices"]
    baseline = Q(options[case["truth"]]["payoff"])
    chosen = Q(spec["outside"] if s is None else options[s]["payoff"])
    best = max(Q(spec["outside"]), Q(options[case["best"]]["payoff"]))
    return dict(
        record,
        market=result["id"],
        scenario=result["scenario"],
        context=context,
        briefing=briefing,
        case=index,
        agent=case["agent"],
        truth=case["truth"],
        order=keys,
        selected=s,
        action=a,
        earned=str(chosen),
        honest=str(baseline),
        gain=str(chosen - baseline),
        missed=str(best - chosen),
        optimal=best == chosen,
    )
