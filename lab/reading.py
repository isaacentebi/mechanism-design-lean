"""Two ways to propose a reading. Neither gets to assert the economic verdict."""

from .english import interpret
from .market import number
from .models import DEFAULT, generate

EXAMPLES = {
    "work": (
        "Work bids",
        "Two bots compete for one job. Each has a private cost of 1, 4 or 5 points. The lowest quote wins and is paid its own quote. Split ties fairly. Both see the other quote.",
    ),
    "capital": (
        "Capital",
        "Two agents compete for capital. Each values it at 2, 5 or 9. The highest report wins without paying. The first agent wins ties. Bids are sealed and values equally likely.",
    ),
    "challenge": (
        "Challenge rights",
        "A, B and C value one seat at 1, 3 or 6 points. A holds the seat. B can challenge A. C can challenge B. A can challenge C. The highest eligible bid wins and pays the second-highest eligible bid. The holder wins ties. All bids are visible.",
    ),
    "leader": (
        "Leadership",
        "Two bots compete for leadership. Each values control at 1, 3 or 6. The incumbent always wins, regardless of report. Neither pays anything.",
    ),
    "forecast": (
        "Forecasts",
        "A model reports a 20%, 60% or 80% chance of success. Pay the probability it gives to the outcome that actually happens.",
    ),
    "auction": ("Example 13", "Vohra Example 13 with shifted bills. The rival bid is visible."),
    "wrong": (
        "Reversed bids",
        "Two workers have private costs of 1, 3 or 5. The highest quote wins and is paid its own quote. Ties are random. Both see the other quote.",
    ),
}


def reading(text):
    if not isinstance(text, str) or not text.strip():
        raise ValueError("Describe who competes, what they report and how the outcome is paid.")
    if text.lstrip().startswith("agents ") and "\ntypes " in text:
        return dict(spec=dict(kind="table", table=text), notes=[], questions=[], method="table")
    r = interpret(text)
    r["method"] = "English"
    return r


_FIELDS = {
    "kind": ["value", "cost", "forecast"],
    "allocation": ["highest", "lowest", "first", "score"],
    "payment": ["own", "second", "free", "fixed", "reward", "all", "confidence", "brier", "linear"],
    "tie": ["fair", "first"],
    "info": ["hidden", "seen", "signal"],
}
_PROMPT = """Extract a proposed single-decision economic model. Only use information stated in the description.
Use unknown for an unspecified category, 0 for an unknown count and empty strings for missing numbers.
kind: cost = a worker's private cost of doing a job, even if they receive payment. value = private benefit of winning the prize or seat. forecast = probability of an independent event.
count is the number of participants. types is the exact comma-separated list of possible values, costs or probabilities. No continuous ranges.
allocation: highest or lowest report wins. first = incumbent always wins. score = forecast.
payment: own = winner pays their bid for value or receives their quote for cost. second uses runner-up report. free = no money. fixed = fixed price or wage. reward = winner receives cash plus private benefit. all = each pays own bid even if losing. confidence earns the predicted probability. brier earns one minus squared error. linear earns the probability assigned to the realized outcome.
amount is a fixed price, wage or bonus. entry is a fee paid even if losing. outside is the payoff from declining.
tie: fair = uniform, first = first participant wins ties. info: seen = know rival reports before choosing, hidden = simultaneous, signal = noisy binary clue. accuracy is probability the clue is correct.
Use percentages or exact fractions. Put any essential unmodeled incentive or missing fact in gap as one short English question. Otherwise leave gap empty. Do not solve the game.
Example: "Three bots have costs 2 or 5 for doing the task. The lowest quote gets paid its bid." means cost, 3, 2 and 5, lowest, own.
Example: "Two agents bid for capital worth 4 or 7. The high bid pays the other offer." means value, 2, 4 and 7, highest, second.
Description follows.
"""


def ai_reading(text, model=DEFAULT):
    direct = reading(text)
    if direct["method"] == "table" or direct["spec"].get("payment") in ("base", "flat", "shifted"):
        return direct
    props = {k: dict(type="string", enum=values + ["unknown"]) for k, values in _FIELDS.items()}
    props["count"] = dict(type="integer")
    for k in ("types", "amount", "entry", "outside", "accuracy", "gap"):
        props[k] = dict(type="string")
    schema = dict(type="object", properties=props, required=list(props), additionalProperties=False)
    rec = generate(model, _PROMPT + text, schema, 148, 0)
    return combine(direct, rec["answer"], model)


def combine(direct, answer, model):
    """A model can propose a missing term, never quietly replace an explicit one."""
    spec = dict(direct["spec"])
    notes, questions = list(direct["notes"]), list(direct["questions"])
    changes = []
    conflicts = {}
    for k, v in answer.items():
        if (
            k not in (*_FIELDS, "count", "types", "amount", "entry", "outside", "accuracy")
            or v in ("unknown", "", None)
            or (k == "count" and not v)
        ):
            continue
        try:
            if k == "types":
                v = [str(number(x)) for x in v.split(",")]
            elif k != "count" and k not in _FIELDS:
                v = str(number(v))
        except ValueError:
            continue
        if k in spec:
            if spec[k] != v:
                conflicts[k] = v
        elif k in ("entry", "outside") and v == "0":
            continue
        elif k != "amount" or answer.get("payment") in ("fixed", "reward"):
            changes.append(k)
            spec[k] = v
    if answer.get("gap", "").strip() and answer["gap"].strip() not in questions:
        questions.append(answer["gap"].strip())
    if conflicts:
        for field in conflicts:
            notes.append(
                f"The AI suggested {field} = {conflicts[field]}. Kept the original reading of {spec[field]}."
            )
    elif not changes and not questions:
        notes.append("The model found no conflicting terms. You can still edit the reading.")
    return dict(
        spec=spec,
        questions=questions,
        notes=notes,
        method=model,
        suggested=changes,
        direct=direct["spec"],
        conflicts=conflicts,
    )
