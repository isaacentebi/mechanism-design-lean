# Incentive Lab

Give the grader one decision, who can make it, what they know and what each outcome is worth. It computes the best report, the payoff from walking away and the value lost to a better allocation. It can also ask a local language model to make the same choice.

## Try it

From the [Lean project](README.md#repeat-the-verification) with Python 3.10 or later, run

```sh
lake build
python3 -m lab
```

Open [the grader](http://127.0.0.1:8796/#work). The web service uses the Python standard library and the compiled Lean checker. Set `VOHRA_PORT` to change its port. No model is needed for the examples, ordinary English reader, editor, saved trials or proofs.

Try this description.

> Two workers have private costs of 1, 4 or 5 points. The lowest quote gets the job and receives their own quote. Split ties fairly. Each worker sees the other quote.

A worker whose cost is 1 sees a rival quote of 5. Reporting 1 wins and pays the worker 1, leaving zero profit. Reporting 4 wins and leaves **3**. Reporting 5 ties and leaves an expected **2**. Leaving earns zero. The best deviation is 4.

Change to the [runner-up payment](http://127.0.0.1:8796/#second). Winning outright now pays 5. Both 1 and 4 earn **4**. Honesty is optimal, but a different report can tie it.

| Try | What to inspect |
|---|---|
| [Visible bid](http://127.0.0.1:8796/#low) | In a variant of Example 13 a type worth 2 can gain ¼ by bidding 1 against 1. |
| [Hidden bid](http://127.0.0.1:8796/#hidden) | The same lie loses ¼ against 2, so the two effects cancel with equal probabilities. |
| [Noisy clue](http://127.0.0.1:8796/#auction) | Choose a 75% accurate clue about the rival and observe a gain of ⅛ after the low clue, or 1/16 before getting the clue if the bidder can condition the report on it. |
| [Reversed bids](http://127.0.0.1:8796/#wrong) | Giving the job to the highest cost report can defeat every payment scheme. Inspect the cycle and the best attainable bound. |
| [Challenge rights](http://127.0.0.1:8796/#challenge) | Change the holder or open a direct challenge. The best excluded candidate can create a welfare loss even when nobody gains by lying. |
| [Forecasts](http://127.0.0.1:8796/#forecast) | With a private belief of 60%, reporting 80% earns 1/25 more under the linear score. The quadratic score rewards honesty. |

## Check a JSON specification

Run `lake build` once. The [JSON command](lab/check.py) needs only Python and the built checker. It accepts a single object on standard input or via `python3 -m lab.check --file spec.json`.

```sh
echo '{"kind":"value","types":[1,2],"payment":"free"}' | python3 -m lab.check
```

Four of eight decisions reward a lie. Change `free` to `second` and all eight pass. Use `kind: "cost"` for procurement, or try `{"kind":"forecast","types":["20%","60%","80%"],"payment":"brier"}`. For a custom mechanism use `{"kind":"table","table":"..."}` with the full [profile table](examples/challenge.txt) as a JSON string.

A completed check exits 0 and prints one JSON object with `ok: true`, even when a test fails. Invalid input or a missing checker returns a nonzero exit code and `{"ok":false,"error":"..."}`.

- `verdicts` reports `pass`, `fail` or `unresolved` for truthfulness, participation and efficiency. An optional `"error":"0.5"` applies the bounds below. The grader calls an unresolved interval `uncertain` in `bounds`.
- `failing_cases` counts profitable lies at the supplied values under the selected information. `exploit` gives the largest such gain, even if the error bounds leave it unresolved. Agent and type indices start at zero in the normalized `spec`.
- `cycle`, `min_regret` and `repairable` refer to the full allocation with rival reports fixed. The first three rows of Lean’s minimum-regret charge schedule appear in `repair_sample`, including when exact repair is impossible.

## Read the assumptions before the grade

The [English reader](lab/english.py) recognizes a finite set of bidding, assignment, leadership and forecasting rules. It can leave questions open. The optional [AI reader](lab/reading.py) proposes fields for review. The editor is the place to correct an interpretation. A new interpretation can yield a different theorem. A passing result says nothing about a consequence, action or observation missing from the table.

- Each agent maximizes expected points, values are private and the utility of an outcome is its value minus the bill. A negative bill is a payment to the agent. Entry fees apply even on a loss. Leaving has the specified fixed payoff. A tie lottery uses its expected bill and value.
- A value contest assigns one prize. A cost contest assigns one job. Each possible sole recipient is an alternative in the efficiency check, including a challenger excluded by the current rules. A challenge is one decision with the incumbent and their direct challengers. There is no model here for the value of future control.
- With visible reports the grader checks every fixed rival profile. The same inequalities test dominant-strategy honesty even if reports are submitted simultaneously. With hidden reports it averages over independent truthful rivals drawn from the displayed common prior. With a clue, the first other participant in list order is the subject. An incorrect signal is uniform among the other reports with positive prior probability. Zero-probability observations are skipped.
- In the [book schedules](INTERPRETATION.md#one-auction-three-ways-to-collect), 0 is an available report with zero prior mass. The full-profile calculation still checks every listed type. Average participation and participation at every profile are different tests.
- A forecast concerns an external binary event unaffected by the report. The reward calculation uses the forecaster’s own belief. It cannot certify calibration. The welfare comparison is between scoring columns.
- Efficiency compares total gross participant value at the truthful profile, without transfers. Participation compares truth with exit. A profitable deviation need not be the best action when exit is possible. No test here establishes resistance to coalitions or behavior in a repeated game.

The grader can also read a full table such as [the challenge example](examples/challenge.txt). Inputs use integers, finite decimals, fractions or percentages in the editor. The generated Lean input uses rational numbers. The number of full profiles is the number of types raised to the number of agents.

## What Lean checks

The [compiler](lab/market.py) builds an explicit table and normalizes utility by the outside payoff. The [grader](lab/grade.py) supplies that table and a list of weighted cases to `checkIC --profiles-json`. The [Lean program](Main.lean) checks the finite inequalities and computes the maximizing reports. Python checks the payoff breakdown against the returned numbers. The interface displays one example at a time and exports the decision table, the conditional cases and their results.

For a fixed allocation, asking for replacement bills solves the full dominant-strategy problem with unrestricted transfers. A negative cycle means that every bill schedule admits a profitable unilateral deviation somewhere. It need not identify the same person under different bills. The [sharp bound](Vohra/Regret/Report.lean) gives the smallest possible worst deviation gain. Even with a positive bound, a particular prior can still make honest reporting optimal on average.

If each expected value may be wrong by at most ε, the [comparison bounds](Vohra/Interpretation/Fit.lean) allow 2ε for a change of report, ε for known exit and 2ε per person for a change of outcome. The app applies these bounds to the largest differences. They hold with fixed bills, available options, observations and probability weights. An interval crossing zero leaves the strict gain unresolved.

The [proof notes](NOTES.md#extensions-for-the-incentive-lab) distinguish the formal results from the translation, numerical inputs and real behavior. Lean does not prove that the English reader captured the proposal, that the model believes the given probabilities or that a bot acts in its own interest.

## Watch a model choose

The [saved trials](http://127.0.0.1:8796/#study) include the complete prompt, answer, model digest, seed and payoff for 384 decisions. For Qwen3 4B on the job above, **5 of 24** choices were optimal when shown an option menu, compared with **22 of 24** when given the rules. Both formats rewarded exactly the same actions. The model beat honest reporting 24 times in the first format and 23 times in the second. These are counts on fixed prompts and orders, with no inference about other tasks or model versions.

For fresh choices, use a local Ollama installation with `qwen3:0.6b` and `qwen3:4b-instruct`. With an existing Ollama service on the usual local port, run

```sh
ollama pull qwen3:0.6b
ollama pull qwen3:4b-instruct
export VOHRA_OLLAMA=http://127.0.0.1:11434
python3 -m lab
```

The lab’s default model URL is `http://127.0.0.1:11467`. To repeat the order-balanced experiment against the configured service, run `python3 -m lab.study > menu.jsonl` and `python3 -m lab.study --rules > rules.jsonl`. Compare with [the menu records](trials/decisions.jsonl) and [the rule records](trials/rules.jsonl). Each job condition uses all 24 orderings once per model. Each auction condition uses all six orderings twice. The output alphabet is the list of available actions, including exit. Model responses may vary on another machine.

`bash tests/verify.sh` regrades the saved decisions without calling a model. The optional [browser test](tests/lab-ui.mjs) uses `playwright-core` and Chromium. Run `node tests/lab-ui.mjs http://127.0.0.1:8796`, setting `CHROMIUM` to the executable if needed. Add `--models` to make live model calls.
