# Where the book stands

The 2011 edition has **93 numbered mathematical results** across Chapters 2–7. This count includes claims, lemmas, corollaries and theorems. A result in the checked column has a Lean proof of the version stated in the [theorem guide](README.md#theorem-guide) or a Lean counterexample. It does **not** necessarily hold as printed. The [result-by-result review](FINDINGS.md) separates counterexamples from extra assumptions and repaired proofs. The [reading review](READINGS.md) gives a question for each result. See the [proof notes](NOTES.md) for details.

| Chapter | Numbered results | Checked in Lean | Still open in this edition of the project |
|---|---:|---|---|
| 1 · Introduction | 0 | [Liability, bargaining and the clock auction](README.md#1-liability-and-bargaining) | — |
| 2 · Social choice | 13 | 2.1.1–5, 2.2.1–6, 2.2.8, 2.3.1 | — |
| 3 · Network flows | 5 | 3.3.1, 3.4.1–4 | — |
| 4 · Incentives | 36 | 4.2.1–23, 4.3.1–6, 4.4.1–3, 4.5.1–3, 4.6.1 | — |
| 5 · Efficiency | 16 | 5.1.1, 5.2.1–2, 5.3.1–2, 5.4.1–9, 5.5.1, 5.6.1 | — |
| 6 · Revenue | 21 | 6.2.1–8, 6.3.1, 6.5.1–12 | — |
| 7 · Demand | 2 | 7.2.1–2 | — |
| **Total** | **93** | **93** | **0** |

Definition 2.2.7 specifies the decisions used in 2.2.8. The three observations in §3.2 and the following examples are separate from the 93 results. There are also unnumbered arguments, interpretations, equations and references to other authors. Counting the numbered results does not measure how many pages have been formalized.

## Numbered examples

| Example | What has been checked |
|---|---|
| 1 | [Independent unit-interval values and the three-action contest](Vohra/FirstExample.lean) |
| 2 | [Unit flows and worker-job bijections](Vohra/Network/Assignment.lean) |
| 3 | [Compounded returns and minimum-cost routes](Vohra/Network/Returns.lean) |
| 4 | [Unit demand on the nonconvex type domain](Vohra/TypeExamples/UnitDemand.lean) |
| 5 | [Whole value square](Vohra/TypeExamples/Cycles.lean), [printed cycle](evidence/examples.txt) and [sharp six-report cycle](evidence/six.txt) |
| 6 | [Convex values on the unit interval](Vohra/TypeExamples/Cycles.lean) |
| 7–8 | [Limits of Roberts’s theorem](Vohra/Roberts/Examples.lean) |
| 9 | [Full interval and both price bounds](Vohra/TypeExamples/Jump.lean) and [checker run](evidence/examples.txt) |
| 10 | [Full demand rule and nonunique payments](Vohra/FullRationing/Dictator.lean) |
| 11 | [Whole simplex](Vohra/Simplex.lean), [least unavoidable gain](Vohra/Regret/Simplex.lean) and [checker run](evidence/examples.txt) |
| 12 | [Path independence without incentives](Vohra/TypeExamples/Parabola.lean) |
| 13 | [Interim and contingent charges](Vohra/Correlated/Example13.lean), [profitable lie](evidence/observed.txt) and [highest truthful prices](evidence/interim.txt), plus [three ways of collecting them and the effects of extra information](INTERPRETATION.md) |
| 14 | [Equal tie chances and the distribution of the maximum](Vohra/Polymatroid/Efficient.lean) |
