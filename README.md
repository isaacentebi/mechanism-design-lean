# Mechanism design in Lean 4

**Can prices make telling the truth pay best?** For Vohra’s Example 11, the answer is no. With no charges, type **z** earns **2** by being honest and **3** by claiming **x**. Raise the price of x by 1 and that lie stops paying. Now type **x** gains **2** by claiming **y**.

[Read the checker’s actual output](evidence/examples.txt) · [See the changed prices](evidence/changed-prices.txt) · [Read the proof notes](NOTES.md) · [Check the axioms](evidence/axioms.txt)

This is a formalization of the core results of Rakesh V. Vohra, *Mechanism Design: A Linear Programming Approach* (Cambridge University Press, 2011). Page numbers refer to the printed edition. The theorem table gives the exact scope of the completed work.

## What the checker found

| Book example | Types checked | Result |
|---|---|---|
| [11, p. 71](examples/11.txt) | Three vertices of the simplex | Every pair passes. The three reports z → x → y → z have total gain **3** under any charges. |
| [5, p. 50](examples/5.txt) | Three types on the printed cycle | Every pair passes. The cycle has cost **−1/12**. At zero prices, (1,0) gains **1/3** by claiming (0,1). |
| [9, p. 65](examples/9.txt) | One representative of each of the two valuation regions | Charges **0 and 1/2** work. Every type gets at least zero. Zero charges work too. |

Each arrow is a separate choice by a possible true type. The arrows do **not** describe one person lying repeatedly. Adding up the gains cancels each charge exactly once. A positive total proves that at least one of those lies pays, even if charges can be arbitrary real numbers. An individual lie can stop paying when prices change.

The two failures on finite subsets also rule out truthful prices on the original larger domains. A passing test by itself covers only the types tested. Example 9 has just two distinct valuation and allocation rows. Example 5 uses risk-neutral expected values for the listed lotteries. Example 11 uses the columns of the book’s matrix as the three true types.

## Run it

With Lean’s Elan toolchain manager installed, the project pins Lean and Mathlib to v4.37.0.

```sh
lake update
lake build
lake exe checkIC
lake exe checkIC examples/11.txt 1 0 0
lake env lean Audit.lean
```

For another table, the first line names the outcomes. Each following line gives a type name, the outcome that report receives, then that true type’s value for **every** outcome in header order. Use distinct names without spaces. Use integers or fractions like 1/3. Optional charges follow the filename in type order. A charge is paid by the agent. A negative charge is money received.

```text
a b c
x a 2 3 0
y b 0 2 3
z c 3 0 2
```

The checker handles one agent holding the other agents’ reports fixed. For dominant strategies the condition must hold for **every** agent and **every** such setting. Ties count as honest. The participation check compares truthful utility with an outside option of zero. It does not impose a budget, restrict transfers or infer values from an allocation alone.

[The proof](Vohra/IC/Checker.lean) covers the exact rational computation on typed tables and the resulting real-number claims. Parsing names, transcribing the PDF, displaying the answer and compiling Lean to machine code are outside the mathematical proof. Lean also evaluates the three [example answers](Vohra/Examples.lean) in its kernel. The [audit](Audit.lean) prints the dependencies of the main results. The only permitted foundational axioms here are propositional extensionality, classical choice and quotient soundness.

## Theorem guide

In the assumptions column, **quasilinear** means that payoff is private value minus the charge. **Truthful** means that honesty is weakly optimal. **Implementable** means that some unrestricted real charges make the rule truthful. Statements about a single report table hold with the other reports fixed. No prior or independence assumption is needed for dominant strategies. Each linked source puts an English sentence beside the main proof.

| Chapter | Theorem | What Lean proves | Assumptions | Status |
|---|---|---|---|---|
| 3 | [§3.2](Vohra/Network/Flow.lean) | Net demands sum to zero, and adding a cycle preserves balance whenever the new flow respects the bounds. | Finite directed network, real arc flows and bounds, repeated traversals counted | Proved |
| 3 | [3.3.1](Vohra/Network/Decomposition.lean) | Summing shipments fixes the arc flows uniquely, and every nonnegative flow can be split into simple supply-to-demand paths and simple cycles meeting its balances. | Finite network, real nonnegative flows, zero on missing arcs | Proved |
| 3 | [3.4.1](Vohra/Network/Extreme.lean) | Every extreme unit flow sends one unit along a simple path and is zero or one on every arc. | Finite directed network, distinct endpoints, nonnegative real flows, no capacities | Proved |
| 3 | [3.4.2](Vohra/Network/Finite.lean) | A simple path cheapest among all walks exists exactly when no negative loop lies on a possible source-to-sink walk. | Finite directed network, real costs per ordered pair, at least one route | Corrected and proved |
| 3 | [§3.4 duality](Vohra/Network/Duality.lean) | A cheapest path, a cheapest unit flow and the greatest feasible price difference attain the same value. | Finite directed network, real costs per ordered pair, reachable sink, no negative cycles anywhere, nonnegative flow, no capacities | Proved |
| 3 | [Equation 3.1](Vohra/Network/Finite.lean) | A system of arc upper bounds on price differences has a solution exactly when no directed cycle costs less than zero. | Finite directed graph, real costs per ordered pair, even if disconnected | Proved |
| 3 | [3.4.3](Vohra/Network/Paths.lean) | Distances from a source give feasible prices, and any feasible price rise lies between minus the reverse distance and the forward distance. | Strong connectivity, real costs per ordered pair, no negative finite cycle, distances taken as infima | Proved |
| 3 | [3.4.4](Vohra/Network/Paths.lean) | Finite walk costs from a fixed source to each vertex have real infima exactly when no finite cycle has negative cost. | Strongly connected directed network of any size, real costs per ordered pair | Proved |
| 4 | [4.2.1, Rochet](Vohra/IC/Basic.lean) | A direct allocation is implementable in dominant strategies exactly when no agent has a negative type cycle at any fixed reports of the others. | Any agents, common nonempty type space of any size, quasilinear, private values | Proved |
| 4 | [§4.4, cyclic monotonicity](Vohra/IC/Basic.lean) | An allocation is implementable exactly when the sum of each successive type’s value advantage for its assigned outcome over the preceding type is nonnegative around every finite loop. | Any private-value table, quasilinear | Proved |
| 4 | [4.2.2](Vohra/IC/Reporting.lean) | Implementation is possible exactly when no report lottery preserving equal type frequencies raises total gross value. | Finite private types, quasilinear, risk-neutral lotteries, nonnegative matrix with each row and column summing to one | Corrected and proved |
| 4 | [4.2.3](Vohra/IC/Revenue.lean) | Truthful payments are prices for outcomes, and the assigned outcome is a best choice on that menu. | Quasilinear, every outcome offered, truthful charges | Proved |
| 4 | [4.2.4](Vohra/IC/Revenue.lean) | Implementation is possible exactly when the value differences defining each outcome arc are bounded below and the outcome graph has no negative finite cycle. | Quasilinear, every outcome offered, arbitrary type and outcome spaces | Proved |
| 4 | [4.2.5](Vohra/IC/Ordered.lean) | A rule is implementable exactly when higher types never get smaller allocations. | Linearly ordered types and outcomes, quasilinear, higher types value every strict allocation increase strictly more | Proved |
| 4 | [4.3.1](Vohra/IC/Revenue.lean) | All truthful prices differ only by a constant exactly when forward and reverse shortest distances add to zero for every pair of outcomes. | Quasilinear, implementable, all outcomes offered, distances are infima | Proved |
| 4 | [4.3.3](Vohra/IC/Revenue.lean) | Truthful prices differ only by a constant if every split of the outcomes has a cross-pair with zero round-trip edge cost. | Quasilinear, all outcomes offered, real outcome bounds for an implementable rule | Proved |
| 4 | [4.3.4](Vohra/IC/Connected.lean) | Two truthful payment schedules for the same allocation differ by a constant. | Connected type space, finite offered outcomes, onto rule, continuous private value for each outcome, quasilinear | Proved |
| 4, 6 | [Equation 6.16](Vohra/IC/Envelope.lean) | Truth is optimal exactly when allocation never falls and price equals type times allocation less the integral of allocation from a reference type and less that type’s truthful payoff. | Real interval containing the reference type, linear private value, quasilinear, risk neutrality for expected quantities | Proved |
| 4 | [Finite checker](Vohra/IC/Checker.lean) | The checker gives truthful charges or a negative cycle ruling out every real price schedule and identifies a profitable listed report at any supplied rational charges. | Finite private types, rational values, quasilinear, risk neutrality for expected values | Proved and run |
| 4 | [Participation](Vohra/IC/Checker.lean) | The participation check reports a losing type or certifies that all truthful payoffs are nonnegative. | Same rational table, fixed rational prices, outside option zero | Proved and run |

The remaining chapters and extensions are not yet included in this milestone.
