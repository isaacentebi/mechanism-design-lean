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

[The proof](Vohra/IC/Checker.lean) covers the exact rational computation on typed tables and the resulting real-number claims. Parsing names, transcribing the PDF, displaying the answer and compiling Lean to machine code are outside the mathematical proof. Lean also evaluates the three [example answers](Vohra/Examples.lean) in its kernel. The [audit](Audit.lean) prints the dependencies of the main results and checks every imported declaration from the project’s proof modules. The only permitted foundational axioms here are propositional extensionality, classical choice and quotient soundness.

## Theorem guide

In the assumptions column, **quasilinear** means that payoff is private value minus the charge. **Truthful** means that honesty is weakly optimal. **Implementable** means that some unrestricted real charges make the rule truthful. Statements about a single report table hold with the other reports fixed. No prior or independence assumption is needed for dominant strategies. Each linked source puts an English sentence beside the main proof.

| Chapter | Theorem | What Lean proves | Assumptions | Status |
|---|---|---|---|---|
| 2 | [2.1.3](Vohra/Arrow/Program.lean) | Unanimous rules whose decision on each pair depends only on the votes on that pair correspond exactly to feasible integer decisions on the groups of voters who can support each pair. | Common domain of strict rankings, strict social ranking, constraints on attainable votes, all profiles from the domain | Proved |
| 2 | [2.1.4, Arrow](Vohra/Arrow/Impossibility.lean) | Unanimity and pairwise independence hold exactly when the group ranking always copies a single fixed voter. | Finitely many voters, at least three alternatives, every profile of strict rankings allowed, strict social ranking | Proved |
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
| 4 | [4.2.6, 4.2.9](Vohra/IC/RoundTrip.lean) | Any two types can be joined by a finite sequence of reports with arbitrarily small total round-trip cost. | Convex domain, private values affine in type, no restriction on the number of outcomes, cost is an upper bound and may be negative | Proved |
| 4 | [4.2.7, Saks–Yu](Vohra/IC/SaksYu.lean) | If the rule selects among finitely many outcomes, checking every pair of types suffices for truthful prices to exist. | Convex set of real private value vectors with every intermediate vector available, deterministic rule, quasilinear, unrestricted transfers | Proved |
| 4 | [4.2.8](Vohra/IC/SaksYu.lean) | Truthful prices exist exactly when every line segment within the type set can be priced truthfully on its own. | Convex domain in a real normed space, finite outcomes, continuous private values affine in type, quasilinear | Proved |
| 4 | [4.3.1](Vohra/IC/Revenue.lean) | All truthful prices differ only by a constant exactly when forward and reverse shortest distances add to zero for every pair of outcomes. | Quasilinear, implementable, all outcomes offered, distances are infima | Proved |
| 4 | [4.3.2](Vohra/IC/Split.lean) | Every implementable rule has unique charges up to a constant exactly when no menu splits the types into two nonempty groups with a uniform positive preference gap between their sides. | Finitely many outcomes, any private real values, quasilinear, unrestricted prices | Corrected and proved |
| 4 | [P. 62 diagnostics](Vohra/IC/SplitExamples.lean) | A pointwise strict gap can coexist with uniqueness for every rule, and even a uniform gap can coexist with uniqueness for one particular rule. | Two outcomes, quasilinear, private values on either the nonzero reals or a two-type set | Counterexamples proved |
| 4 | [4.3.3](Vohra/IC/Revenue.lean) | Truthful prices differ only by a constant if every split of the outcomes has a cross-pair with zero round-trip edge cost. | Quasilinear, all outcomes offered, real outcome bounds for an implementable rule | Proved |
| 4 | [4.3.4](Vohra/IC/Connected.lean) | Two truthful payment schedules for the same allocation differ by a constant. | Connected type space, finite offered outcomes, onto rule, continuous private value for each outcome, quasilinear | Proved |
| 4 | [Example 10](Vohra/IC/Rationing.lean) | Always giving the retailer exactly its demand is truthful both for free and with a refund of one minus demand, violating price uniqueness. | Private demand in (0,1], unit loss per unit of shortfall, no gain from excess, quasilinear | Proved |
| 4 | [4.3.5](Vohra/IC/Rationing.lean) | All three continuous rationing regimes allow truthful prices that are unique up to a constant. | Private demand in (0,1], quantity in [0,1], unit loss per unmet unit, quasilinear, continuous quantity strictly below demand, strictly above until 1, or nondecreasing across one crossing from above to below | Proved |
| 4 | [4.3.6](Vohra/IC/Rationing.lean) | Dividing the unit in proportion to demand permits truthful prices unique up to a constant for each fixed profile of other reports. | Private demand in (0,1], other demand total nonnegative, unit loss per unmet unit, no gain from excess, quasilinear | Proved |
| 4 | [4.4.1](Vohra/IC/Subgradient.lean) | At the given charges honesty holds exactly when truthful utility is convex and the assigned vector supports it from below at every type, including boundaries. | Finite-dimensional convex domain, private dot-product values, quasilinear, bounded allocations also give continuity | Corrected and proved |
| 4 | [P. 69 diagnostic](Vohra/IC/Subgradient.lean) | Giving the good only to a zero report passes the printed interior test at zero prices but type one gains one by reporting zero and no charges can repair the rule. | Private values in [0,1], one good, linear value, quasilinear | Counterexample proved |
| 4 | [§4.4, envelope](Vohra/IC/Chords.lean) | Truthful utility changes by the integral of the allocation’s directional value along each segment, so two truthful payment rules can differ only by a constant. | Convex type set, private values affine in type, quasilinear, any allocation range | Proved |
| 4 | [4.4.2](Vohra/IC/Polygon.lean) | Truthful prices exist exactly when every pair passes and the integrated change between two types is independent of the polygonal route between them. | Convex type set, private values affine in type, quasilinear, unrestricted transfers | Proved for polygonal paths |
| 4, 6 | [Equation 6.16](Vohra/IC/Envelope.lean) | Truth is optimal exactly when allocation never falls and price equals type times allocation less the integral of allocation from a reference type and less that type’s truthful payoff. | Real interval containing the reference type, linear private value, quasilinear, risk neutrality for expected quantities | Proved |
| 4 | [Finite checker](Vohra/IC/Checker.lean) | The checker gives truthful charges or a negative cycle ruling out every real price schedule and identifies a profitable listed report at any supplied rational charges. | Finite private types, rational values, quasilinear, risk neutrality for expected values | Proved and run |
| 4 | [Participation](Vohra/IC/Checker.lean) | The participation check reports a losing type or certifies that all truthful payoffs are nonnegative. | Same rational table, fixed rational prices, outside option zero | Proved and run |
| 4 | [4.6.1](Vohra/IC/Bayesian.lean) | Unrestricted charges make honesty optimal in expectation precisely when no negative cycle exists in the graph of expected gross values. | One agent, arbitrary own types, finite truthful opponent states with the same probability law for every own type, risk-neutral, value minus payment, possibly interdependent values | Proved |
| 5 | [5.1.1, Groves](Vohra/Efficiency/Groves.lean) | A reported total-value maximizer is truthful when each agent pays a term independent of their report less everyone else’s reported value for the outcome. | Finite agents, private real values, quasilinear, fixed outcome set, maximum attained | Proved |
| 5 | [5.1, VCG](Vohra/Efficiency/Groves.lean) | Using the best attainable value for everyone else as the independent term makes charges nonnegative and gives each agent their marginal contribution. | Groves assumptions, others-only maximum attained | Proved |
| 5 | [5.1, participation](Vohra/Efficiency/Groves.lean) | Truthful participation in VCG is worth at least zero. | VCG assumptions, nonnegative private values, zero outside option | Proved |
| 5 | [Single object](Vohra/Efficiency/Single.lean) | An efficient sale chooses a highest nonnegative bid, and VCG charges the winner the best competing bid or zero if higher, with losers paying zero. | Finite bidders, private values only for winning, zero-valued no-sale option, quasilinear, no sale allowed on a zero tie | Proved |
| 6 | [6.2.1](Vohra/Optimal/Auction.lean) | Some charges make truth optimal in expectation exactly when each bidder’s expected quantity is nondecreasing in type. | Finite independent private types of positive mass, strictly increasing values, risk-neutral, linear value for quantity, quasilinear | Proved |
| 6 | [6.2.2–3, Eq. 6.2](Vohra/Optimal/Discrete.lean) | Two-way neighbor comparisons suffice for full truthfulness, and charging successive higher types their own value increases implements any nondecreasing allocation. | Finite ordered types, ordered allocations, strict increasing differences in the table’s real private values, quasilinear | Proved |
| 6 | [6.2.4](Vohra/Optimal/Discrete.lean) | At the revenue maximum each higher type is indifferent to claiming the preceding type and the lowest type earns zero. | Same ordered setting, fixed nondecreasing allocation, nonnegative neighbor value increments, positive weights, truthful voluntary participation, zero outside option | Proved |
| 6 | [§6.2.2, virtual surplus](Vohra/Optimal/Auction.lean) | Expected virtual surplus bounds expected payments of every Bayesian truthful interim-voluntary rule, and the discrete formula attains the bound. | Finite independent private types of positive mass, risk-neutral linear values, quasilinear, zero outside option, normalized envelope payments for equality | Proved |
| 6 | [§6.2.2, regular Myerson](Vohra/Optimal/Winner.lean) | Awarding to a highest nonnegative virtual value with equal tie chances and discrete envelope charges is truthful, voluntary and revenue-optimal. | One object, finite bidders, independent full-support laws on finite ordered private types, strictly increasing values, nondecreasing virtual values, risk-neutral, quasilinear, zero outside option | Proved |
| 6 | [§6.2.4, ironing](Vohra/Optimal/Ironing.lean) | Nondecreasing replacement scores exist that weakly raise weighted surplus for every monotone allocation and preserve it when allocations are constant on each group with equal replacement scores. | Finite ordered support, positive weights, real scores | Proved |
| 6 | [Myerson with ironing](Vohra/Optimal/Myerson.lean) | Equal chances among the highest nonnegative ironed scores with discrete envelope charges give dominant honesty, participation at every profile and maximal revenue even against Bayesian truthful interim-voluntary randomized auctions. | One object, finite bidders, independent positive masses on a common finite ordered support, bidder-specific strictly increasing private values, risk-neutral, quasilinear, zero outside option | Proved |
| 6 | [P. 121 diagnostic](Vohra/Optimal/Reserve.lean) | Using the interim charge as a winner’s reserve can give less revenue than a truthful, voluntary alternative. | Two independent bidders, values 1 or 2, high probability 3/4, equal high ties, no sale to low types | Counterexample proved |
| 7 | [§7.1, Eq. 7.1](Vohra/Rationality/Support.lean) | The absence of negative affordable cycles characterizes purchases that maximize one concave utility plus money left over if every observed bundle can be bought at every observation. | Finite nonempty observations, finitely many goods, nonnegative divisible bundles, no borrowing, all cross-purchases affordable | Proved with condition |
| 7 | [§7.1, fixed budgets](Vohra/Rationality/Support.lean) | A concave quasilinear explanation exists exactly when scaling each row of all price differences by some factor at least one, fixed at one when change is left, eliminates negative cycles. | Finite nonempty observations, finitely many goods, nonnegative divisible affordable purchases, budgets given, no borrowing | Corrected and proved |
| 7 | [P. 161 diagnostic](Vohra/Rationality/Counterexamples.lean) | Two purchases pass the affordable-cycle test but no common budget and concave quasilinear utility can explain them. | Two divisible goods, two strictly positive price vectors, positive budget, no borrowing | Counterexample proved |
| 7 | [7.2.1, Afriat](Vohra/Rationality/GARP.lean) | Utility levels and positive row multipliers satisfying the Afriat inequalities exist exactly when every negative cycle has at least one positive edge. | Finite real cost-difference matrix, inequalities on all entries, including the zero diagonal of purchase data | Proved |
| 7 | [7.2.2](Vohra/Rationality/GARP.lean) | Some strictly positive row scaling eliminates every negative cycle exactly when every original negative cycle contains a positive edge. | Finite real matrix, all ordered pairs compared | Proved |
| 7 | [§7.2, utility](Vohra/Rationality/Demand.lean) | One locally nonsatiated concave utility explains the purchases exactly when every negative cycle has a positive edge, every budget is spent in full and every observation has some positive price. | Finite nonempty observations, finitely many divisible goods, nonnegative prices and quantities, given budget at each observation | Proved |
| 7 | [§7.2, common budget](Vohra/Rationality/Demand.lean) | One common budget and locally nonsatiated concave utility explain choices exactly when the cycle condition holds and all spending amounts are equal. | As above, some positive price at each observation, common budget to be found | Corrected and proved |
| 7 | [P. 162 diagnostic](Vohra/Rationality/Counterexamples.lean) | Buying one unit and then two at the same positive price satisfies the cycle test but cannot maximize locally nonsatiated utility under one budget. | One divisible good, two observations | Counterexample proved |

The guide lists the results covered here. The book also develops extensions beyond these core results.
