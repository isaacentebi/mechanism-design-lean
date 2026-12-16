# Proof notes on the 2011 edition

Page numbers refer to the printed book. These notes separate changes to a statement from repairs to a proof.

## What Mathlib supplied

The source audit used [Mathlib v4.37.0](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib). We searched for linear programming, duality, Farkas, network flows, shortest paths, negative cycles, voting, social choice and Arrow, then inspected the relevant files.

* [Quiver paths](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/Mathlib/Combinatorics/Quiver/Path.lean), [vertices](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/Mathlib/Combinatorics/Quiver/Path/Vertices.lean) and [weights](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/Mathlib/Combinatorics/Quiver/Path/Weight.lean) provide the directed walks, splitting and additive cost identities used here. The signed shortest-path and negative-cycle results needed a proof.
* Mathlib has [geometric Farkas separation](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/Mathlib/Analysis/Convex/Cone/Dual.lean). Its [cone overview](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/Mathlib/Analysis/Convex/Cone/Basic.lean) lists general LP duality as future work. We prove the network duality needed here directly. The simplex code used internally by linear arithmetic tactics is not a theorem asserting strong LP duality.
* The proofs use Mathlib’s [extreme points](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/Mathlib/Analysis/Convex/Extreme.lean), finite sums, real infima, connectedness and [interval integrals](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean). We found no matching Arrow social welfare theorem in this checkout.

## Chapter 2

**Pages 9–13, voting constraints.** On a restricted domain some groups of voters cannot arise as the set supporting a particular ordered pair. For example, when every available ranking has x above y, only the entire electorate can support x over y. Lean states the integer correspondence on realizable comparisons. Giving any unused entries a default value cannot affect the social ranking. The six cells of Figure 2.1 are encoded by the three sets of voters favoring each comparison in a profile. For unrestricted preferences Lean constructs a profile for every three support sets consistent with individual transitivity. The arbitrary tie-breaking order used to build the rest of each ranking has no effect on the result.

## Chapter 3

**Page 30, lower bounds.** Subtracting a finite lower bound from every arc flow works. Subtracting minus infinity is undefined. Unbounded signed arcs require a different representation, for example a difference of nonnegative flows.

**Page 31, Theorem 3.3.1.** The reverse statement uses nonnegative flows. The surrounding discussion has reduced finite lower bounds to zero. Conservation by itself permits signed flows, which cannot all be sums of nonnegative shipments in the given arc directions. The formal theorem spells out nonnegativity. The decomposition need not be unique.

**Page 32, Example 3.** For positive gross factors, summing negative logarithms gives the logarithm of the reciprocal of the growth factor. Exponentiating the length gives that reciprocal. Taking the absolute value of the length does not.

**Page 33, Theorem 3.4.1.** The cost argument excludes positive-cost cycles but a zero-cost cycle could still carry flow. A positive amount on any cycle admits small feasible perturbations in both directions. Their midpoint is the original flow, contradicting extremality. The Lean proof uses this argument without choosing an objective.

**Page 34, Corollary 3.4.2.** A direct arc from s to t of cost 1 and a separate two-node loop of cost −1 give a shortest walk of cost 1. The unit-flow optimization is unbounded below because it can add a circulation on that island. The shortest-walk theorem concerns cycles reachable from s that can still reach t. The unit-flow result concerns all cycles. The chapter assumes at least one route.

**Page 34, optimal prices.** Maximizing just the sink price does not force all the other prices to be shortest distances. For arcs s→t of cost 1 and s→u of cost 5, prices 0, 1, 0 at s, t, u attain the objective while u is priced below its distance. One can choose an optimal potential that is sharp at every reachable node.

**Pages 36–37, Theorem 3.4.4.** Strong connectivity supplies a return walk, which need not be a direct arc. Its negative cost gives a lower bound. Near an infimum one can obtain a walk within a chosen tolerance, without requiring equality to the infimum plus that tolerance. Lean uses lower bounds and greatest lower bounds directly.

## Chapter 4

**Page 42, Theorem 4.2.2.** The displayed condition fixes the sum over reports for each type. The preceding flow equations also preserve the mass arriving at each report. Both matter. With two equally weighted types, give nothing for the low report and one object for the high report. Values are 1 and 2. A price of 3/2 for the object and 0 for nothing makes truth optimal. Both types claiming high satisfies the printed column sums and increases gross value by 1. It changes report frequencies. [Lean checks this counterexample and the corrected theorem](Vohra/IC/Reporting.lean). For unequal prior weights, preserving the prior would require the corresponding weighted condition.

**Page 43, Corollary 4.2.4.** Real infima require nonempty, bounded-below sets of value differences. Restricting to offered outcomes gives nonemptiness. A truthful menu itself supplies the lower bounds, so the equivalence tests those bounds along with the cycle condition.

**Page 43, Theorem 4.2.5.** The proof only needs strict increasing differences and linear orders. Monotonicity of each type’s value in the outcome is unnecessary. A finite cycle visits finitely many types, so a proof on its own ordered list suffices even on an infinite type space.

**Page 71, Example 11.** With the printed formula and column valuations, x gains by claiming y, y by claiming z, and z by claiming x. Those are report moves. Under the page 40 convention each graph arc runs from the lie to the true type. The negative graph cycle therefore runs in the reverse order from the report moves. The opposite graph orientation costs +6. [The example file](Vohra/Examples.lean) uses the printed values and records the agent’s moves.

**Page 133, Equation 6.16.** An almost-everywhere derivative alone does not imply absolute continuity. The incentive inequalities give stronger control. Comparing any two truthful schedules on successive halves of the interval forces their difference to be constant. Integrating a monotone allocation gives one such schedule, including at the endpoints. This proves the formula without that inference.

**Page 78, Equation 4.31.** The expected-value graph on this page is oriented from the truth to the report. That reverses the convention on page 40. Reversing every arc preserves the existence of a negative cycle. The Lean development consistently uses report to truth.

## Chapter 5

**Pages 80–81, Theorem 5.1.1.** Revenue equivalence makes the sum of *shortest* forward and reverse distances zero. An arbitrary path in the reverse direction need not itself be shortest. The displayed equality on page 80 needs this distinction. The Groves proof avoids it by writing an agent’s payoff as total value at the chosen outcome minus a term the agent cannot change.

## Chapter 6

**Pages 115–117, payment formula.** A discrete truthful allocation can have many prices. Setting the lowest type’s rent to zero and letting each higher type match the payoff from its lower neighbor gives pointwise maximal truthful, voluntary charges when the corresponding increments are nonnegative. Strictly positive masses make them unique at the revenue optimum. A type of zero probability need not bind. For nonlinear values of random quantities, the expected value of a lottery is not in general the value of its mean. The one-dimensional Bayesian auction theorem uses linear values and risk neutrality.

**Pages 120–121, reserve price.** An interim payment averages over wins and losses. A charge conditional on winning need not be that average. [Lean checks this two-bidder counterexample](Vohra/Optimal/Reserve.lean), constructed to test the printed step. Each value is independently 1 with probability 1/4 or 2 with probability 3/4. The virtual values are −2 and 2. A high reporter wins for sure against a low report and half the time against a high report, giving overall probability 5/8. The interim payment is 2 × 5/8 = 5/4. The winner should pay 2. Using the book’s larger-of-runner-up-and-5/4 formula instead gives expected revenue 51/32, below the truthful, ex-post voluntary 15/8 from a reserve of 2. This changes revenue by 9/32.

**Pages 126–128, irregular scores.** The proof here obtains monotone virtual values by minimizing a weighted sum of squared deviations. Small changes in any monotone direction give the revenue upper bound. Changes in either direction that are constant on tied groups give equality. The proof covers unequal independent bidder distributions and includes uniform random tie breaking. It does not derive the book’s separate characterization of the extreme points of the Border polytope.
