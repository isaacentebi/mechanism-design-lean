# Which claims survive the checks?

**12 of 93 numbered results have direct counterexamples under the assumptions used in this review.** That is about 13%. These are failures of individual statements in the 2011 edition. Several have the same cause. The count says nothing about the share of the book’s pages or of the field that is wrong.

A simple example is [Lemma 5.4.6](Vohra/Ascending/Counterexample.lean). A buyer honestly reports a value of 1, wins the first good and pays 1. Reporting zero instead wins the same good for free. The auction keeps the same rule for choosing which prices rise and the same final tie choice. Both profiles satisfy the required coalition inequalities. The same example also defeats the Vickrey payment claim in 5.4.5. Compare the [actual checker output](evidence/ascending.txt) with the [VCG prices](evidence/ascending-vcg.txt).

The central [cycle test for truthfulness](Vohra/IC/Basic.lean), [Groves payments](Vohra/Efficiency/Groves.lean), [finite](Vohra/Optimal/Myerson.lean) and [continuous Myerson auctions](Vohra/ContinuousIron/Auction.lean), [Arrow theorem](Vohra/Arrow/Impossibility.lean) and [Afriat test](Vohra/Rationality/GARP.lean) all have checked proofs. See the [theorem guide](README.md#theorem-guide) for assumptions and the [proof notes](NOTES.md) for the repairs.

The count excludes unnumbered claims. For example, [page 59](Vohra/PublicGoods/All.lean) extends Roberts’s theorem to public goods. With two people and two goods, a rule can make truth best and use all four outcomes even though no fixed weighted sum of values with a nonzero weight vector plus outcome constants can explain the choices. This uses weak monotonicity and ties. The [unrestricted theorem](Vohra/Roberts/Affine.lean) survives.

## How to read the counts

- **Refuted** means a checked example satisfies the assumptions of the printed claim under the reading described here and defeats its conclusion.
- **Scope** means that a convention, an ambiguous phrase or an additional hypothesis matters. Some literal readings in this group also have checked counterexamples.
- **Proof** means the conclusion holds, but the printed reasoning misses a case or contains an invalid step.
- **Holds** means the result has a proof under the section’s assumptions. This label does not certify every line of the original proof.

Each numbered claim, lemma, corollary or theorem gets one entry. Definition 2.2.7, observations, examples and conjectures have their own treatment in the [coverage list](COVERAGE.md) and [notes](NOTES.md). The labels are editorial judgments about how to read the text. Lean checks the mathematical statements in the linked files. It cannot certify the translation from the book.

| Chapter | Total | Refuted | Scope | Proof | Holds |
|---|---:|---:|---:|---:|---:|
| 2 · Social choice | 13 | 0 | 0 | 3 | 10 |
| 3 · Networks | 5 | 1 | 1 | 2 | 1 |
| 4 · Incentives | 36 | 6 | 9 | 5 | 16 |
| 5 · Efficiency | 16 | 2 | 4 | 6 | 4 |
| 6 · Revenue | 21 | 3 | 4 | 1 | 13 |
| 7 · Revealed preference | 2 | 0 | 1 | 0 | 1 |
| **Total** | **93** | **12** | **19** | **17** | **45** |

## Why the number depends on interpretation

[Theorem 4.4.2](Vohra/Contour/Unbounded.lean) would bring the count to 13 if read in isolation. Its preceding discussion may intend a smooth allocation. The example uses an unbounded allocation. [Theorem 5.4.9](Vohra/Ascending/BundleExamples.lean) depends on the size of a price increase, and [5.6.1](Vohra/PriceDiscovery/Ties.lean) depends on whether quoting a negative price for the empty bundle is allowed. [Results 6.2.1–3](Vohra/LotteryValues/Quadratic.lean) depend on whether increasing differences hold before or after taking expectations. These cases are in **Scope**.

A distinction matters even inside **Refuted**. [3.4.2](READINGS.md#342) is true of minimum-cost flows but concerns a path in its statement. [4.2.2](READINGS.md#422) works with the missing balance from the preceding equation. The counterexample to [4.2.13](READINGS.md#4213) survives even when every walk on each line must cost exactly its direct step. The counterexamples to [5.4.5 and 5.4.6](READINGS.md#545) survive strict increases in value and a unique efficient split. These differences are why we keep the [reading review for all 93 results](READINGS.md) alongside the count.

## Outside the count

- On [page 18](Vohra/SharedBallot/All.lean), a candidate who also votes can have one ranking for both roles. Under that convention the four voting conditions allow the deciding voter to change when this candidate withdraws.
- On [page 29](Vohra/FlowChecks/Repeated.lean), adding one unit on each distinct arc of a closed walk can break flow conservation. Count repeated traversals.
- On [page 53](Vohra/SegmentCosts/Ordered.lean), subdividing a straight segment works when the points are visited in order. Going back and forth can raise the cost from 1 to 19/16.
- On [page 62](Vohra/DomainChecks/EndpointLottery.lean), convex values alone allow the winning price to be anywhere from zero to one while losers pay zero. A jump at the endpoint defeats revenue equivalence.
- On [page 70](Vohra/LinearRule/Segment.lean), a nonsymmetric matrix can implement truthful lotteries on a line of types. Test the matrix only in directions spanned by differences of possible types.
- On [pages 76–77](Vohra/SignalBoundary/Binary.lean), two bidders with four signals each can have efficient, truthful prices even when their value and their lead respond to signals in different directions. The same coefficients [rule out truthful prices on the full square](Vohra/SignalBoundary/Square.lean).
- On [page 80](Vohra/GrovesConverse/Reversal.lean), reversing a shortest path of cost 3 can give a route costing at least −2 even though the return distance is −3. The [Groves formula](Vohra/GrovesConverse/Distance.lean) survives the mistake.
- On [page 85](Vohra/Partitions/Gap.lean), submodular valuations can give a whole allocation worth 7 and a fractional optimum of 8.
- On [page 108](Vohra/PriceDiscovery/Page108.lean), one VCG charge is 1 where the calculation says ½.
- On [page 111](Vohra/OutsideReport/Examples.lean), adding a fictitious type who values nothing and pays zero can rule out a required subsidy. With nonnegative gross values and a free exit worth zero, [the maximum revenue survives](Vohra/OutsideReport/Revenue.lean).
- On [page 111](Vohra/PriceTree/All.lean), two shortest paths can enter the same type from different parents, so their union need not be a tree. [Choosing one predecessor per type](Vohra/PriceTree/Tree.lean) repairs the construction.
- On [pages 110–114](Vohra/AnonymousTies/Auctions.lean), an anonymous rule that cannot draw lots earns at most 1 in a two-bidder auction where a fair draw on ties earns 3/2. [Randomly assigning bidder roles](Vohra/SymmetryLaw/Revenue.lean) preserves expected revenue under the stated symmetry assumptions.
- On [page 118](Vohra/LatticeMenu/Sharp.lean), even when higher types gain more from each increase in a bundle, requiring both goods to increase with type can lower optimal revenue from 8 to 23/3. In the better menu, the lowest and middle types choose different goods.
- On [page 121](Vohra/DiscreteCases/SecondPrice.lean), a two-bidder discrete example earns at most 10/9 by second price with a reserve. Truthful envelope charges earn 4/3.
- On [pages 139–140](Vohra/BudgetLimit/Auction.lean), the proposed budget auction is optimal for a positive continuous density with strictly increasing virtual values. With [an irregular law](Vohra/IrregularBudget/Scope.lean) a feasible lottery earns 360/4096 against at most 357/4096. The book presents this as a conjecture.
- On [pages 160–162](Vohra/Rationality/Counterexamples.lean), checking individually affordable observed bundles can miss an affordable mixture, and passing the cycle test alone does not ensure a single common budget.

## All 93 results

### 2 · Social choice

| Result | Page | Verdict | What the check showed | Lean |
|---|---:|---|---|---|
| 2.1.1 | 11 | Holds | Two admissible rankings force both implications about which groups can decide a pair. | [Constraints](Vohra/Arrow/Constraints.lean) |
| 2.1.2 | 11 | Holds | The voting constraints and one allowed ranking with x above y above z imply both inequalities, using the book’s defaults on impossible vote splits. | [TwoVoters](Vohra/ChoiceChecks/TwoVoters.lean) · [Constraints](Vohra/Arrow/Constraints.lean) |
| 2.1.3 | 12 | Holds | The integer constraints describe exactly the unanimous, pairwise-independent social rankings on all profiles from the common ballot domain. | [Decisions](Vohra/ChoiceChecks/Decisions.lean) · [Cells](Vohra/ChoiceChecks/Cells.lean) |
| 2.1.4 | 13 | Holds | With finitely many voters, all strict rankings and at least three alternatives, unanimity and pairwise independence force the group to copy one voter. | [Impossibility](Vohra/Arrow/Impossibility.lean) |
| 2.1.5 | 14 | Holds | When ballots can be jointly restricted, test only comparisons and six-way splits realized together in a permitted profile. | [Cells](Vohra/ChoiceChecks/Cells.lean) |
| 2.2.1 | 15 | Proof | The listed ballot moves omit reorderings above the winner. Applying strategy-proofness in both directions handles every allowable change. | [Choice](Vohra/Arrow/Choice.lean) |
| 2.2.2 | 16 | Proof | Losing once can rule out winning on the same pairwise vote split when the test puts those two alternatives first. An arbitrary loss does not suffice. | [Choice](Vohra/ChoiceChecks/Choice.lean) · [Choice](Vohra/Arrow/Choice.lean) |
| 2.2.3 | 17 | Holds | For finitely many voters, at least three alternatives and all strict rankings, a strategy-proof Pareto choice must pick one fixed voter’s favorite. | [Choice](Vohra/Arrow/Choice.lean) · [Bridge](Vohra/ChoiceChecks/Bridge.lean) |
| 2.2.4 | 18 | Holds | A losing candidate could benefit from a changed winner under some allowed ranking, so withdrawing a loser must preserve the winner. | [Candidacy](Vohra/Arrow/Candidacy.lean) |
| 2.2.5 | 18 | Holds | If everyone places a finite nonempty group of candidates first, withdrawal stability and unanimity force a winner from that group. | [Candidacy](Vohra/Arrow/Candidacy.lean) |
| 2.2.6 | 19 | Proof | Sending the next candidate to last place can break the required order of the tail. Put that candidate immediately after the first k instead. | [Tail](Vohra/ChoiceChecks/Tail.lean) · [TopPair](Vohra/Arrow/TopPair.lean) |
| 2.2.8 | 19 | Holds | The decisions read from top-pair winners satisfy the three-way inequality that rules out a cycle. | [TopPair](Vohra/Arrow/TopPair.lean) |
| 2.3.1 | 22 | Holds | One profile of dominant strategies must implement the rule for all types. Choosing a different equilibrium after seeing everyone’s type would change the claim. | [Revelation](Vohra/Revelation.lean) · [Bridge](Vohra/ChoiceChecks/Bridge.lean) |

### 3 · Networks

| Result | Page | Verdict | What the check showed | Lean |
|---|---:|---|---|---|
| 3.3.1 | 31 | Scope | Page 30 reduces finite lower bounds to zero. Shipments determine one arc flow, and every such flow decomposes. The decomposition itself need not be unique. Balance alone would allow signed flows. | [Shipments](Vohra/FlowFigures/Shipments.lean) · [Decomposition](Vohra/Network/Decomposition.lean) · [Cycles](Vohra/FlowRays/Cycles.lean) |
| 3.4.1 | 33 | Proof | The cost argument misses zero-cost circulations. Perturbing one in both directions rules out extremality. With distinct endpoints every extreme unit flow is a simple path with entries zero or one. | [Extreme](Vohra/Network/Extreme.lean) |
| 3.4.2 | 34 | Refuted | The only route costs 1. A disconnected cycle costs −1. Sending flow around it makes the linear program unbounded while the original route remains shortest. | [Island](Vohra/FlowChecks/Island.lean) · [Finite](Vohra/Network/Finite.lean) · [Minimum](Vohra/FlowChecks/Minimum.lean) |
| 3.4.3 | 35 | Holds | Feasibility excludes negative cycles. Strong connectivity gives forward and reverse distances that bound every normalized feasible potential. Forward distances attain the upper bounds. | [Paths](Vohra/Network/Paths.lean) |
| 3.4.4 | 36 | Proof | The length is an infimum over finite walks. A return walk gives a lower bound even without a direct return arc. An exact prescribed error above the infimum is unnecessary. | [Paths](Vohra/Network/Paths.lean) |

### 4 · Incentives

| Result | Page | Verdict | What the check showed | Lean |
|---|---:|---|---|---|
| 4.2.1 | 40–41 | Holds | Fixing others’ reports gives exactly the finite cycle test, including infinite types and different type sets for different agents. | [Basic](Vohra/IC/Basic.lean) · [Distinct type sets](Vohra/Interpretation/Scope.lean) |
| 4.2.2 | 42 | Refuted | Both types reporting high raises total gross value by 1 despite truthful prices. This satisfies the printed definition on page 42. Keeping the balance of report frequencies from (4.6) on page 41 restores the result. | [Reporting](Vohra/IC/Reporting.lean) |
| 4.2.3 | 42 | Holds | Page 41 restricts each menu to attainable outcomes. Reports giving the same outcome pay the same price. | [Revenue](Vohra/IC/Revenue.lean) |
| 4.2.4 | 43 | Holds | With attainable outcomes an arc of cost −∞ already creates a negative return trip. Lean states the equivalent real lower bounds explicitly. | [Revenue](Vohra/IC/Revenue.lean) |
| 4.2.5 | 43 | Holds | Strict increasing differences give the monotonicity test. The additional monotonicity in the outcome is unnecessary. | [Ordered](Vohra/IC/Ordered.lean) |
| 4.2.6 | 46 | Holds | Page 45 uses outcome values as coordinates. Subdividing the segment makes round-trip cost arbitrarily small. | [RoundTrip](Vohra/IC/RoundTrip.lean) |
| 4.2.7 | 46 | Proof | The pairwise test holds. A closed planar section can be unbounded, and moving reports inside closed regions need not preserve choices or cycle cost. | [SaksYu](Vohra/IC/SaksYu.lean) |
| 4.2.8 | 48 | Holds | Every pair lies on a segment. Truthful prices there give the pairwise inequalities needed by 4.2.7. | [SaksYu](Vohra/IC/SaksYu.lean) |
| 4.2.9 | 50 | Holds | The round-trip calculation works for any affine values, including the risk-neutral lotteries on page 50. | [RoundTrip](Vohra/IC/RoundTrip.lean) |
| 4.2.10 | 51 | Proof | Cutting a cycle can expose new extreme points. Lean proves that even walks confined to three triangle sides suffice, including intermediate reports. | [TriangleCycles](Vohra/IC/TriangleCycles.lean) |
| 4.2.11 | 51 | Scope | Read planes as affine sections in a domain of dimension at least two, or include degenerate triangles. Exactly two-dimensional tests alone are vacuous on a line. | [LinePrices](Vohra/IC/LinePrices.lean) · [Planes](Vohra/ContinuousValues/Planes.lean) |
| 4.2.12 | 52 | Refuted | Every plane in a five-dimensional cube admits truthful prices. Four corner types together gain 4 under any charges because convex values can jump at the boundary. | [Planes](Vohra/Boundary/Planes.lean) · [Witness](Vohra/Boundary/Witness.lean) · [Cube](Vohra/DomainChecks/Cube.lean) |
| 4.2.13 | 53 | Refuted | Example 11 meets (4.12) and every line test, yet a rotation gains 3. Even requiring all walks on each line to cost the same as the direct step permits a negative triangle. | [Simplex](Vohra/Simplex.lean) · [Nonlinear](Vohra/DomainChecks/Nonlinear.lean) · [Stronger test](Vohra/LineReading/Valuations.lean) · [Three assignments](Vohra/LineReading/Finite.lean) · [Repair](Vohra/LineReading/Repair.lean) |
| 4.2.14 | 54 | Holds | The full nonnegative domain permits all differences by a common shift. Lean proves the affine maximum with nonnegative weights summing to one. | [Affine](Vohra/Roberts/Affine.lean) |
| 4.2.15 | 54 | Proof | Page 59 confirms the full domain. The page 55 outline can fail to transfer exact round trips across pairs at ties. The weighted network conclusion holds. | [Affine](Vohra/Roberts/Affine.lean) · [Ties](Vohra/AffineLemmas/Ties.lean) |
| 4.2.16 | 55 | Holds | An intermediate profile proves the strict comparison across agents. The later weak comparison at ties is a separate step. | [Comparison](Vohra/Roberts/Comparison.lean) |
| 4.2.17 | 56 | Holds | Surjectivity supplies winning profiles, and a reverse winner bounds the infimum below. Self-comparisons give zero. | [Gaps](Vohra/AffineLemmas/Gaps.lean) |
| 4.2.18 | 56 | Holds | Opposite comparison thresholds negate each other on the full domain. The equality includes self-comparisons. | [Gaps](Vohra/AffineLemmas/Gaps.lean) |
| 4.2.19 | 56 | Scope | The claim holds for distinct endpoints. For a return to the start, two attainable zero gaps plus a positive increment cannot equal the only self-gap, zero. | [Gaps](Vohra/AffineLemmas/Gaps.lean) · [Ties](Vohra/AffineLemmas/Ties.lean) |
| 4.2.20 | 57 | Scope | The second arc ends at an unspecified γ. Both a return arc to α and an arc to a fixed γ suffice under the section’s assumptions. | [Arcs](Vohra/AffineLemmas/Arcs.lean) |
| 4.2.21 | 57 | Scope | The claim holds for distinct endpoints and positive ε. For γ equal to α, three zero gaps plus 2ε cannot give the required zero self-gap. | [Geometry](Vohra/AffineLemmas/Geometry.lean) · [Ties](Vohra/AffineLemmas/Ties.lean) |
| 4.2.22 | 57 | Proof | The interior is convex. The proof wrongly puts midpoints of arbitrary attainable sums in the interior, even when both lie on its boundary. | [Geometry](Vohra/AffineLemmas/Geometry.lean) · [Ties](Vohra/AffineLemmas/Ties.lean) |
| 4.2.23 | 58 | Scope | Negative round trips propagate to distinct pairs. A self-pair costs zero. The diagonal witness uses −∞, and finite arc lengths rule out the premise. | [Arcs](Vohra/AffineLemmas/Arcs.lean) · [Ties](Vohra/AffineLemmas/Ties.lean) |
| 4.3.1 | 61 | Holds | Uniqueness up to a constant is equivalent to zero round-trip distances on the offered menu, using infima as in footnote 18. | [Revenue](Vohra/IC/Revenue.lean) |
| 4.3.2 | 62 | Refuted | One rule offers both outcomes and has unique price differences even though a uniform split exists. A second example addresses the reading with a separate margin for each type. | [SplitExamples](Vohra/IC/SplitExamples.lean) |
| 4.3.3 | 63 | Holds | A zero round trip across every nontrivial cut forces the payment difference to be constant. | [Revenue](Vohra/IC/Revenue.lean) |
| 4.3.4 | 64 | Holds | For each fixed profile of other reports the payment difference is continuous and takes finitely many values on a connected set. | [Connected](Vohra/IC/Connected.lean) |
| 4.3.5 | 66 | Proof | All three cases work. Iterating a below-demand rule can reach zero outside the domain. A threshold price and continuity prove the result directly. | [Rationing](Vohra/IC/Rationing.lean) |
| 4.3.6 | 68 | Holds | With other demand fixed, the proportional share has truthful prices unique up to a constant, even at zero other demand. | [Rationing](Vohra/IC/Rationing.lean) |
| 4.4.1 | 69 | Refuted | Giving the object free only at report zero passes every interior slope test with constant truthful utility. No prices make the rule truthful on the closed interval. | [Subgradient](Vohra/IC/Subgradient.lean) |
| 4.4.2 | 70 | Scope | A truthful rule with unbounded allocations gives integrals 1 and 0 along smooth paths with the same endpoints. The preceding discussion may intend smoothness of the allocation. Boundedness on compact subsets suffices. | [Unbounded](Vohra/Contour/Unbounded.lean) · [All](Vohra/Contour/All.lean) |
| 4.4.3 | 73 | Scope | Read the undefined ∇g as a selected type subgradient of the assigned outcome’s value. The polygon and triangle tests then hold, even with one neighborhood per point. | [ConvexValues](Vohra/IC/ConvexValues.lean) |
| 4.5.1 | 76 | Scope | If signals are ordered by dominance across all rival profiles, incomparable signals can reverse value rankings. If the order must agree at each profile, the theorem holds. | [Crossing](Vohra/IC/Crossing.lean) · [Interdependent](Vohra/IC/Interdependent.lean) · [Order](Vohra/DomainChecks/Order.lean) |
| 4.5.2 | 76 | Refuted | Both directions fail even with values strictly increasing in both signals. One efficient truthful sale fails the printed crossing test. Another pair of valuations passes it while every efficient sale admits a profitable lie. | [Crossing](Vohra/IC/Crossing.lean) · [Signals](Vohra/DomainChecks/Signals.lean) |
| 4.5.3 | 76 | Scope | The phrase “crosses zero” leaves ties open. Raising a weak leader’s signal to a strict lead suffices. Preserving only a weak lead can let a winner lose a tie. | [Interdependent](Vohra/IC/Interdependent.lean) · [TieRules](Vohra/DomainChecks/TieRules.lean) |
| 4.6.1 | 78 | Holds | With independent types and ordinary finite expected utilities, the expected-loss cycles characterize implementation. Reversing every arrow in (4.31) preserves the test. | [Profiles](Vohra/BayesMeasure/Profiles.lean) |

### 5 · Efficiency

| Result | Page | Verdict | What the check showed | Lean |
|---|---:|---|---|---|
| 5.1.1 | 79 | Holds | A welfare maximizer exists by assumption. Groves payments make truthful reporting weakly dominant for any choice among maximizers. | [Groves](Vohra/Efficiency/Groves.lean) |
| 5.2.1 | 86 | Proof | The best whole assignment attains the CAP3 relaxation bound. Missing probability mass contributes zero. Only assignments with positive weight must be optimal in an optimal mixture. | [Packages](Vohra/Efficiency/Packages.lean) |
| 5.2.2 | 87 | Holds | The dual bound for the coalition without one bidder, subtracted from the optimal total, bounds that bidder’s payoff by their marginal contribution. | [Core](Vohra/Efficiency/Core.lean) |
| 5.3.1 | 87 | Proof | The core and optimal DP3 payoffs coincide. The converse proof leaves prices unspecified for unassigned bundles. Set each price to the positive part of value minus target payoff. | [Core](Vohra/Efficiency/Core.lean) |
| 5.3.2 | 88 | Holds | Condition (5.4) puts all bidder marginal contributions in the core at once. Each is an upper bound, so this division uniquely minimizes the seller’s share. | [Core](Vohra/Efficiency/Core.lean) |
| 5.4.1 | 94 | Proof | The displayed auxiliary dual drops an assignment. The proposed unit increases still satisfy every original DRP row because each compatible assignment misses at least one coalition member. | [Direction](Vohra/Ascending/Direction.lean) |
| 5.4.2 | 95 | Holds | With integer values and prices, raising every currently demanded bundle by one for the selected bidders preserves every old demand tie. | [Step](Vohra/Ascending/Step.lean) |
| 5.4.3 | 95 | Proof | The market can clear immediately at zero prices. The overdemand program stays feasible, and strict overdemand holds at every unfinished round. | [PrimalDual](Vohra/Ascending/PrimalDual.lean) · [Initialization](Vohra/Ascending/Initialization.lean) |
| 5.4.4 | 96 | Proof | When every minimal shortage contains k, all other active bidders can be served together. That suffices to protect k’s payoff. The entire market need not be minimally undersupplied. | [Payments](Vohra/Ascending/Payments.lean) |
| 5.4.5 | 97 | Refuted | Two allowed rounds charge a winner 1 instead of the Vickrey charge of 0. Even with strictly increasing values and a unique split, a run charges 3 instead of 1. Condition (5.4) guarantees some successful run. | [Counterexample](Vohra/Ascending/Counterexample.lean) · [Incentives](Vohra/Ascending/Incentives.lean) · [Strict values](Vohra/AscendingReading/All.lean) |
| 5.4.6 | 99 | Refuted | A winner can report zero, keep the same good and gain 1. In a separate example, lowering two positive bids also saves 1, with a fixed priority, a unique allocation and (5.4) at both profiles. | [Counterexample](Vohra/Ascending/Counterexample.lean) · [Positive bids](Vohra/AscendingReading/All.lean) |
| 5.4.7 | 104 | Scope | Use the named lexicographic order, with a strict first comparison. A raise lowers best surplus or leaves it unchanged and removes a tied choice. This works for simultaneous raises too. | [Bundle](Vohra/Ascending/Bundle.lean) |
| 5.4.8 | 104 | Scope | Compare rounds that actually occur. Every transition raises at least one conflicting bid, so the vector strictly decreases in the product order. A terminal round can reach step 3 without a conflict. | [Bundle](Vohra/Ascending/Bundle.lean) |
| 5.4.9 | 104 | Scope | Step 6(b) says only that the increase is positive. With values 1 and 2, a fixed increase of 3 can award the good to the lower bidder. Unit increases with integer values give efficient termination. | [BundleExamples](Vohra/Ascending/BundleExamples.lean) · [BundleEnd](Vohra/Ascending/BundleEnd.lean) |
| 5.5.1 | 105 | Proof | Making other goods cheaper can change a buyer’s preferred bundle, invalidating the equality on page 106. Gross substitutes still imply diminishing marginal contributions and hence (5.4). | [Substitutes](Vohra/Items/Substitutes.lean) |
| 5.6.1 | 108 | Scope | The real price paths on page 107 and test (5.6) allow negative quotes for receiving nothing. A rising path then implements VCG on every profile. A nonnegative initial empty-bundle quote restores the obstruction for real values. | [Ties](Vohra/PriceDiscovery/Ties.lean) · [Repair](Vohra/PriceDiscovery/Repair.lean) |

### 6 · Revenue

| Result | Page | Verdict | What the check showed | Lean |
|---|---:|---|---|---|
| 6.2.1 | 115 | Scope | With increasing differences in realized quantities, quadratic values refute both directions of the mean test. Strictly increasing differences in the mean after averaging restore it. | [Quadratic](Vohra/LotteryValues/Quadratic.lean) · [Interim](Vohra/LotteryValues/Interim.lean) |
| 6.2.2 | 116 | Scope | With increasing differences before averaging, all neighbor and participation checks pass but the top type gains 1 by claiming the lowest. The interim assumption suffices. | [Neighbors](Vohra/LotteryValues/Neighbors.lean) · [Interim](Vohra/LotteryValues/Interim.lean) |
| 6.2.3 | 116 | Scope | For quadratic values, means rise from 3/2 to 2 but the low price minus the high price must be at most 1/2 and at least 1. | [Quadratic](Vohra/LotteryValues/Quadratic.lean) · [Interim](Vohra/LotteryValues/Interim.lean) |
| 6.2.4 | 117 | Holds | With a zero-price dummy and positive weight on each real type, optimal prices in the program that tests neighbors bind every downward step. The full truthfulness test can differ. | [Interim](Vohra/LotteryValues/Interim.lean) · [Program](Vohra/LotteryValues/Program.lean) |
| 6.2.5 | 121 | Holds | Winning probabilities are nonnegative by definition on page 118. The subset test is correct. Page 122 should sort from largest to smallest. | [Anonymous](Vohra/Border/Anonymous.lean) |
| 6.2.6 | 123 | Holds | For nonnegative, nondecreasing winning probabilities, checking all upper tails is equivalent to checking every subset. | [Tails](Vohra/Border/Tails.lean) |
| 6.2.7 | 124 | Scope | A bound of −1 meets the three printed hypotheses but makes the program infeasible. Nonnegative bounds in the auction restore feasibility. The printed transfer argument still needs repair. | [Optimal](Vohra/Border/Optimal.lean) · [Greedy](Vohra/Border/Greedy.lean) · [Program](Vohra/LotteryValues/Program.lean) |
| 6.2.8 | 127 | Holds | The top value m is positive, so an optimal multiplier has a positive upper tail. The arbitrary-score extension on page 128 goes further. | [Optimal](Vohra/Border/Optimal.lean) · [Multipliers](Vohra/Border/Multipliers.lean) |
| 6.3.1 | 138 | Refuted | With budget 79/40 and strictly decreasing masses and increasing hazards, every optimum first serves value 2 and the budget first binds at 3. Under the proof’s cutoff definitions (6.28) predicts value 1. At small budgets the two cutoffs can also coincide. | [Diagnostics](Vohra/Budget/Diagnostics.lean) · [Cutoff meanings](Vohra/CutoffReading/Reading.lean) · [Every optimum](Vohra/CutoffReading/Auction.lean) · [Small budgets](Vohra/Budget/Boundary.lean) |
| 6.5.1 | 143–144 | Holds | In Wilson’s voluntary optimum the bundle aligns with the ray. Its price sums each radius times the increase in length. | [Ray](Vohra/Wilson/Ray.lean) · [Paths](Vohra/Wilson/Paths.lean) |
| 6.5.2 | 145 | Holds | All rays have the same radial law in the uniform model. Their unique optimal lengths and prices therefore coincide. | [Grid](Vohra/Wilson/Grid.lean) |
| 6.5.3 | 146 | Proof | A radial path attains each optimal price. The comparison between two detours on page 148 reverses even at the optimum. Other shortest paths may tie. | [Paths](Vohra/Wilson/Paths.lean) · [Detour](Vohra/Wilson/Detour.lean) |
| 6.5.4 | 148 | Holds | The common radial schedule satisfies every cross-angle comparison and is optimal on Wilson’s grid with the chapter’s zero outside option. | [Grid](Vohra/Wilson/Grid.lean) · [Uniform](Vohra/Wilson/Uniform.lean) |
| 6.5.5 | 151 | Holds | An allocation increasing weakly in value admits payments deterring both horizontal lies. The claim concerns existence of suitable payments. | [Incentives](Vohra/Capacity/Incentives.lean) |
| 6.5.6 | 151 | Holds | Underreporting capacity first and then lowering value combines two downward inequalities into the required diagonal inequality. This reverses the order in the book and removes the need for monotonicity. | [Incentives](Vohra/Capacity/Incentives.lean) |
| 6.5.7 | 152 | Holds | With no capacity inflation, a downward capacity check and upward value check at the smaller capacity rule out this diagonal lie. | [Incentives](Vohra/Capacity/Incentives.lean) |
| 6.5.8 | 153 | Holds | Page 151 assumes both monotonicities. Adjacent comparisons suffice on each axis for the displayed values. The actual auction excludes upward capacity reports. | [Incentives](Vohra/Capacity/Incentives.lean) |
| 6.5.9 | 153 | Holds | Increasing differences and ordered quantities make the reverse inequality follow whenever the higher type is indifferent. | [Incentives](Vohra/Capacity/Incentives.lean) |
| 6.5.10 | 155 | Holds | The dummy and revenue maximization fix the first payment at the first quantity. Increasing capacity first and then value yields both price formulas. | [Paths](Vohra/Capacity/Paths.lean) · [Payments](Vohra/Capacity/Payments.lean) · [Revenue](Vohra/Capacity/Revenue.lean) |
| 6.5.11 | 157 | Refuted | With two bidders and two units, filling the supply earns at most 21/8 and withholding at negative printed scores earns at most 7/4. The truthful optimum earns 87/32. | [Diagnostics](Vohra/Capacity/Diagnostics.lean) · [All](Vohra/CapacityCases/All.lean) · [Anonymous](Vohra/Capacity/Anonymous.lean) |
| 6.5.12 | 158 | Refuted | The formula subtracts cumulative joint mass from 1 instead of the probability of that capacity. One bidder paying 1 already exceeds the printed bound of 0. | [Diagnostics](Vohra/Capacity/Diagnostics.lean) · [Revenue](Vohra/Capacity/Revenue.lean) · [All](Vohra/CapacityCases/All.lean) |

### 7 · Revealed preference

| Result | Page | Verdict | What the check showed | Lean |
|---|---:|---|---|---|
| 7.2.1 | 163 | Holds | For a finite matrix, the Afriat inequalities have a solution with positive multipliers exactly when every negative cycle includes a positive edge. Explaining demand under one budget needs a separate spending condition. | [GARP](Vohra/Rationality/GARP.lean) · [Demand](Vohra/Rationality/Demand.lean) |
| 7.2.2 | 163 | Scope | The row factors must be strictly positive as in the preceding system. Even one zero can hide a violation. The printed recursion also skips the second factor. | [GARP](Vohra/Rationality/GARP.lean) · [Diagnostics](Vohra/DemandChecks/Diagnostics.lean) · [Scaling](Vohra/DemandChecks/Scaling.lean) |
