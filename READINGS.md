# Which reading does the proof cover?

Pick the question that could change your answer. Each entry gives the printed page, the reading in context and a consequence that helps tell competing readings apart. The links go to the Lean statements. The [theorem guide](README.md#theorem-guide) spells out the hypotheses, and the [findings](FINDINGS.md) explain the verdicts.

For each of the 93 results, separate AI readers reconstructed the claim from the book and from the formal definitions and statements. A further pass compared those accounts against the sources, checked the surrounding assumptions and tested alternative readings. This is an interpretation review. Lean verifies the linked mathematical statements. It cannot certify that the translation captures the author’s intent. Short numerical illustrations explain the reasoning. Some follow by arithmetic from the general results.

[Try the worked example](INTERPRETATION.md) · [Voting](#voting-and-revelation) · [Networks](#networks-and-prices) · [Incentives](#incentives) · [Efficiency](#efficiency-and-auctions) · [Revenue](#revenue-and-budgets) · [Demand](#revealed-preference)

## Four distinctions worth checking first

- [3.4.2](#342) — Does a cycle lie on a possible trip, or only somewhere in the network?
- [4.2.2](#422) — Does a proposed lie preserve the frequencies of all reports?
- [4.6.1](#461) — Which information does the bidder already have when deciding?
- [5.4.5](#545) — Is one successful auction run enough, or must every permitted run work?

## Voting and revelation

Start with which votes can occur together. A rule for aggregating rankings, a rule picking one winner and a candidate’s choice to withdraw ask different questions.

### 2.1.1

**Can voters freely combine the orders x above y above z and y above z above x?**

Page 8 defines a group as exactly those backing a comparison. With both orders available, equations (2.1)–(2.3) imply that any group winning x over y wins x over z, and any group winning z over x wins y over x.

Lean assigns the first order to the group and the second to everyone else. Unanimity settles y over z and the group backs x against both rivals. Exchanging the groups gives the second implication.

Holds · p. 11 · [Lean 1](Vohra/Arrow/Constraints.lean#L112)

### 2.1.2

**What value does the table give an impossible vote split with no supporters?**

Given an allowed ballot ranking x above y above z, equations (2.6)–(2.7) link each group’s wins. Winning x over y and y over z implies winning x over z, while z over x requires z over y or y over x.

Lean derives both bounds from (2.1)–(2.3) using page 9’s defaults of zero for empty support, one for full support and the forced order for other impossible splits. This works even when no ballot ranks z above x.

Holds · p. 11 · [Lean 1](Vohra/ChoiceChecks/TwoVoters.lean#L41) · [Lean 2](Vohra/ChoiceChecks/TwoVoters.lean#L16)

### 2.1.3

**Can every voter independently choose any ballot from the same set of strict rankings?**

Page 10 requires an allowed ballot for each occupied group among a triple’s six orders. Strict social rankings respecting unanimity and pairwise independence correspond exactly to tables that honor unanimous votes, choose one side per split and prevent cycles.

Lean verifies both directions with page 9’s defaults for a nonempty electorate and ballot set. If a smaller ballot set forces x above y, an unused table entry can change even though the same ranking rule still works on every remaining profile.

Holds · p. 12 · [Lean 1](Vohra/ChoiceChecks/Decisions.lean#L200) · [Lean 2](Vohra/ChoiceChecks/Decisions.lean#L218)

### 2.1.4

**Are all strict rankings of at least three alternatives available to each voter?**

For finitely many voters, page 13 identifies the tables satisfying unanimity, complementary decisions and every cycle test. A group wins a comparison exactly when it contains one particular voter, the same voter for every pair.

Lean proves that the entire social ranking must copy that voter at every profile and that copying any fixed voter works. Choosing a different voter for each pair would miss this conclusion.

Holds · p. 13 · [Lean 1](Vohra/Arrow/Impossibility.lean#L76) · [Lean 2](Vohra/Arrow/Impossibility.lean#L105)

### 2.1.5

**Can all six groups in the proposed cycle test occur together in one allowed profile?**

The last line under (2.8) on page 14 requires a single allowed combination of strict ballots. Testing those combinations for cycles, unanimity and one winning side per attainable split characterizes the social rankings that respect unanimity and decide each pair independently.

Lean permits linked ballots. If two voters must submit identical rankings, finding one order and its reverse in separate elections gives no reason to test a split where each voter uses a different one.

Holds · p. 14 · [Lean 1](Vohra/ChoiceChecks/Cells.lean#L110) · [Lean 2](Vohra/ChoiceChecks/Cells.lean#L69)

### 2.2.1

**Does every voter still put the winner above each option previously below it?**

Page 15 describes truthful voting as dominant, and (2.10) allows unchanged outcomes. With finitely many voters and unrestricted strict ballots, if nobody can gain by misreporting alone, the winner must stay chosen whenever every voter preserves each comparison in the winner’s favor.

The proof changes one ballot at a time and handles rearrangements above the winner. Keeping x second while changing y, x, z to z, x, y loses x’s advantage over z, so that change is outside the guarantee.

Proof · p. 15 · [Lean 1](Vohra/Arrow/Choice.lean#L88)

### 2.2.2

**Did y lose with x and y occupying the first two places on every ballot?**

Under page 15’s conditions, unanimously beaten options lose and winners survive changes preserving each favorable comparison. Page 16 tests pairs at the top to show that with finitely many voters and unrestricted rankings of at least three options, one fixed voter’s favorite always wins.

Lean verifies the theorem. With everyone ranking y above x, a third option can win when everyone puts it first, yet y wins when everyone puts y first, so one arbitrary loss cannot exclude y.

Proof · p. 16 · [Lean 1](Vohra/Arrow/Choice.lean#L180) · [Lean 2](Vohra/ChoiceChecks/Choice.lean#L175)

### 2.2.3

**Does the rule reject every unanimously beaten option even when voters disagree on first place?**

Page 15 excludes any option everyone ranks below one common rival. With finitely many voters and unrestricted strict rankings of at least three options, a rule choosing one winner that also prevents profitable unilateral lies must choose one fixed voter’s favorite.

Lean verifies the conclusion and checks why page 7’s minimum of three alternatives matters. With just two, a majority of three voters satisfies both conditions, yet any one voter can be outvoted.

Holds · p. 17 · [Lean 1](Vohra/Arrow/Choice.lean#L187) · [Lean 2](Vohra/Arrow/Majority.lean#L55)

### 2.2.4

**Can the losing candidate put the current winner last while all votes stay fixed?**

Page 18 lets each candidate rank the others freely after placing themselves first. With only voters’ rankings determining results, if no candidate can gain by leaving under any such ranking, withdrawing any single loser leaves the winner unchanged.

Lean tests a possible replacement by putting that candidate second on the loser’s own list. A changed winner would make leaving profitable, while an unchanged winner satisfies the stability condition.

Holds · p. 18 · [Lean 1](Vohra/Arrow/Candidacy.lean#L42)

### 2.2.5

**Does everyone rank every member of one nonempty group above every outsider?**

Page 19 starts with a single candidate and adds one at a time. Under page 18’s election conditions, the winner with everyone running must belong to any finite nonempty group all voters place ahead of the rest.

Lean uses unanimity with everyone running and the fact that losing candidates can leave without changing the result. If one voter ranks x, y, z and another ranks y, x, z, either x or y must win.

Holds · p. 18 · [Lean 1](Vohra/Arrow/Candidacy.lean#L60)

### 2.2.6

**Are x and y first and second in either order, with exactly the same voters preferring x?**

Under page 18’s election conditions, page 19 fixes a finite field of at least three candidates and puts x and y first and second in either order. Once each voter’s order of those two is fixed, lower ranks cannot change the winner.

Lean verifies the conclusion and repairs the induction. On ballots 12435 and 21435, putting 4 last leaves 5 ahead of 4, while inserting 4 between 3 and 5 restores the required order.

Proof · p. 19 · [Lean 1](Vohra/ChoiceChecks/Tail.lean#L36) · [Lean 2](Vohra/ChoiceChecks/Tail.lean#L145)

### 2.2.8

**Could the three sets of supporters come from one ranking of the triple per voter?**

Under page 18’s conditions, definition 2.2.7 records winners with each pair atop all ballots and everyone running. For any division among six orders, at most two wins can occur among x over y, y over z and z over x.

Lean proves the cycle bound for any electorate and a finite field of at least three candidates. With finitely many voters, one fixed voter also gets their favorite remaining candidate before and after each single withdrawal.

Holds · p. 19 · [Lean 1](Vohra/Arrow/TopPair.lean#L67) · [Lean 2](Vohra/Arrow/Candidacy.lean#L197)

### 2.3.1

**Does one strategy per agent, based only on that agent’s type, work for every profile?**

Page 21 fixes one collection of strategies for all type profiles. If these strategies deliver the rule everywhere and each agent does at least as well as with any deviation against any opposing actions, truthful direct reporting is weakly dominant.

Lean proves the converse for direct implementation too. With ties, choosing a different equilibrium after seeing everyone’s types can deliver a rule that no single choice of dominant strategies implements across all profiles.

Holds · p. 22 · [Lean 1](Vohra/Revelation.lean#L66) · [Lean 2](Vohra/ChoiceChecks/Bridge.lean#L161)

## Networks and prices

A walk is one trip. A flow can also circulate somewhere else. This distinction matters before you use shortest paths to set prices.

### 3.3.1

**After subtracting any finite lower bounds, is every remaining arc flow nonnegative?**

Page 30 adopts zero lower bounds. In a finite network, shipments on simple supply-to-demand paths and simple cycles determine unique arc totals, and every nonnegative flow meeting those balances admits such a decomposition.

Lean proves both directions with positive shipments, omitting unused routes. As page 32 cautions, the same arc totals can hide different deliveries when two suppliers send goods through one junction to two customers.

Scope · p. 31 · [Lean 1](Vohra/Network/Decomposition.lean#L121) · [Lean 2](Vohra/Network/Decomposition.lean#L153)

### 3.4.1

**Could some of this unit flow circulate around a free cycle?**

Page 33 considers all nonnegative flows sending one net unit between distinct connected endpoints in a finite directed network without capacity limits. Every extreme flow has integer arc amounts, even when several shipments tie for lowest cost.

Lean shows that exactly the simple paths carrying one unit are extreme. The proof on page 33 overlooks free cycles, since a shipment with one free round trip averages the shipments with zero and two such trips.

Proof · p. 33 · [Lean 1](Vohra/Network/Extreme.lean#L99) · [Lean 2](Vohra/FlowChecks/Extreme.lean#L59)

### 3.4.2

**Can the shipment circulate somewhere the traveller can never visit?**

Page 33 assumes a route exists in a finite network and equates finding the cheapest walk with sending one unit at minimum cost. Page 34 tests for negative cycles everywhere because the flow can circulate independently without capacity limits.

The global test works for the flow problem in the proof. If the only route costs 1, a disconnected cycle costing −1 leaves that distance unchanged while unrestricted flow costs fall without bound. For a walk, test only cycles on possible trips.

Refuted · p. 34 · [Lean 1](Vohra/Network/Finite.lean#L97) · [Lean 2](Vohra/FlowChecks/Minimum.lean#L42)

### 3.4.3

**Can you get back to the starting node, and what does that trip cost?**

Suppose every node can reach every other and prices can satisfy the limits on price increases in (3.1). Page 35 sets any starting price to zero, shows outward distances work as prices and bounds all feasible prices using both directions.

Lean proves every price between minus the return distance and the outward distance is possible at a chosen destination. With only two arcs costing −2 outward and 5 back, that range runs from −5 to −2.

Holds · p. 35 · [Lean 1](Vohra/Network/Paths.lean#L121) · [Lean 2](Vohra/GraphChecks/Prices.lean#L90)

### 3.4.4

**Must some finite trip attain the distance you need?**

Page 36 defines distance as the greatest lower bound on finite walk costs. In a strongly connected network of any size, these distances from a fixed source are finite for every destination exactly when all finite cycles have nonnegative cost.

Lean uses any return walk to bound outward costs from below, even without the direct return arc used on page 37. It also verifies an uncountable network where every trip to the sink costs more than its distance of zero.

Proof · p. 36 · [Lean 1](Vohra/Network/Paths.lean#L99) · [Lean 2](Vohra/GraphChecks/Infinite.lean#L197)

## Incentives

Unless the entry says otherwise, fix all other reports. A truthful price makes an honest report at least as good as any alternative for someone who values the assigned outcome and subtracts the charge. The price may depend on the others’ reports. For lotteries, use expected values.

### 4.2.1

**Could rotating three reports raise total value even if every pairwise swap loses?**

For at least two agents, charges can make truth weakly dominant exactly when no finite cycle increases total private value by having each type report its predecessor. Equation (4.2) applies separately to every agent and every choice of others’ reports.

The test also covers infinite type sets and agents with different report spaces. If each of three types values its own outcome at 2, the next at 3 and the previous at 0, each swap loses 1 but a rotation gains 3.

Holds · pp. 40–41 · [Lean 1](Vohra/IC/Basic.lean#L52) · [Lean 2](Vohra/Interpretation/Scope.lean#L27)

### 4.2.2

**Counting each type equally, does the plan preserve how often each report appears?**

Page 42 asks only for probabilities summing to one for each true type. The flow balances in (4.6) on page 41 also preserve how often each report appears. With that balance, no profitable reshuffling of a finite set of reports characterizes implementability.

For values 1 and 2, selling only to a high report at a charge of 1½ makes honesty optimal. Both types reporting high increases total gross value by 1. This meets the page 42 definition but fails the balance needed to cancel charges.

Refuted · p. 42 · [Lean 1](Vohra/IC/Reporting.lean#L73) · [Lean 2](Vohra/IC/Reporting.lean#L91) · [Lean 3](Vohra/ReportLaws/Permutations.lean#L105)

### 4.2.3

**Which outcomes can this person obtain while everyone else keeps their report fixed?**

Page 41 restricts the menu to those outcomes. Under truthful payments, each agent’s assigned outcome maximizes private value minus price over that menu, allowing ties, and page 42 permits a different menu for each set of others’ reports.

Lean shows every truthful payment rule charges equally for reports yielding the same outcome. If one report buys it for 4 and another for 6, the type paying 6 gains 2 by switching.

Holds · p. 42 · [Lean 1](Vohra/IC/Basic.lean#L98) · [Lean 2](Vohra/IC/Revenue.lean#L25)

### 4.2.4

**Whose values count when measuring the cost of switching from A to B?**

Page 43 takes the greatest lower bound of B’s value minus A’s among types assigned B. Truthful charges exist exactly when every finite cycle of attainable outcomes has nonnegative cost for every agent and every choice of others’ reports.

Lean explicitly checks for a real lower bound as part of the test. If the differences include −1, −2, −3 and so on, no real price difference can satisfy them all, and a cost of minus infinity makes the round trip negative.

Holds · p. 43 · [Lean 1](Vohra/IC/Revenue.lean#L65)

### 4.2.5

**Does every increase in allocation add strictly more value for each higher type?**

Page 43 assumes real types and outcomes, nondecreasing values in the outcome and strictly increasing gains across types. With others’ reports fixed, charges can make truth optimal exactly when a higher report never receives less.

The proof covers arbitrary linearly ordered types and outcomes with strictly increasing differences. If a larger award lowers the lower type’s value by 3 but the higher type’s by only 1, a price cut of 2 separates them.

Holds · p. 43 · [Lean 1](Vohra/IC/Ordered.lean#L105) · [Lean 2](Vohra/IC/Ordered.lean#L124)

### 4.2.6

**Can the agent report every intermediate list of outcome values between these two lists?**

Page 45 treats each coordinate as the value of one of finitely many possible awards. For any two reports and any positive tolerance, page 46 subdivides their segment so the trip out and back costs at most that tolerance.

Each step costs the arriving type’s value for its own award minus its value for the previous award. Lean proves that bisecting every step halves the combined cost, taking 8 to 1 after three rounds.

Holds · p. 46 · [Lean 1](Vohra/IC/RoundTrip.lean#L20) · [Lean 2](Vohra/IC/RoundTrip.lean#L42)

### 4.2.7

**Are there finitely many possible awards, or just finitely many prizes in each lottery?**

For finitely many awards on a closed convex set of value vectors, truthful prices exist exactly when swapping any two reports’ awards cannot increase their combined value. Page 50 distinguishes a finite list of prizes from the lotteries over them.

Lean proves the swap test even without closedness, as page 48 suggests. It constructs prices locally and subdivides triangles, avoiding the assumption on page 47 that a closed plane section must be compact.

Proof · p. 46 · [Lean 1](Vohra/IC/SaksYu.lean#L79) · [Lean 2](Vohra/IC/SaksYu.lean#L63)

### 4.2.8

**Can prices be set independently on lines that share a report?**

Page 48 tests every line through the closed convex set of value vectors, including directions in which several values change together. With finitely many awards, separate truthful prices on each line suffice for one global schedule.

Lean needs only the segment joining each pair of reports. Its prices rule out a profitable swap, so the global schedule exists even if the original price lists assign different amounts to a shared report.

Holds · p. 48 · [Lean 1](Vohra/IC/SaksYu.lean#L90)

### 4.2.9

**What is a fixed lottery worth halfway between two reports?**

Page 50 values a lottery by weighting each outcome’s value by its probability. On a convex set of value vectors, each fixed lottery’s value at the midpoint is the average of its endpoint values, even if the rule changes lotteries there.

Lean verifies that any pair of reports admits a finite trip out and back below any positive cost bound. The bound concerns the sum in both directions, and halving a negative cost moves it closer to zero.

Holds · p. 50 · [Lean 1](Vohra/IC/RoundTrip.lean#L42) · [Lean 2](Vohra/IC/Chords.lean#L168)

### 4.2.10

**Does the cycle test allow extra stops between the three corners?**

For lotteries valued by expectation on a convex set of value vectors, page 51 tests every finite cycle with at most three corners. Page 47 counts corners of the smallest convex region containing the reports, allowing additional stops even inside a triangle.

The proof needs only trips following three sides in turn, with any number of intermediate stops on each side. Corners may coincide, so a trip between two reports and back counts. Cutting a cycle can expose new corners, a step missed on page 51.

Proof · p. 51 · [Lean 1](Vohra/IC/TriangleCycles.lean#L86)

### 4.2.11

**If the reports all lie on a line, which sections does the test examine?**

Page 47 cuts a convex domain by a plane through three reports, possibly missing the origin. For lotteries valued by expectation, page 51 says truthful prices on every such section suffice, implicitly assuming at least two dimensions as on page 52.

Lean verifies the plane test in that setting. On a line there are no two-dimensional sections to check, so Lean’s alternative tests every filled triangle, including those that collapse to a segment or point.

Scope · p. 51 · [Lean 1](Vohra/IC/LinePrices.lean#L71) · [Lean 2](Vohra/ContinuousValues/Planes.lean#L57)

### 4.2.12

**Can a fixed lottery’s value jump up at the boundary report receiving it?**

On a convex domain of dimension at least two, page 52 claims truthful prices on every plane suffice if every lottery over finitely many outcomes has convex value. Its proof assumes a supporting slope even at endpoints.

Lean verifies truthful prices on every plane in a cube, yet four corners valuing their awards at 2 and the next at 3 force impossible price increases. Excluding upward jumps along segments at receiving reports restores the theorem.

Refuted · p. 52 · [Lean 1](Vohra/DomainChecks/Cube.lean#L29) · [Lean 2](Vohra/ContinuousValues/Planes.lean#L57)

### 4.2.13

**What if the test even allows backtracking on each line?**

Equation (4.12) says inserting any point between two reports cannot increase the cost of that step. With convex lottery values on a convex domain, page 53 claims this makes separate truthful prices on each line sufficient.

Example 11 meets the printed test. Even demanding equal costs for all walks on each line leaves a continuous nonlinear lottery example with a triangle of cost −3. A separate example uses just three actual allocations and a boundary jump, giving −1.

Refuted · p. 53 · [Lean 1](Vohra/Simplex.lean#L110) · [Lean 2](Vohra/LineReading/Valuations.lean#L179) · [Lean 3](Vohra/LineReading/Finite.lean#L149)

### 4.2.14

**Can each person value every outcome separately, even when only someone else’s allocation changes?**

Page 54 assumes unrestricted nonnegative values, a finite set of at least three outcomes that can all win, and payments making honesty dominant. Each winner maximizes weighted value minus an outcome constant, with the same nonnegative weights throughout and at least one positive.

Lean scales the weights to sum to one and allows ties. With just two outcomes, choosing yes exactly when both agents weakly prefer it makes honesty dominant at zero prices, yet no such weights and constants explain the choices.

Holds · p. 54 · [Lean 1](Vohra/Roberts/Affine.lean#L93) · [Lean 2](Vohra/Roberts/Examples.lean#L62)

### 4.2.15

**Can you use a different winning profile to price each leg of the cycle?**

Page 59 confirms the unrestricted nonnegative values implicit on page 54. For a truthful rule reaching all three or more outcomes, one set of nonnegative weights totaling one must make every cycle nonnegative, using the infimum of each destination’s weighted advantage when chosen.

Lean uses the outcome constants from Roberts’s theorem to prove finite arc costs, even if their infima are never attained. The outline on page 55 overreaches when it transfers exact sums between pairs, since ties can permit a zero sum for only some pairs.

Proof · p. 54 · [Lean 1](Vohra/Roberts/Affine.lean#L69) · [Lean 2](Vohra/AffineLemmas/Ties.lean#L172)

### 4.2.16

**Did every agent’s value of A minus their value of B strictly increase?**

Page 55 compares whole profiles even though its hint changes one report. Starting from any win for A, a strict increase for everyone in A’s advantage over B rules out B at the new profile, leaving other outcomes possible.

Lean uses an intermediate profile and the individual comparisons in (4.8). With both agents still valuing A and B at 2, lowering their outside values from 1 to 0 can switch the winner from A to B.

Holds · p. 55 · [Lean 1](Vohra/Roberts/Comparison.lean#L77) · [Lean 2](Vohra/AffineLemmas/Ties.lean#L105)

### 4.2.17

**Do you take the largest signed difference across agents before comparing winning profiles?**

For any A and B, page 56 takes the largest individual value of B minus A at each profile choosing B. Those maxima have a finite greatest lower bound even if no profile achieves it.

A profile choosing A rules out arbitrarily low maxima. If A and B differ and the greatest lower bound is 2, some winning profile for B gives each agent a difference of exactly 2.1. The proof works for every amount strictly above 2.

Holds · p. 56 · [Lean 1](Vohra/AffineLemmas/Gaps.lean#L152) · [Lean 2](Vohra/AffineLemmas/Gaps.lean#L175)

### 4.2.18

**When reversing A and B, do you also switch which winning profiles count?**

Equations (4.11)–(4.16) on page 56 exclude both positive and negative sums. For every pair, the infimum of the largest individual advantage of B over A when B wins equals the negative of its counterpart when A wins.

The equality even holds for comparisons of an outcome with itself. For two distinct outcomes, one may win every tie. A tie favoring the other outcome need never occur.

Holds · p. 56 · [Lean 1](Vohra/AffineLemmas/Gaps.lean#L186) · [Lean 2](Vohra/AffineLemmas/Ties.lean#L154)

### 4.2.19

**Do the two steps end at an outcome different from where they began?**

For any winning gaps of B over A and C over B, equations (4.17)–(4.19) split any positive increment evenly between the steps. All agents’ sums plus that increment can occur together as C’s advantages over A when C wins.

Lean requires only that A differ from C, although the printed construction uses three distinct outcomes. If A equals C, two attainable zero gaps plus 1 would give a difference of 1 between A and itself.

Scope · p. 56 · [Lean 1](Vohra/AffineLemmas/Gaps.lean#L200) · [Lean 2](Vohra/AffineLemmas/Ties.lean#L273)

### 4.2.20

**Does the second arc return to the start or end at one fixed outcome?**

Page 57 leaves the second destination unspecified. Equation (4.9) and the contradiction on page 58 support testing every two-outcome round trip for nonnegative cost with the same weights, to rule out negative cycles.

Lean proves that passing the round-trip test is equivalent to having finite arc costs and no negative cycle. With at least three outcomes, testing every two-step walk to one fixed destination also suffices.

Scope · p. 57 · [Lean 1](Vohra/AffineLemmas/Arcs.lean#L118) · [Lean 2](Vohra/AffineLemmas/Arcs.lean#L272)

### 4.2.21

**Does the extra round trip start at the winner of the first comparison?**

Page 57 takes any winning gaps of B over A and adds any winning gaps from B to C and back. Applying 4.2.19 twice adds twice the same positive amount to each total, making the new gaps over A attainable when B wins.

Lean allows any C provided A differs from B. Even with three distinct outcomes, dropping the increases can fail when the attainable gaps (0, 1), (0, −2) and (0, 0) sum to an unattainable (0, −1).

Scope · p. 57 · [Lean 1](Vohra/AffineLemmas/Geometry.lean#L148) · [Lean 2](Vohra/AffineLemmas/Ties.lean#L203)

### 4.2.22

**Can you vary both chosen sums slightly in every direction and still attain them?**

Page 57 adds winning gaps in opposite directions for any pair of outcomes. Every segment joining two sums in the interior stays in the interior, where all sufficiently small changes remain attainable.

Lean verifies convexity, but the proof asks more by starting with arbitrary attainable sums. A truthful rule can allow (0, 1) and (0, −1) while their midpoint, zero, lies on the boundary.

Proof · p. 57 · [Lean 1](Vohra/AffineLemmas/Geometry.lean#L202) · [Lean 2](Vohra/AffineLemmas/Ties.lean#L234)

### 4.2.23

**Are the two outcomes distinct in each pair, with the weights held fixed?**

Page 58 says every pair, but the outline on page 55 concerns cycles through two outcomes. A negative round trip for one pair forces a negative round trip for every distinct pair under the same weights.

If one agent always decides and the weights count only the other, a two-outcome round trip can have cost unbounded below, yet a trip from an outcome to itself costs zero. With finite costs on all arcs the negative premise is impossible here.

Scope · p. 58 · [Lean 1](Vohra/AffineLemmas/Arcs.lean#L258) · [Lean 2](Vohra/AffineLemmas/Ties.lean#L254)

### 4.3.1

**Must a shortest route actually exist between every pair of attainable outcomes?**

For a fixed rule admitting truthful prices, price differences are unique exactly when opposite distances sum to zero for each attainable pair, holding others’ reports fixed. Footnote 18 on page 61 takes the greatest lower bound over all finite paths.

Lean verifies the test even for infinitely many outcomes. If only the top type values and receives the object, at value 1, the distances are 1 and 0, correctly allowing different truthful price differences.

Holds · p. 61 · [Lean 1](Vohra/IC/Revenue.lean#L106) · [Lean 2](Vohra/DomainChecks/OutcomeGraph.lean#L41)

### 4.3.2

**Is the claim about this one rule or all rules, and is the margin uniform?**

Page 62 names one rule, but the surrounding argument concerns every implementable rule with finitely many outcomes. A split lets each type prefer one of two disjoint groups of priced offers by its own positive margin, with both groups attracting types.

For one rule offering both outcomes, a separate menu can split the types even when the rule forces equal prices. Across all rules, uniqueness of price differences requires ruling out a split by one common positive margin. Separate margins can shrink to zero.

Refuted · p. 62 · [Lean 1](Vohra/IC/SplitExamples.lean#L66) · [Lean 2](Vohra/IC/SplitExamples.lean#L19) · [Lean 3](Vohra/IC/Split.lean#L130)

### 4.3.3

**Does each division of attainable outcomes have a pair whose direct costs cancel across it?**

Page 63 assumes truthful prices exist and checks every division into two nonempty groups. One pair across each division must have opposite direct costs adding to zero, so any two outcomes can be linked by a finite chain of such pairs.

Lean proves this suffices for unique price differences. If the direct costs from A to B and back are 2 and −2, they fix B’s price exactly 2 above A’s, and the same reasoning works along a chain.

Holds · p. 63 · [Lean 1](Vohra/IC/Revenue.lean#L130)

### 4.3.4

**Does the chosen outcome jump, or does the value of a fixed outcome jump?**

For finitely many outcomes on a connected type set, page 64 requires each outcome’s value to vary continuously with type. The statement says the rule reaches every outcome overall, but the proof fixes others’ reports and uses only the attainable outcomes.

Lean proves that any two truthful price lists for those outcomes differ by a constant even if the choice jumps. In Example 9 the value itself jumps, allowing prices 0 and 1/2 for one outcome while the other stays free.

Holds · p. 64 · [Lean 1](Vohra/GrovesConverse/Domains.lean#L66) · [Lean 2](Vohra/TypeExamples/Jump.lean#L107)

### 4.3.5

**Must a retailer’s share rise with its demand in all three cases?**

For each retailer, fix other reports and vary demand in (0,1]. Page 66 considers continuous shares strictly below demand, strictly above until equality at one, or nondecreasing with a single crossing from above to below.

With one unit to share and a unit loss per unmet unit, Lean proves truthful refunds exist and are unique up to shifts depending on others’ reports. Its proof covers zero shares, where the iteration on page 67 can leave the domain.

Proof · p. 66 · [Lean 1](Vohra/IC/Rationing.lean#L143) · [Lean 2](Vohra/FullRationing/Profiles.lean#L162)

### 4.3.6

**What if the retailers request less than one unit between them?**

Page 68 divides each retailer’s demand in (0,1] by total reported demand, distributing the entire unit even when shares exceed requests. Under page 65’s unit loss per unmet unit, truthful payments exist and are unique up to shifts depending on others’ reports.

Lean verifies one schedule that refunds each retailer the smaller of the others’ combined demand and their combined share. If two retailers request a quarter each, each gets half the unit and a refund of a quarter.

Holds · p. 68 · [Lean 1](Vohra/FullRationing/Proportional.lean#L169) · [Lean 2](Vohra/FullRationing/Proportional.lean#L192)

### 4.4.1

**Can a buyer claim a boundary type to get a better deal?**

On page 69 the stated test requires continuous, convex truthful utility and checks the assigned slope only in the relative interior. Yet (4.23) bounds what any type can gain from any report, including boundary reports.

Lean verifies the corrected test for truthful pricing with bounded allocations and support at every report. On [0,1], giving the good free only at zero leaves truthful utility constantly zero, yet type 1 gains 1 by claiming zero and no prices repair the rule.

Refuted · p. 69 · [Lean 1](Vohra/IC/Subgradient.lean#L69) · [Lean 2](Vohra/IC/Subgradient.lean#L87)

### 4.4.2

**Can allocations grow without bound as a smooth path approaches a boundary type?**

For dot-product values on a convex type set, pages 69–70 require that no two types gain in total by swapping allocations and all piecewise smooth paths with the same endpoints give equal integrals. Differentiability appears in the preceding illustration.

Lean proves both tests together characterize truthful pricing when allocations stay bounded on compact subsets, as lotteries over finitely many outcomes do. With unbounded allocations, a truthful rule gives integral 1 along a straight line and 0 along a parabola with the same endpoints.

Scope · p. 70 · [Lean 1](Vohra/Contour/Riemann.lean#L84) · [Lean 2](Vohra/Contour/Unbounded.lean#L187)

### 4.4.3

**When measuring how value changes with type, which outcome do you hold fixed?**

On a convex type set, page 73 assumes convex values with supporting slopes everywhere, no profitable swaps in total and no cost increase from splitting a step. Page 52 suggests taking each slope with the outcome at that report fixed.

For any such choice of slopes, Lean equates nonnegative weights on all finite cycles with zero integrals around all polygons or around all triangles. Testing triangles in one neighborhood per type suffices, even though page 73 says every neighborhood.

Scope · p. 73 · [Lean 1](Vohra/IC/ConvexValues.lean#L114) · [Lean 2](Vohra/IC/ConvexValues.lean#L128)

### 4.5.1

**Can incomparable signals give different values against the same rival reports?**

Equation (4.26) tests every deviation with rivals’ signals fixed. Read page 76’s uniform ordering as agreement between strict signal and value rankings at each such profile, and apply monotonicity to each bidder’s own chance of winning as on page 75.

Lean then proves that truthful prices exist exactly when winning chances never fall with own signal. Ranking signals only by unanimous comparisons across profiles misses a bidder who wins mismatches worth 0 and loses matches worth 1.

Scope · p. 76 · [Lean 1](Vohra/DomainChecks/Signals.lean#L21) · [Lean 2](Vohra/IC/Crossing.lean#L137)

### 4.5.2

**Whose signal can rise when you check whether the first bidder keeps a lead?**

Page 76 requires bidder one’s strict lead to survive at least as a tie whenever neither signal falls. The own-signal test on page 75 instead protects each winner as only their signal rises.

Both directions fail even with values strictly increasing in both signals. With values 2s+t and s+2t the efficient sale with ties to bidder one admits truthful prices despite failing the test. With s+2t and ½+s+t it passes yet bidder two loses when t rises from 0 to 1.

Refuted · p. 76 · [Lean 1](Vohra/DomainChecks/Signals.lean#L59) · [Lean 2](Vohra/DomainChecks/Signals.lean#L99)

### 4.5.3

**Who wins a tie reached when the current winner raises only their own signal?**

Page 76 gives a sufficient condition for truthful pricing of a highest-value sale with signals in [0,1]. For every bidder and fixed rival signals, their advantage over the best rival crosses zero at most once from below, leaving ties unspecified.

Lean proves every tie rule works exactly when raising a leader’s own signal makes them the sole leader, even from a tie. In a three-bidder example, truthful pricing works if bidder two wins the tie at signal 1 and fails if bidder one wins.

Scope · p. 76 · [Lean 1](Vohra/DomainChecks/TieRules.lean#L20) · [Lean 2](Vohra/DomainChecks/TieRules.lean#L60)

### 4.6.1

**Does knowing your own value tell you anything about the rival’s bid?**

Page 77 assumes independent types and finite expected values for every truth and report, even when values depend on rivals. Equation (4.31) averages the value lost by reporting the next type in a cycle over the same distribution of truthful rival reports.

With independent types the cycle test on averages tells us whether truthful prices exist. If the rival’s type always matches yours, a fee for mismatches can make truth optimal despite a negative cycle of average losses. An extra clue before bidding also changes which deviations are possible.

Holds · p. 78 · [Lean 1](Vohra/BayesMeasure/Profiles.lean#L98) · [Lean 2](Vohra/BayesMeasure/Interim.lean#L243) · [Lean 3](Vohra/Interpretation/Scope.lean#L55)

## Efficiency and auctions

The comparisons here use private values less charges. The seller can keep goods where the assignment rules permit this. A VCG charge measures the loss a winning buyer imposes on everyone else. The core records divisions of total value that no group can improve on by acting alone.

### 5.1.1

**Does the rule actually reach the highest reported total at every combination of reports?**

Page 79 assumes a maximum exists and allows ties. With private values and payoff equal to value minus payment, equation (4.1) asks for payments making honesty at least as good as any other report, whatever the others say.

Lean constructs such payments for any choice among winners. Charge each person an amount independent of their own report minus everyone else’s reported value for the chosen outcome.

Holds · p. 79 · [Lean 1](Vohra/Efficiency/Groves.lean#L63) · [Lean 2](Vohra/Efficiency/Groves.lean#L51)

### 5.2.1

**Do all buyers’ fractional shares come from the same mixture of feasible assignments?**

Pages 85–86 concern the relaxation allowing fractional shares. Each buyer’s share of each bundle is bounded by the combined weight of assignments giving it to that buyer, with nonnegative weights totaling at most one as clarified on page 100.

Lean proves that one whole assignment matches the fractional maximum even for nonnegative real values. Unused weight contributes zero, and two assignments tied at 6 can also yield 6 in an equal mixture.

Proof · p. 86 · [Lean 1](Vohra/Efficiency/Packages.lean#L155) · [Lean 2](Vohra/Efficiency/Packages.lean#L131)

### 5.2.2

**When a bidder leaves, can everyone else compete again for all the goods?**

Page 87 removes just one bidder and lets the others maximize their total value again. At every optimum of the personalized pricing problem DP3, each bidder’s surplus is at most the resulting loss in total value.

Lean also establishes the separate attainment discussed on page 88. If removing one buyer lowers the maximum from 10 to 6, that buyer can receive 4 in some optimum, while others may need a different optimum to reach their limits.

Holds · p. 87 · [Lean 1](Vohra/Efficiency/Core.lean#L92) · [Lean 2](Vohra/Efficiency/Core.lean#L104)

### 5.3.1

**Can the seller quote different prices to different buyers for the same bundle?**

Page 87 defines the core by dividing maximum value so every group gets at least what it could earn independently. Groups with the seller can allocate all goods among their buyers, while groups without the seller earn zero.

Lean proves precisely these divisions admit optimal personalized prices. It completes page 88 by pricing every bundle, even unassigned ones, at the buyer’s value minus their share or zero, whichever is greater.

Proof · p. 87 · [Lean 1](Vohra/Efficiency/Core.lean#L53) · [Lean 2](Vohra/Efficiency/Core.lean#L33)

### 5.3.2

**Do all the individual removal calculations start from the same full market?**

Equation (5.4) requires the loss from removing any group to cover the sum of its members’ separate removal losses. Footnote 8 on page 88 distinguishes this from repeating the test in every smaller market.

Lean proves this condition is necessary and sufficient for all buyers to receive their individual contributions together in the core. Giving the seller the remainder then uniquely minimizes seller revenue among core divisions.

Holds · p. 88 · [Lean 1](Vohra/Efficiency/Core.lean#L126) · [Lean 2](Vohra/Efficiency/Core.lean#L146)

### 5.4.1

**Can the seller satisfy every proper subset of these bidders but never all of them?**

Pages 91–94 consider assignments maximizing revenue that give each bidder a demanded bundle or nothing. At least one must exist, and the group must consist of bidders with positive surplus whom no such assignment serves together, though every proper subgroup can be served.

Raising the demanded prices of just this group by one satisfies the constraints on page 92. Each member’s proposed surplus falls by one and the seller’s rises by the group size minus one. The sign restriction printed on page 94 conflicts with that fall.

Proof · p. 94 · [Lean 1](Vohra/Ascending/Direction.lean#L75) · [Lean 2](Vohra/Ascending/OverdemandDual.lean#L53)

### 5.4.2

**Are values and prices whole numbers, with every tied best bundle marked up equally?**

Pages 91 and 95 count every bundle tied for highest value minus price. Under the integer assumption on page 82, adding one to each selected bidder’s demanded prices preserves every bidder’s previous best choices.

Lean proves this for any selected group. A bidder’s best payoff falls by one when selected, so net values of 2 and 1 become tied, while an initial runner-up at 1.5 would overtake the old winner.

Holds · p. 95 · [Lean 1](Vohra/Ascending/Step.lean#L62) · [Lean 2](Vohra/Ascending/Step.lean#L46)

### 5.4.3

**Can everyone already receive a best bundle when all prices are zero?**

Pages 95–96 start at zero and use unit increases. After each round some assignment maximizing revenue still gives each bidder a demanded bundle or nothing, and a shortage persists exactly until one such assignment satisfies everyone with positive surplus.

With unsold goods allowed, Lean proves the round count equals the sum of individual maximum values minus the best total value achievable together. Two buyers each wanting a different good can therefore clear at once.

Proof · p. 95 · [Lean 1](Vohra/Ascending/PrimalDual.lean#L77) · [Lean 2](Vohra/Ascending/PrimalDual.lean#L148)

### 5.4.4

**Does every round favor groups that leave out the same designated bidder?**

Page 96 fixes one bidder from the start. Only when every minimally undersupplied group includes that bidder may their prices rise, and at clearing their net payoff equals the loss of maximum total value caused by removing them.

Lean repairs the argument by showing that whenever this bidder must face an increase, all other active bidders can be served together. The stronger claim on page 96 that the entire market is minimally undersupplied can fail.

Proof · p. 96 · [Lean 1](Vohra/Ascending/Payments.lean#L118) · [Lean 2](Vohra/Ascending/Payments.lean#L185)

### 5.4.5

**Do you need every allowed choice of group to work, or just one successful sequence?**

Under (5.4), removing any group costs at least the sum of individual removal losses. Page 95 leaves group choice open. Reading page 97 as a guarantee for the stated procedure makes it a promise about every allowed run from zero.

Some sequence of choices works, though constructing it can use full valuations. A permitted two-round run charges buyer 3 the full 1 instead of zero. Even with strictly increasing values and a unique efficient split, a ten-round run charges 3 instead of 1.

Refuted · p. 97 · [Lean 1](Vohra/Ascending/Incentives.lean#L65) · [Lean 2](Vohra/Ascending/Counterexample.lean#L100) · [Lean 3](Vohra/AscendingReading/All.lean#L375)

### 5.4.6

**Can one buyer save money by sticking to the same lie throughout the auction?**

Page 99 says a buyer cannot gain by bidding according to one false set of values if everyone else is sincere and the group condition (5.4) holds. The next paragraph leaves bids that change their story open.

Buyer 3 values A at 3, B at 1 and both together at 4. Bidding as if those values were 2, 1 and 3 keeps A and cuts the bill from 3 to 2. The priority stays fixed, the final allocation is unique and (5.4) holds either way.

Refuted · p. 99 · [Lean 1](Vohra/AscendingReading/All.lean#L390) · [Lean 2](Vohra/AscendingReading/All.lean#L375)

### 5.4.7

**When bundles tie, do you count every best choice or just the bid?**

Page 91 counts every bundle maximizing value minus price, although each bidder names only one on page 103. Page 104 compares best payoffs first and counts tied choices only when payoffs match, which requires a strict first comparison.

Lean proves each bidder facing a raise loses surplus or keeps it with fewer choices, even with simultaneous raises. If two bundles tie for best at 5 and one price rises, the other still nets 5.

Scope · p. 104 · [Lean 1](Vohra/Ascending/Bundle.lean#L65) · [Lean 2](Vohra/Ascending/Bundle.lean#L40)

### 5.4.8

**Did the auction actually continue past the round you are examining?**

Step 3 on page 103 also occurs in the final round. Only if step 5 fails must someone with positive surplus miss their chosen bundle, triggering a price increase before the next round.

Lean proves that between any two rounds reached, nobody improves and someone loses surplus or keeps it with fewer ties. Two bidders valuing one good at 1 can still compete forever if the increases shrink fast enough.

Scope · p. 104 · [Lean 1](Vohra/Ascending/Bundle.lean#L178) · [Lean 2](Vohra/Ascending/BundleExamples.lean#L153)

### 5.4.9

**Can an increase push a bidder’s price above the bundle’s value?**

Step 6 on page 103 specifies a positive increase. Unit increases from zero, as suggested on page 91 for integer values, justify both page 104’s discrete payoffs and its claim that inactive bidders are indifferent among all bundles.

Lean bounds the number of rounds for any fixed increase and proves every stop maximizes total value with unit increases. With values 1 and 2, two increases of 3 can leave both bidders inactive and award the good to the lower bidder.

Scope · p. 104 · [Lean 1](Vohra/Ascending/BundleEnd.lean#L170) · [Lean 2](Vohra/Ascending/BundleExamples.lean#L98)

### 5.5.1

**For each old best bundle, can a new best bundle keep its unchanged-price items together?**

Page 105 requires this for every bidder whenever real item prices rise or stay fixed. Equation (5.4) compares the welfare lost by removing any group with the sum of separate losses measured from the full market.

Lean proves the group loss is at least that sum despite a gap on page 106. If two buyers each value one good at 5, removing the winner drops the least clearing price to zero and the loser now strictly prefers buying.

Proof · p. 105 · [Lean 1](Vohra/Items/Substitutes.lean#L83) · [Lean 2](Vohra/Items/Substitutes.lean#L71)

### 5.6.1

**May the auction offer a bidder money for receiving nothing at the start?**

For two goods and at least three bidders, page 108 fixes any buyer violating gross substitutes and varies opponents who satisfy it. Equation (5.6) requires identical price paths when every demand set agrees throughout the first path.

Rising prices chosen using bidders’ values from the start can tie every bundle and implement VCG. Requiring even a nonnegative opening quote for nothing on the relevant buyer and profile restores the impossibility for real values. The empty bundle on page 91 is free.

Scope · p. 108 · [Lean 1](Vohra/PriceDiscovery/Ties.lean#L132) · [Lean 2](Vohra/PriceDiscovery/Repair.lean#L72)

## Revenue and budgets

Check whether the claim concerns an average over rival bids or a particular bid profile. A winning chance for a type averages over both rivals and the allocation lottery. A virtual value is a revenue score that accounts for how a change affects the payments that can be collected from other types.

### 6.2.1

**Do higher types value each increase in mean quantity more even after averaging outcomes?**

Page 115 averages the values of actual awards, while equation (6.1) averages quantities. The proof from page 43 works when expected values depend on those means and each increase is worth strictly more to every higher type.

Lean proves truthful payments exist exactly for nondecreasing means under that assumption. With values q² and 2q², an equal chance of 0 or 3 followed by a certain 2 raises mean quantity but lowers mean square, making honesty impossible.

Scope · p. 115 · [Lean 1](Vohra/LotteryValues/Interim.lean#L61) · [Lean 2](Vohra/LotteryValues/Quadratic.lean#L123)

### 6.2.2

**At the same prices, have you checked both directions between every neighboring pair?**

Page 116 tests deviations to and from dummy zero, although Figure 6.2 draws only one arrow there. If higher types value each increase strictly more after averaging, the two checks per pair imply honesty against every report.

Lean verifies this implication. If the condition holds only before averaging, prices of 1, 5/3 and 5 can pass every neighbor check while the highest type earns 4 by reporting lowest and 3 by telling the truth.

Scope · p. 116 · [Lean 1](Vohra/LotteryValues/Interim.lean#L72) · [Lean 2](Vohra/LotteryValues/Neighbors.lean#L98)

### 6.2.3

**How much does each of two neighboring types gain from the same lottery change?**

For any nondecreasing schedule where higher types gain strictly more from every increase in expected allocation, equation (6.2) starts the dummy’s payment at zero. Each step adds the higher type’s expected gain in value from moving up one report.

These charges deter every misreport under the stronger assumption. With values q² and 2q², a lottery can make the mean rise yet force the difference between the low and high prices to be both at most ½ and at least 1.

Scope · p. 116 · [Lean 1](Vohra/LotteryValues/Interim.lean#L171) · [Lean 2](Vohra/LotteryValues/Quadratic.lean#L111)

### 6.2.4

**Does the revenue problem check only neighboring reports or every possible misreport?**

Page 117’s OPT1 checks only immediate neighbors and fixes the dummy’s price at zero. Given positive probability for each real type on page 110, every optimum makes each type indifferent to reporting one step lower, including the first type opting out.

Lean proves this for each chosen allocation without extra assumptions on how types value lotteries. In a separate three-type example, checking every report cuts the optimal top price from 5 to 4 and makes reporting the middle type strictly worse.

Holds · p. 117 · [Lean 1](Vohra/LotteryValues/Program.lean#L16) · [Lean 2](Vohra/LotteryValues/Neighbors.lean#L146)

### 6.2.5

**Are the proposed winning chances nonnegative and the same for every bidder of each type?**

Page 118 treats winning chances as nonnegative. For independent draws from one finite distribution with positive masses, an anonymous one-item lottery can deliver common chances exactly when, for every type set, expected wins promised across bidders never exceed the probability that someone draws from it.

Lean constructs an anonymous rule and allows the seller to keep the item. A promise of −1 passes every upper bound with one bidder and one type, showing why the probability interpretation matters in (6.8).

Holds · p. 121 · [Lean 1](Vohra/Border/Anonymous.lean#L94) · [Lean 2](Vohra/Border/Anonymous.lean#L106)

### 6.2.6

**Could bidding more lower the proposed winning chance after averaging over rivals?**

For independent draws from the same finite distribution, page 123 assumes common nonnegative winning chances never fall with value. Equation (6.9) then reduces the entire feasibility test to one group per cutoff, including everyone at or above it.

Lean also proves that grouping by winning chance works without that assumption. With two bidders equally likely to be low or high, chances (1, 0) pass both value cutoffs but promise one expected low winner when a low bidder appears with probability 3/4.

Holds · p. 123 · [Lean 1](Vohra/Border/Tails.lean#L120) · [Lean 2](Vohra/Border/Tails.lean#L81)

### 6.2.7

**Can even zero quantities fit every bound, and does any quantity earn a positive return?**

Page 124 assumes positive weights, falling or flat bounds on weighted tails and rising or flat returns per unit weight. It claims one optimum skips negative returns and fills every tail from the first strictly positive return onward.

One variable with weight and return 1 and bound −1 meets those conditions but is infeasible. Nonnegative bounds repair the result in the auction. The proof’s suggested transfer between variables may still violate a constraint.

Scope · p. 124 · [Lean 1](Vohra/Border/Greedy.lean#L130) · [Lean 2](Vohra/LotteryValues/Program.lean#L43)

### 6.2.8

**Are these the auction’s virtual values or arbitrary scores substituted into the objective?**

Page 126 relaxes the requirement that winning chances never fall with value. Page 127 says some nonnegative multipliers minimize this revenue bound and make adjusted virtual values nonpositive below a cutoff, then positive and nondecreasing from it onward.

Lean verifies this for a positive highest value, including the stronger ordering in footnote 10. Page 128’s extension to arbitrary scores needs an exception because two equally likely scores 1 and −3 leave no positive score under any optimal adjustment.

Holds · p. 127 · [Lean 1](Vohra/Border/Optimal.lean#L58) · [Lean 2](Vohra/DiscreteCases/RawScores.lean#L135)

### 6.3.1

**Which is the cutoff, the first winning type or the last excluded type?**

Page 137 uses the first positive winning chance. Item (1) on page 138 excludes even that type. The proof uses the first binding payment as its upper cutoff and (6.28) to identify the first winner.

With two bidders and budget 79/40, strictly falling probabilities (9,5,4,2)/20 give rising hazards. Every optimum first serves value 2 and first charges the budget on average at 3. Equation (6.28) gives value 1 a positive score, even with separate cutoffs.

Refuted · p. 138 · [Lean 1](Vohra/CutoffReading/Reading.lean#L65) · [Lean 2](Vohra/CutoffReading/Auction.lean#L153) · [Lean 3](Vohra/CutoffReading/Reading.lean#L135)

### 6.5.1

**Is the seller optimizing the whole menu along this ray or just computing a price?**

In (6.39) each price step makes the buyer indifferent to reporting the preceding radius at the same angle, starting from the free zero bundle. With production cost half the squared length, each nonzero profit-maximizing bundle points along that ray.

Lean optimizes all prices and bundles on one ray together and recovers the sum of each radius times the increase in length. On the horizontal ray, replacing (1, 1) by (1, 0) preserves every valuation and halves production cost.

Holds · pp. 143–144 · [Lean 1](Vohra/Wilson/Ray.lean#L91) · [Lean 2](Vohra/Wilson/Paths.lean#L45)

### 6.5.2

**Do the relative probabilities of the different radii stay the same at every angle?**

Page 145 infers a common optimal length and price at each radius when all optimal prices follow radial paths. The argument implicitly uses the symmetry of Wilson’s uniform quarter disk on page 143, where each angle faces the same distribution of radii.

Lean makes this assumption explicit while allowing some angles to be more likely than others. Even if the buyer could misreport only radius, each ray has the same unique optimal schedule, which also deters changes of angle.

Holds · p. 145 · [Lean 1](Vohra/Wilson/Grid.lean#L96) · [Lean 2](Vohra/Wilson/Grid.lean#L112)

### 6.5.3

**Do you need a shortest path or a uniquely shortest one?**

Under page 111’s pricing rule, every optimal price equals the shortest path length from the free zero option. Visiting all successive radii at the destination angle attains that bound, with ties allowed by (6.52) and (6.55).

Lean compares the radial path with every walk despite a reversed comparison on page 148. With equally likely axes and three rings weighted 1, 2, 3, reaching (1, 0) costs 1 via (0, 1/3) and 10/9 via (0, 2/3).

Proof · p. 146 · [Lean 1](Vohra/Wilson/Paths.lean#L139) · [Lean 2](Vohra/Wilson/Detour.lean#L48)

### 6.5.4

**Can the buyer decline every offer and pay nothing?**

Page 143 displays only truthfulness, but page 111 folds voluntary participation into it. With dot-product values and production cost half the squared length, page 148 gives each buyer a bundle along their ray, with length and price depending only on radius.

Lean proves the profit maximum is unique when angles and radii have independent positive probabilities. Without the free outside option, raising every price by one preserves all reporting incentives and increases profit, so no maximum exists.

Holds · p. 148 · [Lean 1](Vohra/Wilson/Grid.lean#L133) · [Lean 2](Vohra/Wilson/Grid.lean#L76)

### 6.5.5

**Can the seller choose payments, or are the charges already fixed?**

Page 151 applies the single-coordinate payment construction of page 116. If expected quantity never falls as the value report rises, with capacity held fixed, the seller can choose payments that deter every lie about value alone.

Lean proves the converse too, assuming deliveries respect reported capacity. With one unit for either value, equal charges work, but charging more for reporting value 2 than value 1 invites a lie.

Holds · p. 151 · [Lean 1](Vohra/Capacity/Incentives.lean#L100) · [Lean 2](Vohra/Capacity/Incentives.lean#L92)

### 6.5.6

**Do the separate checks cover every type, including the intermediate type?**

On pages 151–152, if no type gains by understating either value or capacity alone, the same payments deter lowering both together. The proof lowers value first and uses the assumption that higher capacity never reduces expected quantity.

Lean lowers capacity first, so it needs no monotonicity. For a switch from (2,2) to (1,1), both offers at capacity 1 are worth 2 per unit to the true type and the intermediate type (2,1).

Holds · p. 151 · [Lean 1](Vohra/Capacity/Incentives.lean#L112)

### 6.5.7

**Do both offers at the lower reported capacity respect that limit?**

Under page 151’s ban on inflating capacity, a bidder may still overstate value while understating capacity. Equations (6.60)–(6.62) rule this out if lowering capacity alone and raising value alone never pay.

Lean combines the comparisons through the true value at the lower capacity. Both offers there fit even the smaller capacity, so the two types value each unit equally and the intermediate payment cancels.

Holds · p. 152 · [Lean 1](Vohra/Capacity/Incentives.lean#L112) · [Lean 2](Vohra/Capacity/Incentives.lean#L123)

### 6.5.8

**Can a bidder report a larger capacity than they actually have?**

Given page 151’s assumption that expected quantity never falls in either report, page 153 reduces each direction of change to neighboring comparisons. Its summary keeps both value directions and only downward capacity changes because bidders cannot inflate capacity.

Three checks at every step cover all permitted lies. For an upward capacity claim, taking the value of the mean can overstate payoff. At true capacity 1, an even draw of 0 or 2 is worth half as much as a certain 1.

Holds · p. 153 · [Lean 1](Vohra/Capacity/Incentives.lean#L134) · [Lean 2](Vohra/Capacity/Incentives.lean#L195)

### 6.5.9

**Is the higher type exactly indifferent between truth and the neighboring lower report?**

On page 153, if a neighboring increase in value or capacity never reduces quantity, the higher type’s indifference to reporting down ensures the lower type cannot gain by reporting up. The reverse comparison may be strict.

Lean covers all pairs ordered in both coordinates. If value 2 gets and pays nothing while value 3 buys one unit for 1, the higher type strictly prefers truth and the lower type gains 1 by lying.

Holds · p. 153 · [Lean 1](Vohra/Capacity/Incentives.lean#L176) · [Lean 2](Vohra/Capacity/Incentives.lean#L68)

### 6.5.10

**Does the path start at the outside option or at value and capacity one?**

For a fixed allocation nondecreasing in both reports, a shortest path on pages 154–155 raises capacity first. Each revenue-maximizing expected charge equals expected gross value minus the sum of expected quantities at all lower values with the same capacity.

Lean proves uniqueness with positive type probabilities and participation at (1,1), leaving that type zero surplus. At capacity 1, quantities ½ and 1 for values 1 and 2 give a path cost of 1 and a final charge of 1½.

Holds · p. 155 · [Lean 1](Vohra/Capacity/Paths.lean#L80) · [Lean 2](Vohra/Capacity/Revenue.lean#L112)

### 6.5.11

**Are the auction scores calculated separately within each capacity before deciding whom to serve?**

With independent draws from one distribution and no capacity inflation, page 157 recommends serving the highest virtual values first up to capacity when these scores never fall in either report. Page 156 calls them conditional but uses cumulative joint probabilities.

Conditioning within capacity, skipping negative scores and favoring higher value then higher capacity at ties repairs the rule. In a two-bidder, two-unit example, the printed scores earn at most 21/8 filling supply or 7/4 skipping negatives, versus 87/32. Identical reports share equally.

Refuted · p. 157 · [Lean 1](Vohra/Capacity/Anonymous.lean#L62) · [Lean 2](Vohra/CapacityCases/All.lean#L74)

### 6.5.12

**Does the calculation count higher values only at the same capacity?**

For any fixed allocation, page 158 keeps only checks against one-step value understatements in (6.63). With page 111’s participation condition at value 1 for each capacity, the average of quantity times virtual value should bound revenue per bidder even if quantities fall.

Lean counts higher values at the same capacity and multiplies by bidder count for total revenue. With value 1 and capacities 1 and 2 equally likely, selling one unit for 1 under either report truthfully earns 1 against a zero bound.

Refuted · p. 158 · [Lean 1](Vohra/Capacity/Revenue.lean#L88) · [Lean 2](Vohra/Capacity/Diagnostics.lean#L55)

## Revealed preference

The data are prices and purchases. The question is whether one preference or utility model can explain them all, allowing ties.

### 7.2.1

**Are you testing the inequalities or explaining every purchase with one common budget?**

Page 162 bounds each score change by the cost change at the starting prices times a positive factor for that observation. Such scores and factors exist exactly when no round trip saves money on one switch without costing more on another.

Lean proves this for finite data. Explaining demand under page 161’s common budget also requires equal spending and some positive price each time, so buying one unit and then two at the same positive price passes only the inequalities.

Holds · p. 163 · [Lean 1](Vohra/Rationality/GARP.lean#L94) · [Lean 2](Vohra/Rationality/Demand.lean#L87)

### 7.2.2

**Can any observation’s multiplier be zero, even if all the others are positive?**

Page 163 carries forward page 162’s strictly positive factors, one per observation. Scaling a finite square matrix row by row can make every cycle sum nonnegative exactly when each originally negative cycle contains a positive edge.

Lean verifies this reading and shows why zero matters. Two purchases costing 2 each can have cost changes of 0 and −1, so a zero factor on the second row erases the violation.

Scope · p. 163 · [Lean 1](Vohra/Rationality/GARP.lean#L120) · [Lean 2](Vohra/DemandChecks/Diagnostics.lean#L105)
