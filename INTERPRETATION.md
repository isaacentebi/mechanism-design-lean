# When does the math describe the decision?

**“Nobody gains by lying” can mean two different things.** Is honesty best before the other bid is known? Or is it best against every bid the rival could make? The same rule can pass the first test and fail the second.

The path from a sentence to a verdict has three steps. Spell out what each person knows, can do and gets paid. Check which actions would pay best under those assumptions. Test separately whether the assumptions and predicted behavior match what happens in practice.

[Run through the numbers](#one-auction-three-ways-to-collect) · [Check a proposed design](#from-words-to-a-test) · [See the limits of an estimate](#when-the-numbers-are-estimates) · [Check a reading of any of the 93 results](READINGS.md)

[Try these choices in the Incentive Lab](LAB.md) to compare the predicted incentives with recorded decisions.

## One auction, three ways to collect

On pages 111–112, Example 13 gives two bidders independent, equally likely private values of 1 or 2 for one item. Either may report 0 to withdraw. The higher positive bid wins, with a fair draw on a positive tie. A bidder gets their value times the chance of winning, less the expected bill. Withdrawing pays zero.

The book gives the **average** bill for each bid against a truthful rival. Bidding 1 costs ¼ on average and bidding 2 costs 1¼. Here are three ways we constructed to collect those amounts. Each pair of bills is in order against rival bids **1, then 2**.

| Bills | Bid 1 | Bid 2 | Is truth best against either bid? | Is taking part worthwhile against either bid? |
|---|---|---|---|---|
| [Base](evidence/13-base.txt) | ½, 0 | 1½, 1 | Yes, allowing ties | Yes |
| [Shift ¼](evidence/13-shifted.txt) | ½, 0 | 1¾, ¾ | No, a high bidder can gain ¼ | Yes |
| [Collect the average every time](evidence/13-flat.txt) | ¼, ¼ | 1¼, 1¼ | No, a loser can withdraw | No, a loser can lose ¼ |

All three maximize total value at truthful bids. Before any clue about the rival, all three make honesty and participation weakly optimal and earn **¾ per truthful bidder**, or **1½ total**. The last two columns test each rival bid separately, still averaging over the tie lottery. A bidder might pay even when losing. The largest gain in the flat file is 1 against a rival who withdraws. That rival report has probability zero in the book. With only values 1 and 2, the largest gain there is ¼.

### Where the extra money comes from

You value the item at 2. Use the shifted bills. The other bid is 1.

- **Tell the truth.** You win and pay 1¾, leaving ¼.
- **Also bid 1.** You now win half the time, worth 1 on average. You pay ½, leaving ½.

You give up 1 of expected value but save 1¼. The gain is **¼**. Against a rival bidding 2 the same lie loses ¼. If both bids are equally likely, the gains cancel. Honest reporting ties for best. A tie gives no reason to expect the participant to choose honesty.

### What changes when a clue arrives?

Suppose a clue names the rival’s bid correctly three times in four for **each** bid. The prior is still even.

- After a low clue, the rival is 75% likely to be low. Bidding 1 instead of 2 gains **⅛ in expectation**.
- After a high clue, stay honest. The low clue arrives half the time, so having the clue is worth **1/16 per auction** for a bidder worth 2, measured before seeing it.
- A perfect clue is worth **⅛** on that same basis. With the base bills, no clue about the rival helps.

[See the computed comparisons](evidence/information.txt). The proof covers [any finite collection of clues](Vohra/Interpretation/Signal.lean), even when a bidder can randomize. These are extensions of the example. The printed calculation concerns the original information available when bidding.

**Which repair works?** Keep the allocation and those average bills. Require nonnegative truthful payoffs, including the zero type, against both positive rival bids. The [only possible bills](Vohra/Interpretation/Bills.lean) there shift some amount between 0 and ½ from the high tie to the high outright win. Exactly zero shift makes honesty optimal against both bids. Averages alone [cannot decide](Vohra/Interpretation/Evidence.lean) whether a given implementation has that property or even permits participation against every positive bid.

## From words to a test

Start with the exact sentence you want to rely on. An AI can propose a reading and look for another plausible one that changes the verdict. If both fit the words, show both answers and name the missing fact. The [93 reading checks](READINGS.md) give an example for each numbered result. Lean tests the mathematics after the terms have been fixed.

| Question | What the answer changes |
|---|---|
| Who controls the choice and what do they gain? | Separate the decision maker’s payoff from the team’s goal. A point or a token acts like money in these formulas only if one more unit changes payoff by the assumed amount. |
| What does “honest” mean? | A value, a private cost and a forecast are different objects. A probability of success alone gives no value for winning. Describe what is privately known before a report is sent. |
| What is visible, and when? | If the claim must hold however others report, check every profile. For an average claim, specify a distribution conditional on what the actor knows and a strategy for the others. |
| What can change? | List available reports, silence, withdrawal and other moves. Separate one person changing a report from coordinated moves or a plan across rounds. Include future consequences in payoffs when they matter. |
| What does leaving give up? | Compare participation with the actual outside option, at the time the decision is available. The checker uses zero as the outside payoff. |
| What counts as a good allocation? | List feasible alternatives and whose values count. The full checker maximizes their sum. That equals giving one item to the highest valuer in the simple auction. Seller revenue is another objective. |

**For a team of AI models**, identify whose behavior the mechanism is supposed to influence. A shared goal with no private benefit from winning may call for testing task allocation and forecast accuracy. If an operator gains from winning work, the operator’s costs, future opportunities and actual choice of report may supply the economic model. A language model’s description of its motives is a hypothesis.

### What would count as evidence?

At the same decision point, compare an honest action and an available alternative. Hold the task and prior history fixed. Let later consequences respond to the changed action. For an average claim, repeat over hidden states drawn from the right conditional distribution and over random outcomes. Record the actor’s payoff and the team result separately. Then test whether the unprompted policy actually takes the opportunity. An available gain and a tendency to exploit it answer different questions.

Logs showing only the chosen action can miss the consequences of alternatives. For a claimed failure, exhibit a reachable situation and an executable move using only information then available. For a claimed pass, account for **every** available move and relevant situation, or state which ones the check covered.

## When the numbers are estimates

If each of two payoffs is wrong by at most 0.05, their difference can be wrong by 0.10. A predicted gain of 0.25 still guarantees at least 0.15 under that assumption. In the shifted example, an error of ⅛ on each side could [erase the entire gain](Vohra/Interpretation/Evidence.lean) by moving both payoffs to ⅜.

The [general proof](Vohra/Interpretation/Fit.lean) also works in the other direction. If every feasible move has a modeled counterpart accurate to 0.05 and the honest payoff is equally accurate, a clean check bounds the gain by 0.10. That can matter even if the table shows a tie. Comparing one payoff with an exactly known exit value needs only one error allowance. Comparing two estimated totals for efficiency needs both.

A typical error measured on past runs gives no such uniform guarantee by itself. Where the information, payoff or feasible actions remain uncertain, report the conditional answers and the observation that would distinguish them.

[Example inputs](examples/13-base.txt) · [Changed bills](examples/13-shifted.txt) · [Flat bills](examples/13-flat.txt) · [How to rerun the checks](README.md#run-it) · [What Lean verifies](README.md#repeat-the-verification)
