module

public import Vohra.Introduction.Incentives
public import Vohra.Introduction.Locomotive

@[expose] public section

/-! Page 3. Exiting a compulsory auction still leaves one liable if
the other party wins. Refusing a bargain preserves the initial legal
assignment. The two comparisons give different answers. -/

namespace Vohra.Introduction
open Party Function Locomotive
open scoped NNReal
noncomputable section

/-- Relative to carrying liability oneself, exiting at cost against any
rival is safe and improves strictly exactly when the rival exits earlier. -/
theorem own_liability (tie : Party) (b : Costs) (i : Party) (t : ℝ≥0) :
    let o := clock tie (update b i t)
    o.expense i t ≤ (keep i).expense i t ∧
    (o.expense i t < (keep i).expense i t ↔ b i.other < t) := by
  dsimp only
  rw [optimal_exit]
  simp [keep, Outcome.expense, min_lt_iff]

/-- With either original owner and truthful exits, both accept the auction
over no trade exactly when at least one cost is zero, which is also exactly
when the auctioneer takes no money. -/
theorem participation_iff (tie owner : Party) (c : Costs) :
    (Acceptable c (keep owner) (clock tie c) ↔ c owner = 0 ∨ c owner.other = 0) ∧
    (Acceptable c (keep owner) (clock tie c) ↔ (clock tie c).revenue = 0) ∧
    ¬ StrictGain c (keep owner) (clock tie c) := by
  have h : Acceptable c (keep owner) (clock tie c) ↔ least c = 0 := by
    rw [Acceptable, Party.both owner, exit_at_cost, exit_at_cost, least_at c owner]
    have z (x : ℝ≥0) : (x : ℝ) ≤ 0 ↔ x = 0 := by
      rw [← NNReal.coe_eq_zero]
      exact ⟨fun h => le_antisymm h x.coe_nonneg, Eq.le⟩
    simp [keep, Outcome.expense, z]
  have z : least c = 0 ↔ c owner = 0 ∨ c owner.other = 0 := by
    rw [least_at c owner, ← nonpos_iff_eq_zero, min_le_iff]
    simp [nonpos_iff_eq_zero]
  refine ⟨h.trans z, by rw [(receipts tie c).1, NNReal.coe_eq_zero]; exact h, ?_⟩
  intro g
  have d := g owner.other
  rw [exit_at_cost] at d
  simp [keep, Outcome.expense] at d

/-- At the book's costs without a shield the railroad pays the auctioneer
100 and the farmer spends 100 instead of zero, though a direct payment
of 550 would strictly improve on initial railroad liability for both. -/
theorem auction_example (tie : Party) :
    let c := costs false
    let o := clock tie c
    Terminal tie c 100 railroad ∧ o.liable = farmer ∧
    o.charge railroad = 100 ∧ o.charge farmer = 0 ∧ o.revenue = 100 ∧
    o.expense farmer (c farmer) = 100 ∧ (keep railroad).expense farmer (c farmer) = 0 ∧
    ¬ Acceptable c (keep railroad) o ∧ StrictGain c (keep railroad) (trade railroad 550) := by
  dsimp only
  have hw : winner tie (costs false) = railroad :=
    wins tie (i := farmer) (by norm_num [costs, pair, other])
  rw [(participation_iff ..).1, (price_interval _).2, (receipts ..).1, terminal_iff]
  simp only [clock, hw]
  norm_num [Outcome.expense, keep, other, least, costs, pair, min_def]

/-- With the 50 shield and truthful exits the farmer buys the exemption
for 50 and the railroad pays nothing to the auctioneer. -/
theorem shield_example (tie : Party) :
    let c := costs true
    Terminal tie c 50 farmer ∧ (clock tie c).liable = railroad ∧
    (clock tie c).charge farmer = 50 ∧ (clock tie c).charge railroad = 0 := by
  have hw : winner tie (costs true) = farmer :=
    wins tie (i := railroad) (by norm_num [costs, pair, other])
  simp only [terminal_iff, clock, hw]
  norm_num [other, least, costs, pair, min_def]

/-- If only Nash equilibrium in thresholds is required, costs 1,000 and
100 allow exits at 50 and 2,000 that inefficiently leave the railroad liable. -/
theorem inefficient_equilibrium (tie : Party) :
    let c := costs false
    let b := pair 50 2000
    ThresholdEquilibrium tie c b ∧ Terminal tie b 50 farmer ∧
    (clock tie b).liable = railroad ∧ c farmer < c railroad ∧
    ¬ Efficient c (clock tie b) := by
  have hw : winner tie (pair 50 2000) = farmer :=
    wins tie (i := railroad) (by norm_num [pair, other])
  norm_num [Introduction.equilibrium_iff, Outcome.expense, terminal_iff, Efficient,
    Party.both railroad, clock, hw, costs, least, other, pair, min_def]

end
end Vohra.Introduction
