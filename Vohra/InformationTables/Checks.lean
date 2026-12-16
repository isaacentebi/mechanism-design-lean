module

public import Vohra.InformationTables.Auction
public import Vohra.Regret.Report

@[expose] public section

/-! Running the full-profile checker on the three payment tables in Example 13. -/

namespace Vohra.InformationTables
open Profiles Regret

/-- With two bidders reporting zero, one or two and base charges, the checker finds no
profitable lie, exit for zero or welfare improvement at any of the nine profiles. -/
theorem base_checks :
    (Full.grade market base).lie = none ∧ (Full.grade market base).exit = none ∧
    (Full.grade market base).improvement = none ∧ (Full.grade market base).passes = true := by
  decide +kernel

/-- With two bidders reporting zero, one or two and shifted charges, B's gain of a quarter
by bidding one at (1,2) is maximal, participation at zero passes and the allocation is efficient. -/
theorem shifted_checks :
    (Full.grade market shifted).lie = some (1, ![1,2], 1) ∧
    payoff market shifted 1 ![1,2] 2 = 1/4 ∧ payoff market shifted 1 ![1,2] 1 = 1/2 ∧
    profileGain market shifted (worstProfile market shifted) = 1/4 ∧
    (Full.grade market shifted).exit = none ∧ (Full.grade market shifted).improvement = none := by
  decide +kernel

/-- With two bidders reporting zero, one or two and flat charges, B's largest lie gains one
at (0,2), A's exit at (1,2) gains the maximum quarter and the allocation remains efficient. -/
theorem flat_checks :
    (Full.grade market flat).lie = some (1, ![0,2], 1) ∧
    payoff market flat 1 ![0,2] 2 = 3/4 ∧ payoff market flat 1 ![0,2] 1 = 7/4 ∧
    profileGain market flat (worstProfile market flat) = 1 ∧
    (Full.grade market flat).exit = some (0, ![1,2]) ∧
    payoff market flat 0 ![1,2] 1 = -(1/4) ∧
    (∀ i r, -(1/4) ≤ payoff market flat i r (r i)) ∧
    (Full.grade market flat).improvement = none := by
  decide +kernel

/-- With flat charges and both bidders worth one or two, no unilateral report gains more
than a quarter and reporting zero at (1,2) earns A that full gain. -/
theorem flat_positive :
    (∀ i r s, r 0 ≠ 0 → r 1 ≠ 0 →
      payoff market flat i r s - payoff market flat i r (r i) ≤ 1/4) ∧
    payoff market flat 0 ![1,2] 0 - payoff market flat 0 ![1,2] 1 = 1/4 := by
  decide +kernel

/-- For the two-bidder allocation in Example 13, the checker returns the base charges as the
highest truthful charges allowing participation at zero, while B's VCG charge at (1,2) is lower. -/
theorem repair :
    Full.assess market = none ∧ Full.readPrices (Full.store market 0) = base ∧
    IsGreatest {p | IC.DSIC market.realValue market.give p ∧ Participates market p}
      (realCharges base) ∧
    pivot market ≠ base ∧ pivot market 1 ![1,2] = 1 ∧ base 1 ![1,2] = 3/2 := by
  have h := (Full.assess_none_iff market).mpr
    ⟨_, ((Full.grade_correct market base).mp base_checks.2.2.2).1⟩
  obtain ⟨eq, best⟩ := Full.assessed_prices market h
  have hb : highest market = base := by decide +kernel
  rw [eq, hb] at best
  exact ⟨h, eq.trans hb, best, by decide +kernel⟩

end Vohra.InformationTables
