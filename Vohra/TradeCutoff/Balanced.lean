module

public import Vohra.TradeCutoff.Equality
public import Vohra.TradePrice.All

@[expose] public section

/-! Page 3. One price attains both bounds and shows why the type of
incentive guarantee matters. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set
noncomputable section

def Funded (x : Rule) : Prop :=
  Feasible 0 1 0 1 x ∧ ∃ p z, Voluntary U U x p z ∧ deficit U U p z ≤ 0

/-- For independent unit-uniform private costs and values with quasilinear
payoffs, the quarter-gap rule and common sale price are Bayesian truthful,
interim-voluntary, exactly balanced, miss a strict gain on 7/32 of all draws
and generate an expected real gain of 9/64. -/
theorem balanced_exact :
    Voluntary U U (cutoff (1 / 4)) price price ∧
    deficit U U price price = 0 ∧
    (∫ r, miss (cutoff (1 / 4)) r ∂joint) = 7 / 32 ∧
    surplus U U (cutoff (1 / 4)) = 9 / 64 := by
  refine ⟨balanced_price, by simp [deficit], ?_, ?_⟩
  · rw [cutoff_miss (by norm_num) (by norm_num)]
    norm_num
  rw [cutoff_surplus (by constructor <;> norm_num)]
  norm_num

/-- For independent unit-uniform private types, among all measurable
trade lotteries with quasilinear payoffs, Bayesian truth, interim
participation, integrable transfers and no mean subsidy, the most expected
gain is 9/64 and the least probability of missing a strict gain is 7/32. -/
theorem balanced_optimal :
    IsGreatest {w : ℝ | ∃ x, Funded x ∧ w = surplus U U x} (9 / 64) ∧
    IsLeast {q : ℝ | ∃ x, Funded x ∧ q = ∫ r, miss x r ∂joint} (7 / 32) := by
  obtain ⟨h,he,hm,hw⟩ := balanced_exact
  have hf : Funded (cutoff (1/4)) := ⟨feasible _,_,_,h,he.le⟩
  constructor
  · refine ⟨⟨_,hf,hw.symm⟩, ?_⟩
    rintro _ ⟨_,⟨hx,_,_,hp,hz⟩,rfl⟩
    exact (balanced_bounds hx hp hz).2
  refine ⟨⟨_,hf,hm.symm⟩, ?_⟩
  rintro _ ⟨_,⟨hx,_,_,hp,hz⟩,rfl⟩
  exact (balanced_bounds hx hp hz).1

/-- Under independent unit-uniform private values and quasilinear
payoffs, any Bayesian truthful interim-voluntary measurable lottery
with integrable transfers and no mean subsidy attaining either bound
must trade on gains of at least one quarter almost surely. -/
theorem balanced_unique {x : Rule} (hx : Funded x)
    (he : surplus U U x = 9 / 64 ∨ (∫ r, miss x r ∂joint) = 7 / 32) :
    x =ᵐ[joint] cutoff (1 / 4) := by
  obtain ⟨hf,p,z,h,hz⟩ := hx
  refine frontier_unique (by norm_num) (by norm_num) hf h ?_ ?_
  · norm_num [needed]
    exact hz
  rw [balanced_exact.2.2.2]
  rcases he with he | he
  · exact he
  linarith only [he,miss_lower hf,cash_bound hf h,hz,(balanced_bounds hf h hz).2]

/-- At seller cost zero the unit-value buyer in the quarter-gap auction
gains one quarter by reporting one quarter, even though truthful reports
maximize expected payoff before the independent uniform cost is observed. -/
theorem informed_lie :
    Voluntary U U (cutoff (1 / 4)) price price ∧
    cutoff (1 / 4) (1,0) = 1 ∧ cutoff (1 / 4) (1/4,0) = 1 ∧
    1 - price (1,0) = 1 / 2 ∧ 1 - price (1/4,0) = 3 / 4 ∧
    (1 - price (1/4,0)) - (1 - price (1,0)) = 1 / 4 := by
  exact ⟨balanced_price, by norm_num [price,cutoff]⟩

end
end Vohra.Bargain.UnitMarket
