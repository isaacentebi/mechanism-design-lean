module

public import Vohra.TradeRevenue.All
public import Vohra.TradeArea.All

@[expose] public section

/-! Pages 3 and 140–141, comparing a cutoff with arbitrary trade lotteries.
The expected financing constraint bounds the chance of any trade in terms
of its expected gain. Subtracting a price per trade then gives a pointwise test. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set
noncomputable section

variable {x p z : Rule} {k : ℝ}

/-- Under independent unit-uniform private costs and values, the expected
virtual gain of any measurable trade lottery equals twice the expected
real gain less its probability of trade. -/
theorem identity (hx : Feasible 0 1 0 1 x) :
    virtualGain x = 2 * surplus U U x - ∫ r, x r ∂joint := by
  unfold virtualGain surplus
  simp only [sub_mul, one_mul, mul_assoc]
  rw [integral_sub (((hx.value U U).sub' (hx.cost U U)).const_mul 2)
    (hx.means U U).left, integral_const_mul]

/-- For independent unit-uniform private values, a measurable trade
lottery, Bayesian truth, interim participation, quasilinear payoffs
and integrable transfers, the chance of trade is at most twice the
mean real gain plus the mean deficit. -/
theorem cash_bound (hx : Feasible 0 1 0 1 x) (h : Voluntary U U x p z) :
    (∫ r, x r ∂joint) ≤ 2 * surplus U U x + deficit U U p z := by
  rw [financing hx h, identity hx]
  have hb : 0 ≤ bottomRent U 0 x p := sub_nonneg.mpr (h.buyerIR 0 (left_mem_Icc.mpr U.le))
  have hs : 0 ≤ topRent U 1 x z := sub_nonneg.mpr (h.sellerIR 1 (right_mem_Icc.mpr U.le))
  linarith

def adjusted (k : ℝ) (x : Rule) : Rule := fun r => (r.1 - r.2 - k) * x r

/-- For independent buyer value and seller cost uniform on [0,1] and any real k, the product
of a measurable trade probability and (value − cost − k) is integrable. -/
theorem adjusted_integrable (k : ℝ) (hx : Feasible 0 1 0 1 x) :
    Integrable (adjusted k x) joint := by
  have he : adjusted k x = fun r => (r.1 - r.2) * x r - k * x r := by
    funext r
    rw [adjusted,sub_mul]
  rw [he]
  exact (hx.gains U U).sub ((hx.means U U).left.const_mul k)

/-- For independent buyer value and seller cost uniform on [0,1], any real k and any
measurable trade probability, deducting k per trade leaves expected surplus minus k times the
overall probability of trade. -/
theorem adjusted_mean (k : ℝ) (hx : Feasible 0 1 0 1 x) :
    (∫ r, adjusted k x r ∂joint) = surplus U U x - k * ∫ r, x r ∂joint := by
  have he : adjusted k x = fun r => (r.1 - r.2) * x r - k * x r := by
    funext r
    rw [adjusted,sub_mul]
  rw [he, integral_sub (hx.gains U U) ((hx.means U U).left.const_mul k),
    integral_const_mul]
  rfl

/-- For independent value v and cost s uniform on [0,1] and any real k, the gain from any
measurable trade lottery is almost surely at most that from trading exactly when v − s ≥ k,
counting each trade as worth v − s − k. -/
theorem adjusted_best (k : ℝ) (hx : Feasible 0 1 0 1 x) :
    adjusted k x ≤ᵐ[joint] adjusted k (cutoff k) := by
  filter_upwards [ae_box U U] with r hr
  unfold adjusted cutoff
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_left (hx.prob r hr).2 (by linarith)
  rename_i h
  rw [mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hx.prob r hr).1

/-- At any per-trade penalty k, trading when the gain is at least k
maximizes mean gain less the expected penalty among all measurable trade
lotteries for independent unit-uniform private costs and values. -/
theorem supporting_bound (k : ℝ) (hx : Feasible 0 1 0 1 x) :
    surplus U U x - k * (∫ r, x r ∂joint) ≤
      surplus U U (cutoff k) - k * (∫ r, cutoff k r ∂joint) := by
  rw [← adjusted_mean k hx, ← adjusted_mean k (feasible k)]
  exact integral_mono_ae (adjusted_integrable k hx) (adjusted_integrable k (feasible k))
    (adjusted_best k hx)

end
end Vohra.Bargain.UnitMarket
