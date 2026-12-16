module

public import Vohra.TradeCutoff.Basic

@[expose] public section

/-! Pages 3 and 140–141. Financing bilateral trade with independent
uniform types, including lotteries that miss some gains from trade. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set
noncomputable section

private theorem mean_payment {q p : ℝ → ℝ} (h : IC.HonestOn (Icc 0 1) q p)
    (hq : Integrable q U.μ) (hv : Integrable (fun t => t * q t) U.μ) :
    (∫ t, p t ∂U.μ) = 2 * (∫ t, t * q t ∂U.μ) - (∫ t, q t ∂U.μ) - (0 * q 0 - p 0) := by
  rw [← integral_const_mul, ← integral_sub (hv.const_mul 2) hq,
    U.integral_eq, U.density_revenue h, U.integral_eq]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp [U, Vohra.Continuous.uniform, Vohra.Continuous.Law.cdf]
  ring

private theorem seller_receipt {x p z : Rule} (hx : Feasible 0 1 0 1 x)
    (h : Voluntary U U x p z) :
    (∫ s, sell U z s ∂U.μ) = 2 * (∫ r, r.2 * x r ∂joint) + topRent U 1 x z := by
  have hs : Integrable (sell U x) U.μ := (hx.means U U).right.integral_prod_right
  have hz := mean_payment h.seller hs.neg (by
    simp only [mul_neg]
    exact (hx.seller_mean U U).1.neg)
  simp only [mul_neg, integral_neg, (hx.seller_mean U U).2] at hz
  -- The rent at cost zero equals the rent at cost one plus the probability of trade.
  have he := ((IC.payment_formula ordConnected_Icc (left_mem_Icc.mpr U.le)).mp
    h.seller).2 1 (right_mem_Icc.mpr U.le)
  rw [intervalIntegral.integral_neg] at he
  rw [U.integral_eq (sell U x)] at hz
  simp only [show ∀ s, U.pdf s = 1 from fun _ => rfl, one_mul] at hz
  unfold topRent
  linarith only [hz, he]

/-- When value and cost are independently uniform on [0,1], a measurable trade lottery
with quasilinear payoffs, Bayesian truthfulness, interim participation and integrable
transfers has expected deficit equal to the sum of rents at buyer value zero and seller
cost one minus expected virtual gain. -/
theorem financing {x p z : Rule} (hx : Feasible 0 1 0 1 x) (h : Voluntary U U x p z) :
    deficit U U p z = bottomRent U 0 x p + topRent U 1 x z - virtualGain x := by
  have hi := (hx.means U U).left
  have hp := mean_payment h.buyer hi.integral_prod_left (hx.buyer_mean U U).1
  have hb : (∫ v, buy U x v ∂U.μ) = ∫ r, x r ∂joint := (integral_prod x hi).symm
  rw [(hx.buyer_mean U U).2, hb] at hp
  rw [h.toTransfers.deficit_eq U U, seller_receipt hx h, hp, bottomRent, virtualGain]
  simp only [sub_mul, one_mul, mul_assoc]
  rw [integral_sub (((hx.value U U).sub' (hx.cost U U)).const_mul 2) hi,
    integral_const_mul, integral_sub (hx.value U U) (hx.cost U U)]
  ring

/-- When value and cost are independently uniform on [0,1], a measurable trade lottery
with quasilinear payoffs, Bayesian truthfulness, interim participation, integrable transfers
and no expected outside subsidy must have nonnegative expected virtual gain. -/
theorem funded {x p z : Rule} (hx : Feasible 0 1 0 1 x) (h : Voluntary U U x p z)
    (hf : deficit U U p z ≤ 0) : 0 ≤ virtualGain x := by
  rw [financing hx h, sub_nonpos] at hf
  exact (add_nonneg (sub_nonneg.mpr (h.buyerIR 0 (left_mem_Icc.mpr U.le)))
    (sub_nonneg.mpr (h.sellerIR 1 (right_mem_Icc.mpr U.le)))).trans hf

end
end Vohra.Bargain.UnitMarket
