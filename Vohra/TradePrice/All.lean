module

public import Vohra.TradeCutoff.Basic

@[expose] public section

/-! Pages 3 and 140–141. The buyer pays the seller directly when
the reported gain is at least one quarter. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set
noncomputable section

/-- For truthful reports in [0,1], a gain of at least ¼ leads to trade at a
price between cost and value, and a smaller gain leads to no trade or payment. -/
theorem ex_post_price {v s : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    (s + 1 / 4 ≤ v → cutoff (1 / 4) (v,s) = 1 ∧ price (v,s) ∈ Icc s v) ∧
    (v < s + 1 / 4 → cutoff (1 / 4) (v,s) = 0 ∧ price (v,s) = 0) := by
  constructor
  · intro h
    simp only [price, cutoff, ite_eq_left h, mul_one, true_and, mem_Icc]
    constructor <;> linarith [hv.2, hs.1]
  intro h
  simp only [price, cutoff, ite_eq_right h.not_ge, mul_zero, true_and]

private theorem price_means : Transfers U U price price := by
  apply Feasible.means
  refine ⟨Measurable.mul ?_ (feasible (1 / 4)).measurable, ?_⟩
  · exact ((measurable_fst.add measurable_snd).div_const _).add measurable_const
  rintro ⟨v,s⟩ ⟨hv,hs⟩
  rcases le_or_gt (s + 1 / 4) v with h | h
  · exact Icc_subset_Icc hs.1 hv.2 ((ex_post_price hv hs).1 h).2
  rw [((ex_post_price hv hs).2 h).2]
  exact ⟨le_rfl, zero_le_one⟩

-- Multiply the payoff at the midpoint by the length of the sale interval,
-- taking that length to be zero when the endpoints are reversed.
private theorem sale_integral {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (c d : ℝ)
    (f : ℝ → ℝ) (hf : EqOn f ((Icc a b).indicator fun t => c + d * t) (Icc 0 1)) :
    (∫ t, f t ∂U.μ) = max 0 (b - a) * (c + d * ((a + b) / 2)) := by
  rw [U.integral_eq, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  simp only [U, Vohra.Continuous.uniform, one_mul]
  rw [setIntegral_congr_fun measurableSet_Icc hf, setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr (Icc_subset_Icc ha hb)]
  rcases le_or_gt a b with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_add intervalIntegrable_const
        (((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _).const_mul d),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
    ring
  rw [Icc_eq_empty_of_lt h, setIntegral_empty, max_eq_left (sub_nonpos.mpr h.le), zero_mul]

/-- Against a truthful seller with cost uniform on [0,1], a buyer of value v
who reports r in [0,1] earns max(0, r − ¼) times (v − (r + ¼)/2) on average. -/
theorem buyer_payoff (v : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    v * buy U (cutoff (1 / 4)) r - buy U price r =
      max 0 (r - 1 / 4) * ((v - 1 / 4) - (r - 1 / 4) / 2) := by
  have hx := ((feasible (1 / 4)).means U U).atBuy r hr
  rw [buy, buy, ← integral_const_mul, ← integral_sub (hx.const_mul v) (price_means.atBuy r hr)]
  refine (sale_integral (a := 0) (b := r - 1 / 4) le_rfl (by linarith [hr.2])
    (v - r / 3 - 1 / 6) (-1 / 3) _ ?_).trans ?_
  · intro s hs
    simp only [price, cutoff, indicator_apply, mem_Icc, hs.1, true_and, le_sub_iff_add_le]
    split <;> ring
  rw [sub_zero]
  ring

/-- Against a truthful buyer with value uniform on [0,1], a seller of cost s
who reports r in [0,1] earns max(0, ¾ − r) times ((r + ¾)/2 − s) on average. -/
theorem seller_payoff (s : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    sell U price r - s * sell U (cutoff (1 / 4)) r =
      max 0 (3 / 4 - r) * ((3 / 4 - s) - (3 / 4 - r) / 2) := by
  have hx := ((feasible (1 / 4)).means U U).atSell r hr
  rw [sell, sell, ← integral_const_mul, ← integral_sub (price_means.atSell r hr) (hx.const_mul s)]
  refine (sale_integral (a := r + 1 / 4) (b := 1) (by linarith [hr.1]) le_rfl
    (r / 3 + 1 / 6 - s) (1 / 3) _ ?_).trans ?_
  · intro v hv
    simp only [price, cutoff, indicator_apply, mem_Icc, hv.2, and_true]
    split <;> ring
  rw [show 1 - (r + 1 / 4) = 3 / 4 - r by ring]
  ring

private theorem best_report (x y : ℝ) :
    max 0 y * (x - y / 2) ≤ max 0 x * (x - x / 2) := by
  -- The loss is half the squared change in sale probability plus a term
  -- for a type that would never trade truthfully.
  have loss : max 0 x * (x - x / 2) - max 0 y * (x - y / 2) =
      (max 0 x - max 0 y) ^ 2 / 2 + (max 0 x - x) * max 0 y := by
    simp only [max_def]
    split_ifs <;> ring
  rw [← sub_nonneg, loss]
  exact add_nonneg (by positivity)
    (mul_nonneg (sub_nonneg.mpr (le_max_right _ _)) (le_max_left _ _))

/-- With independent uniform value and cost on [0,1] and quasilinear payoffs,
the common price for gains of at least ¼ makes honest participation optimal
in expectation for every type facing a truthful partner. -/
theorem balanced_price : Voluntary U U (cutoff (1 / 4)) price price := by
  refine ⟨price_means, ?_, ?_, ?_, ?_⟩
  · intro v hv r hr
    rw [buyer_payoff v hr, buyer_payoff v hv]
    exact best_report _ _
  · intro s hs r hr
    simp only [mul_neg, sub_neg_eq_add, neg_add_eq_sub]
    rw [seller_payoff s hr, seller_payoff s hs]
    exact best_report _ _
  · intro v hv
    rw [← sub_nonneg, buyer_payoff v hv]
    simpa using best_report (v - 1 / 4) 0
  intro s hs
  rw [← sub_nonneg, seller_payoff s hs]
  simpa using best_report (3 / 4 - s) 0

end
end Vohra.Bargain.UnitMarket
