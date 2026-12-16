module

public import Vohra.TradeCutoff.Basic

@[expose] public section

/-! Pages 3 and 140–141. A fixed price for bilateral trade, with the
buyer’s value first and the seller’s cost second. Both accept at equality. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set
noncomputable section

def postedTrade (c : ℝ) : Rule := fun r => if r.2 ≤ c ∧ c ≤ r.1 then 1 else 0

def postedPayment (c : ℝ) : Rule := fun r => c * postedTrade c r

/-- For any real posted price and reports, trade occurs exactly when reported cost
is at most the price and reported value is at least the price, with the buyer paying
the seller that price on trade and zero otherwise. -/
theorem posted_outcome (c : ℝ) (r : ℝ × ℝ) :
    (postedTrade c r = 1 ↔ r.2 ≤ c ∧ c ≤ r.1) ∧
    (postedTrade c r = 0 ↔ ¬ (r.2 ≤ c ∧ c ≤ r.1)) ∧
    postedPayment c r = if r.2 ≤ c ∧ c ≤ r.1 then c else 0 := by
  unfold postedPayment postedTrade
  split_ifs <;> simp_all

/-- For any real posted price, the trade rule is measurable and gives a probability
at every pair of reports in the unit interval. -/
theorem posted_feasible (c : ℝ) : Feasible 0 1 0 1 (postedTrade c) := by
  refine ⟨Measurable.ite ((measurableSet_le measurable_snd measurable_const).inter
    (measurableSet_le measurable_const measurable_fst)) measurable_const measurable_const, ?_⟩
  intro r _
  unfold postedTrade
  split <;> simp

/-- Under independent unit-uniform reports and any real posted price, the buyer’s
payment equals the seller’s receipt at every report pair, is measurable and integrable
jointly and at each own report, and leaves zero expected deficit. -/
theorem posted_transfers (c : ℝ) :
    Measurable (postedPayment c) ∧ Transfers U U (postedPayment c) (postedPayment c) ∧
    deficit U U (postedPayment c) (postedPayment c) = 0 := by
  have hm : Measurable (postedPayment c) := measurable_const.mul (posted_feasible c).measurable
  have hb : ∀ r, Box 0 1 0 1 r → ‖postedPayment c r‖ ≤ |c| := by
    intro r _
    rw [Real.norm_eq_abs, (posted_outcome c r).2.2]
    split <;> simp
  exact ⟨hm, bounded_transfers U U hm hm _ _ hb hb, by simp [deficit]⟩

/-- For any real posted price, seller report and set of buyer reports, a buyer
earning value times trade minus payment weakly prefers truth to every other report. -/
theorem posted_buyer (c s : ℝ) (A : Set ℝ) :
    IC.HonestOn A (fun v => postedTrade c (v,s)) (fun v => postedPayment c (v,s)) := by
  intro v _ t _
  by_cases h : s ≤ c
  · simp only [postedPayment, postedTrade, h, true_and]
    split_ifs <;> linarith
  simp [postedPayment, postedTrade, h]

/-- For any real posted price, buyer report and set of seller reports, a seller
earning payment minus cost times trade weakly prefers truth to every other report. -/
theorem posted_seller (c v : ℝ) (A : Set ℝ) :
    IC.HonestOn A (fun s => -postedTrade c (v,s)) (fun s => -postedPayment c (v,s)) := by
  intro s _ t _
  by_cases h : c ≤ v
  · simp only [postedPayment, postedTrade, h, and_true]
    split_ifs <;> linarith
  simp [postedPayment, postedTrade, h]

/-- For every real price, value and cost, truthful trade at the posted price
gives both parties nonnegative gains over no trade under quasilinear payoffs. -/
theorem posted_IR (c : ℝ) (r : ℝ × ℝ) :
    postedPayment c r ∈ Icc (r.2 * postedTrade c r) (r.1 * postedTrade c r) := by
  unfold postedPayment postedTrade
  split <;> simp_all

private theorem unit_closed (g : ℝ → ℝ) :
    (∫ t, g t ∂U.μ) = ∫ t in Icc (0 : ℝ) 1, g t := by
  rw [U.integral_eq, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  simp [U, Vohra.Continuous.uniform]

-- Use closed intervals first to keep both acceptance conditions exact at the price.
private theorem trade_integral {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (f : Rule)
    (hi : Integrable (fun r => f r * postedTrade c r) joint) :
    (∫ r, f r * postedTrade c r ∂joint) = ∫ v in c..1, ∫ s in (0 : ℝ)..c, f (v,s) := by
  have he : EqOn (fun v => ∫ s, f (v,s) * postedTrade c (v,s) ∂U.μ)
      ((Icc c 1).indicator fun v => ∫ s in (0 : ℝ)..c, f (v,s)) (Icc 0 1) := by
    intro v hv
    dsimp only
    by_cases h : c ≤ v
    · have hs : EqOn (fun s => f (v,s) * postedTrade c (v,s))
          ((Icc 0 c).indicator fun s => f (v,s)) (Icc 0 1) := by
        intro s hs
        simp [postedTrade, h, indicator_apply, hs.1]
      rw [indicator_of_mem (show v ∈ Icc c 1 from ⟨h,hv.2⟩), unit_closed,
        setIntegral_congr_fun measurableSet_Icc hs, setIntegral_indicator measurableSet_Icc,
        inter_eq_right.mpr (Icc_subset_Icc le_rfl hc.2), integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hc.1]
    simp [postedTrade, h]
  rw [integral_prod _ hi, unit_closed, setIntegral_congr_fun measurableSet_Icc he,
    setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr (Icc_subset_Icc hc.1 le_rfl),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hc.2]

/-- For independent buyer value and seller cost uniform on [0,1], a posted price c
in [0,1] leads to trade with probability c(1 − c). -/
theorem posted_probability {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (∫ r, postedTrade c r ∂joint) = c * (1 - c) := by
  have h := trade_integral hc (fun _ => 1) (by
    simpa only [one_mul] using ((posted_feasible c).means U U).left)
  simpa only [one_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    mul_comm] using h

/-- For independent buyer value and seller cost uniform on [0,1], a posted price c
in [0,1] yields expected gains from trade of c(1 − c)/2. -/
theorem posted_surplus {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    surplus U U (postedTrade c) = c * (1 - c) / 2 := by
  have inner (v : ℝ) : (∫ s in (0 : ℝ)..c, v - s) = c * v - c ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun s : ℝ => s) from continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [surplus, trade_integral hc (fun r => r.1 - r.2) ((posted_feasible c).gains U U)]
  simp_rw [inner]
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun v : ℝ => c * v) by fun_prop).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- With independent unit-uniform private value and cost and quasilinear payoffs,
posting one half makes truth a dominant strategy for each party, gives both nonnegative
gains at every type pair, balances payments exactly and yields trade probability 1/4
and expected gains 1/8. -/
theorem posted_half : ∃ x p, Feasible 0 1 0 1 x ∧ Transfers U U p p ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1, IC.HonestOn (Set.Icc 0 1) (fun v => x (v,s)) (fun v => p (v,s))) ∧
    (∀ v ∈ Set.Icc (0:ℝ) 1, IC.HonestOn (Set.Icc 0 1) (fun s => -x (v,s)) (fun s => -p (v,s))) ∧
    (∀ r, Box 0 1 0 1 r → p r ∈ Set.Icc (r.2 * x r) (r.1 * x r)) ∧
    (∫ r, x r ∂joint) = 1 / 4 ∧ surplus U U x = 1 / 8 := by
  have h : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  refine ⟨postedTrade (1/2), postedPayment (1/2), posted_feasible _,
    (posted_transfers _).2.1, fun s _ => posted_buyer _ s _,
    fun v _ => posted_seller _ v _, fun r _ => posted_IR _ r, ?_, ?_⟩
  · rw [posted_probability h]
    norm_num
  rw [posted_surplus h]
  norm_num

end
end Vohra.Bargain.UnitMarket
