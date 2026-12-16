module

public import Vohra.Continuous.Product
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! Section 6.2.7, pp. 134–135.  Hold other signals fixed.  The value
of the object can be a nonlinear function of the reported signal. -/

namespace Vohra.Continuous.Signal
open MeasureTheory Set Function
noncomputable section

variable {a b s t : ℝ} {v q p : ℝ → ℝ}

def Truthful (a b : ℝ) (v q p : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, v t * q s - p s ≤ v t * q t - p t

def price (v q : ℝ → ℝ) (a t : ℝ) :=
  v t * q t - ∫ x in a..t, deriv v x * q x

def virtual (F : Law a b) (v : ℝ → ℝ) (t : ℝ) :=
  v t - ((1 - F.cdf t) / F.pdf t) * deriv v t

theorem Truthful.monotone (h : Truthful a b v q p) (hv : StrictMonoOn v (Icc a b)) :
    MonotoneOn q (Icc a b) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  by_contra! hgt
  linarith [h t ht s hs, h s hs t ht,
    mul_pos (sub_pos.mpr (hv hs ht hst)) (sub_pos.mpr hgt)]

private theorem subinterval (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    uIcc s t ⊆ uIcc a b := by
  rw [uIcc_of_le (hs.1.trans hs.2)]
  exact ordConnected_Icc.uIcc_subset hs ht

theorem rent_bounds (hac : AbsolutelyContinuousOnInterval v a b)
    (hv : MonotoneOn v (Icc a b)) (hq : MonotoneOn q (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    (v t - v s) * q s ≤ (∫ x in s..t, deriv v x * q x) ∧
    (∫ x in s..t, deriv v x * q x) ≤ (v t - v s) * q t := by
  have hc := hac.mono (subinterval hs ht)
  have hi := hc.intervalIntegrable_deriv
  have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hq' := hq.mono sub
  have hn (x : ℝ) (hx : x ∈ Ioo s t) : 0 ≤ deriv v x := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact (hv.mono sub).derivWithin_nonneg
  have hmul := mul_mono_integrable hst hi hq'
  rw [← hc.integral_deriv_eq_sub, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const]
  constructor
  · apply intervalIntegral.integral_mono_on_of_le_Ioo hst (hi.mul_const _) hmul
    intro x hx
    exact mul_le_mul_of_nonneg_left (hq hs (sub (Ioo_subset_Icc_self hx)) hx.1.le) (hn x hx)
  apply intervalIntegral.integral_mono_on_of_le_Ioo hst hmul (hi.mul_const _)
  intro x hx
  exact mul_le_mul_of_nonneg_left (hq (sub (Ioo_subset_Icc_self hx)) ht hx.2.le) (hn x hx)

/-- At fixed other signals, an absolutely continuous nondecreasing own value and nondecreasing quantity on a compact interval make the derivative-weighted envelope truthful. -/
theorem price_truthful (hac : AbsolutelyContinuousOnInterval v a b)
    (hv : MonotoneOn v (Icc a b)) (hq : MonotoneOn q (Icc a b)) :
    Truthful a b v q (price v q a) := by
  intro t ht s hs
  have hab := ht.1.trans ht.2
  have hi := mul_mono_integrable hab hac.intervalIntegrable_deriv hq
  have ha := left_mem_Icc.mpr hab
  have d := intervalIntegral.integral_interval_sub_left
    (hi.mono_set (subinterval ha ht)) (hi.mono_set (subinterval ha hs))
  unfold price
  rcases le_total s t with le | le
  · linarith [(rent_bounds hac hv hq hs ht le).1]
  rw [intervalIntegral.integral_symm t s] at d
  linarith [(rent_bounds hac hv hq ht hs le).2]

theorem price_IR (hac : AbsolutelyContinuousOnInterval v a b)
    (hv : MonotoneOn v (Icc a b)) (hq : MonotoneOn q (Icc a b))
    (hn : 0 ≤ q a) (ht : t ∈ Icc a b) : 0 ≤ v t * q t - price v q a t := by
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  rw [price, sub_sub_cancel]
  exact (mul_nonneg (sub_nonneg.mpr (hv ha ht ht.1)) hn).trans
    (rent_bounds hac hv hq ha ht ht.1).1

private theorem to_values (hv : StrictMonoOn v (Icc a b)) (h : Truthful a b v q p) :
    IC.HonestOn (v '' Icc a b) (q ∘ invFunOn v (Icc a b)) (p ∘ invFunOn v (Icc a b)) := by
  rintro _ ⟨t,ht,rfl⟩ _ ⟨s,hs,rfl⟩
  simpa only [comp_apply, hv.injOn.leftInvOn_invFunOn ht, hv.injOn.leftInvOn_invFunOn hs]
    using h t ht s hs

/-- With other signals fixed, if payoff is value times quantity minus payment and value is
strictly increasing and absolutely continuous in one’s signal on a nonempty compact interval,
honesty is optimal exactly when quantity is nondecreasing and payment equals gross value minus
the lowest signal’s payoff and the integral of quantity times marginal value from the lowest
signal to the report. -/
theorem payment_formula (hab : a ≤ b) (hac : AbsolutelyContinuousOnInterval v a b)
    (hv : StrictMonoOn v (Icc a b)) :
    Truthful a b v q p ↔ MonotoneOn q (Icc a b) ∧
      ∀ t ∈ Icc a b, p t = price v q a t - (v a * q a - p a) := by
  constructor
  · intro h
    have hm := h.monotone hv
    have hprice := price_truthful hac hv.monotoneOn hm
    have hc : ContinuousOn v (Icc a b) := by
      rw [← uIcc_of_le hab]
      exact hac.continuousOn
    have conn : OrdConnected (v '' Icc a b) := by
      rw [hc.image_Icc_of_monotoneOn hab hv.monotoneOn]
      exact ordConnected_Icc
    have ha := left_mem_Icc.mpr hab
    refine ⟨hm, fun t ht => ?_⟩
    have he := IC.interval_unique conn (to_values hv h) (to_values hv hprice)
      (mem_image_of_mem v ha) (mem_image_of_mem v ht)
    simp only [comp_apply, hv.injOn.leftInvOn_invFunOn ht, hv.injOn.leftInvOn_invFunOn ha,
      price, intervalIntegral.integral_same] at he ⊢
    linarith
  rintro ⟨hm,hp⟩ t ht s hs
  rw [hp s hs, hp t ht]
  linarith [price_truthful hac hv.monotoneOn hm t ht s hs]

/-- With other signals fixed, if value is strictly increasing and absolutely continuous in one’s
signal on a compact interval with conditional density positive almost everywhere and truthful
reporting maximizes value times quantity minus payment, the expected payment equals the mean of
conditional virtual value times quantity minus the lowest signal’s payoff. -/
theorem expected_revenue (F : Law a b) (hf : F.Positive)
    (hac : AbsolutelyContinuousOnInterval v a b) (hv : StrictMonoOn v (Icc a b))
    (h : Truthful a b v q p) :
    (∫ t, p t ∂F.μ) = (∫ t, virtual F v t * q t ∂F.μ) - (v a * q a - p a) := by
  obtain ⟨hq,hp⟩ := (payment_formula F.le hac hv).mp h
  have hval : IntervalIntegrable (fun t => F.pdf t * (v t * q t)) volume a b := by
    simpa only [mul_assoc] using
      mul_mono_integrable F.le (F.integrable.mul_continuousOn hac.continuousOn) hq
  rw [F.integral_eq, F.integral_eq, F.revenue_from_envelope hval
    (mul_mono_integrable F.le hac.intervalIntegrable_deriv hq) hp]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hf] with t ht hm
  have hn := (ht (by rw [← uIcc_of_le F.le]; exact uIoc_subset_uIcc hm)).ne'
  unfold virtual
  field_simp

end
end Vohra.Continuous.Signal
