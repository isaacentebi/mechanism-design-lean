module

public import Vohra.IC.Envelope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

/-! Section 6.2.7.  The two primitives in integration by parts are absolutely
continuous, even when the allocation jumps and the density is unbounded. -/

namespace Vohra.Continuous
open MeasureTheory Set IC
noncomputable section

variable {a b : ℝ} {q p g : ℝ → ℝ}

theorem integrable_mono (hab : a ≤ b) (hq : MonotoneOn q (Icc a b)) :
    IntervalIntegrable q volume a b := by
  rw [← uIcc_of_le hab] at hq
  exact hq.intervalIntegrable

theorem mul_mono_integrable (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (hq : MonotoneOn q (Icc a b)) :
    IntervalIntegrable (fun t => g t * q t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine hg.1.mul_bdd (integrable_mono hab hq).aestronglyMeasurable
    (c := max |q a| |q b|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs (hq (left_mem_Icc.mpr hab) ht' ht'.1)
    (hq ht' (right_mem_Icc.mpr hab) ht'.2)

/-- With linear private values and truthful charges on a closed interval, the utility difference lies between the two endpoint quantities times the change in type. -/
theorem utility_bounds (h : HonestOn (Icc a b) q p) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (t - s) * q s ≤ (t * q t - p t) - (s * q s - p s) ∧
    (t * q t - p t) - (s * q s - p s) ≤ (t - s) * q t := by
  constructor <;> linarith [h t ht s hs, h s hs t ht]

/-- With linear private values and nonnegative quantities on a closed interval, truthful utility never decreases with type. -/
theorem utility_monotone (h : HonestOn (Icc a b) q p) (hq : ∀ t ∈ Icc a b, 0 ≤ q t) :
    MonotoneOn (fun t => t * q t - p t) (Icc a b) := by
  intro s hs t ht hst
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hst) (hq s hs)).trans
    (utility_bounds h hs ht).1)

/-- If reporting truthfully maximizes type times quantity minus payment on a nonempty compact
interval, the resulting payoff is absolutely continuous and its slope equals quantity almost
everywhere, even if quantity jumps. -/
theorem utility_regular (hab : a ≤ b) (h : HonestOn (Icc a b) q p) :
    AbsolutelyContinuousOnInterval (fun t => t * q t - p t) a b ∧
    ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt (fun x => x * q x - p x) (q t) t := by
  let u := a * q a - p a
  have hu : EqOn (fun t => (∫ x in a..t, q x) + u) (fun t => t * q t - p t) (Icc a b) := by
    intro t ht
    dsimp [u]
    linarith [((payment_formula ordConnected_Icc (left_mem_Icc.mpr hab)).mp h).2 t ht]
  have hi := integrable_mono hab h.monotone
  have ha := hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hc : AbsolutelyContinuousOnInterval (fun _ => u) a b :=
    (LipschitzWith.const u).lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨(ha.fun_add hc).congr (by rwa [uIcc_of_le hab]), ?_⟩
  filter_upwards [hi.ae_hasDerivAt_integral, volume.ae_ne a, volume.ae_ne b] with t ht hta htb h
  have hd := ht (by rwa [uIcc_of_le hab]) a (by simp)
  apply (hd.add_const u).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne h.1 (Ne.symm hta)) (lt_of_le_of_ne h.2 htb)]
    with x hx using (hu hx).symm

/-- A nonnegative density with total mass one on the given compact interval. -/
structure Law (a b : ℝ) where
  le : a ≤ b
  pdf : ℝ → ℝ
  nonneg : ∀ t ∈ Icc a b, 0 ≤ pdf t
  total : (∫ t in a..b, pdf t) = 1

namespace Law
variable (F : Law a b)

theorem integrable : IntervalIntegrable F.pdf volume a b := by
  by_contra hn
  exact one_ne_zero (F.total.symm.trans (intervalIntegral.integral_undef hn))

def cdf (t : ℝ) := ∫ x in a..t, F.pdf x

def virtual (t : ℝ) := t - (1 - F.cdf t) / F.pdf t

def Positive : Prop := ∀ᵐ t : ℝ, t ∈ Icc a b → 0 < F.pdf t

theorem cdf_ac : AbsolutelyContinuousOnInterval F.cdf a b :=
  F.integrable.absolutelyContinuousOnInterval_intervalIntegral (by simp)

theorem tail_continuous : ContinuousOn (fun t => 1 - F.cdf t) (uIcc a b) :=
  continuousOn_const.sub F.cdf_ac.continuousOn

/-- For an integrable rent derivative and a normalized density on a compact interval, the mean accumulated rent equals its derivative integrated against the survival probability. -/
theorem rent_integral (hg : IntervalIntegrable g volume a b) :
    (∫ t in a..b, F.pdf t * (∫ x in a..t, g x)) =
      ∫ t in a..b, (1 - F.cdf t) * g t := by
  let G := fun t => ∫ x in a..t, g x
  have hG : AbsolutelyContinuousOnInterval G a b :=
    hg.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have h1 : (∫ t in a..b, F.pdf t * G t) = ∫ t in a..b, G t * deriv F.cdf t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [F.integrable.ae_hasDerivAt_integral] with t ht hm
    have d : deriv F.cdf t = F.pdf t := (ht (uIoc_subset_uIcc hm) a (by simp)).deriv
    rw [d, mul_comm]
  have h2 : (∫ t in a..b, deriv G t * F.cdf t) = ∫ t in a..b, F.cdf t * g t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hg.ae_hasDerivAt_integral] with t ht hm
    have d : deriv G t = g t := (ht (uIoc_subset_uIcc hm) a (by simp)).deriv
    rw [d, mul_comm]
  have he (t : ℝ) : (1 - F.cdf t) * g t = g t - F.cdf t * g t := by ring
  change (∫ t in a..b, F.pdf t * G t) = _
  simp_rw [he]
  rw [h1, hG.integral_mul_deriv_eq_deriv_mul F.cdf_ac, h2,
    intervalIntegral.integral_sub hg (hg.continuousOn_mul F.cdf_ac.continuousOn)]
  simp [G, cdf, F.total]

/-- On a compact interval with a normalized density, an envelope payment with integrable weighted gross value and integrable rent derivative has mean equal to mean gross value less the survival-weighted derivative and the bottom rent. -/
theorem revenue_from_envelope {gross : ℝ → ℝ} {u : ℝ}
    (hval : IntervalIntegrable (fun t => F.pdf t * gross t) volume a b)
    (hg : IntervalIntegrable g volume a b)
    (hp : ∀ t ∈ Icc a b, p t = gross t - (∫ x in a..t, g x) - u) :
    (∫ t in a..b, F.pdf t * p t) =
      (∫ t in a..b, F.pdf t * gross t - (1 - F.cdf t) * g t) - u := by
  have hr := F.integrable.mul_continuousOn
    (hg.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)).continuousOn
  have he : (∫ t in a..b, F.pdf t * p t) =
      ∫ t in a..b, F.pdf t * gross t - F.pdf t * (∫ x in a..t, g x) - F.pdf t * u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le F.le]
    intro t ht
    dsimp only
    rw [hp t ht]
    ring
  rw [he, intervalIntegral.integral_sub (hval.sub hr) (F.integrable.mul_const u),
    intervalIntegral.integral_sub hval hr, intervalIntegral.integral_mul_const, F.total, one_mul,
    F.rent_integral hg, intervalIntegral.integral_sub hval (hg.continuousOn_mul F.tail_continuous)]

/-- If truthful reporting maximizes type times quantity minus payment on a compact interval with
any probability density, mean payment equals the integral of quantity times the difference
between type times density and the probability of a higher type, less the lowest type’s payoff. -/
theorem density_revenue (h : HonestOn (Icc a b) q p) :
    (∫ t in a..b, F.pdf t * p t) =
      (∫ t in a..b, (t * F.pdf t - (1 - F.cdf t)) * q t) - (a * q a - p a) := by
  have hval : IntervalIntegrable (fun t => F.pdf t * (t * q t)) volume a b := by
    simpa only [mul_assoc, id] using
      mul_mono_integrable F.le (F.integrable.mul_continuousOn continuousOn_id) h.monotone
  rw [F.revenue_from_envelope hval (integrable_mono F.le h.monotone)
    (((payment_formula ordConnected_Icc (left_mem_Icc.mpr F.le)).mp h).2)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  ring

/-- If truthful reporting maximizes type times quantity minus payment on a compact interval with
a probability density positive almost everywhere, mean payment equals the mean of virtual value
times quantity minus the lowest type’s payoff. -/
theorem expected_revenue (hf : F.Positive) (h : HonestOn (Icc a b) q p) :
    (∫ t in a..b, F.pdf t * p t) =
      (∫ t in a..b, F.pdf t * (F.virtual t * q t)) - (a * q a - p a) := by
  rw [F.density_revenue h]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hf] with t ht hm
  have hn := (ht (by rw [← uIcc_of_le F.le]; exact uIoc_subset_uIcc hm)).ne'
  unfold virtual
  field_simp

end Law
end
end Vohra.Continuous
