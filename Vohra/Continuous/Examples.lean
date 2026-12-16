module

public import Vohra.Continuous.Product
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! Section 6.2.7.  Three distinctions in the continuous argument. -/

namespace Vohra.Continuous
open MeasureTheory Set IC
noncomputable section

def buy (t : ℝ) : ℝ := if 1 / 2 < t then 1 else 0

/-- The nondecreasing function that is zero up to and including ½ and one thereafter has
derivative zero almost everywhere yet fails to be absolutely continuous on [0,1]. -/
theorem derivative_insufficient :
    Monotone buy ∧ (∀ᵐ t : ℝ, HasDerivAt buy 0 t) ∧ ¬ AbsolutelyContinuousOnInterval buy 0 1 := by
  have hd : ∀ᵐ t : ℝ, HasDerivAt buy 0 t := by
    filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with t ht
    rcases ht.lt_or_gt with h | h
    · apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with x hx using ite_eq_right (not_lt.mpr (le_of_lt hx))
    apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with x hx using ite_eq_left hx
  refine ⟨?_, hd, ?_⟩
  · intro s t hst
    unfold buy
    split_ifs <;> norm_num
    linarith
  intro hc
  obtain ⟨c,hc⟩ := hc.const_of_ae_hasDerivAt_zero (hd.mono fun _ h _ => h)
  have he := (hc 0 (by simp)).trans (hc 1 (by simp)).symm
  norm_num [buy] at he

def uniform : Law 0 1 where
  le := zero_le_one
  pdf := fun _ => 1
  nonneg := fun _ _ => zero_le_one
  total := by simp

theorem uniform_virtual (t : ℝ) : uniform.virtual t = 2 * t - 1 := by
  simp [Law.virtual, uniform, Law.cdf]
  ring

def posted (t : ℝ) := (1 / 2) * buy t

theorem posted_honest : HonestOn (Icc 0 1) buy posted := by
  intro t _ s _
  unfold posted buy
  split_ifs <;> linarith

theorem posted_IR (t : ℝ) : 0 ≤ t * buy t - posted t := by
  unfold posted buy
  split <;> linarith

theorem posted_revenue : (∫ t, posted t ∂uniform.μ) = 1 / 4 := by
  rw [uniform.integral_eq, intervalIntegral.integral_of_le zero_le_one]
  have he : EqOn (fun t => uniform.pdf t * posted t)
      ((Ioc (1 / 2 : ℝ) 1).indicator fun _ => (1 / 2 : ℝ)) (Ioc 0 1) := by
    intro t ht
    simp [uniform, posted, buy, indicator_apply, ht.2]
  rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc (by norm_num) le_rfl),
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  norm_num [intervalIntegral.integral_const]

/-- For one buyer earning private value times winning chance minus payment with value uniform on
[0,1], virtual value rises strictly and selling only above ½ at a price of ½ is truthful, gives
every type nonnegative payoff and earns ¼, while any truthful sale that always awards the item
and gives every type nonnegative payoff earns at most zero. -/
theorem forced_sale_loses :
    StrictMono uniform.virtual ∧ HonestOn (Icc 0 1) buy posted ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t * buy t - posted t) ∧
    (∫ t, posted t ∂uniform.μ) = 1 / 4 ∧
    ∀ p, HonestOn (Icc 0 1) (fun _ => 1) p → (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t - p t) →
      (∫ t, p t ∂uniform.μ) ≤ 0 := by
  refine ⟨?_, posted_honest, fun t _ => posted_IR t, posted_revenue, ?_⟩
  · intro s t hst
    rw [uniform_virtual, uniform_virtual]
    linarith
  intro p h hr
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have he : (∫ t, p t ∂uniform.μ) = ∫ _ : ℝ, p 0 ∂uniform.μ := by
    apply integral_congr_ae
    filter_upwards [uniform.ae_mem] with t ht
    linarith [h t ht 0 h0, h 0 h0 t ht]
  rw [he]
  simpa using sub_nonneg.mp (hr 0 h0)

/-- For one buyer earning private value times winning chance minus payment with value uniform on
[0,1], every truthful lottery awarding at most one item and giving type zero nonnegative payoff
earns at most ¼, attained by selling for ½ to types above ½. -/
theorem uniform_optimum {q p : ℝ → ℝ} (h : HonestOn (Icc 0 1) q p)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ Icc 0 1) (hr : 0 ≤ 0 * q 0 - p 0) :
    (∫ t, p t ∂uniform.μ) ≤ (∫ t, posted t ∂uniform.μ) ∧
    (∫ t, posted t ∂uniform.μ) = 1 / 4 := by
  have hf : uniform.Positive := Filter.Eventually.of_forall fun _ _ => zero_lt_one
  have hi {x : ℝ → ℝ} (hm : MonotoneOn x (Icc 0 1)) :
      Integrable (fun t => uniform.virtual t * x t) uniform.μ := by
    rw [uniform.integrable_iff]
    simp only [← mul_assoc]
    exact mul_mono_integrable uniform.le
      ((uniform.integrable_iff _).mp (uniform.virtual_integrable hf)) hm
  refine ⟨?_, posted_revenue⟩
  rw [uniform.revenue_eq hf h, uniform.revenue_eq hf posted_honest]
  refine sub_le_sub ?_ (by norm_num [posted, buy] at hr ⊢; exact hr)
  apply integral_mono_ae (hi h.monotone) (hi posted_honest.monotone)
  filter_upwards [uniform.ae_mem] with t ht
  rw [uniform_virtual, buy]
  split
  · exact mul_le_mul_of_nonneg_left (hq t ht).2 (by linarith)
  exact mul_le_mul_of_nonpos_left (hq t ht).1 (by linarith)

def gap : Law 0 2 where
  le := by norm_num
  pdf := (Ioc (1 : ℝ) 2).indicator (fun _ => 1)
  nonneg := by
    intro t _
    simp only [indicator_apply]
    split <;> norm_num
  total := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc zero_le_one le_rfl),
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    norm_num

private theorem gap_cdf {t : ℝ} (ht : t ∈ Ioc (1 : ℝ) 2) : gap.cdf t = t - 1 := by
  rw [Law.cdf, intervalIntegral.integral_of_le (zero_le_one.trans ht.1.le)]
  simp only [gap, setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_eq_right zero_le_one,
    min_eq_left ht.2, ← intervalIntegral.integral_of_le ht.1.le]
  simp

/-- For one buyer with reports in [0,2], private value uniform on (1,2] and payoff equal to
value times winning chance minus payment, giving the item away at every report is truthful and
earns zero even though expected virtual surplus is one because the density vanishes on [0,1]. -/
theorem zero_density_gap :
    HonestOn (Icc 0 2) (fun _ => 1) (fun _ => 0) ∧
    (∫ _ : ℝ, (0 : ℝ) ∂gap.μ) = 0 ∧ (∫ t, gap.virtual t ∂gap.μ) = 1 ∧ ¬gap.Positive := by
  have h : HonestOn (Icc 0 2) (fun _ => 1) (fun _ => 0) := fun _ _ _ _ => le_rfl
  have hv : (∫ t, gap.virtual t ∂gap.μ) = 1 := by
    rw [gap.integral_eq, intervalIntegral.integral_of_le gap.le]
    have he (t : ℝ) : gap.pdf t * gap.virtual t =
        (Ioc (1 : ℝ) 2).indicator gap.virtual t := by
      change ((Ioc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) t) * _ = _
      simp [indicator_apply]
    simp_rw [he]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc zero_le_one le_rfl)]
    have eq : EqOn gap.virtual (fun t => 2 * t - 2) (Ioc 1 2) := by
      intro t ht
      rw [Law.virtual, gap_cdf ht, show gap.pdf t = 1 from indicator_of_mem ht (fun _ => (1 : ℝ))]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc eq,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      intervalIntegral.integral_sub (((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _).const_mul 2)
        intervalIntegrable_const, intervalIntegral.integral_const_mul]
    norm_num
  refine ⟨h, by simp, hv, fun hn => ?_⟩
  have he := gap.revenue_eq hn h
  norm_num [hv] at he

end
end Vohra.Continuous
