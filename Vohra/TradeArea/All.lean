module

public import Vohra.TradeCutoff.Basic

@[expose] public section

/-! Pages 3 and 140–141. Trade probabilities and gains under uniform bargaining. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set
noncomputable section

private theorem unit_integral (g : ℝ → ℝ) :
    (∫ t, g t ∂U.μ) = ∫ t in Ioc (0 : ℝ) 1, g t := by
  rw [U.integral_eq, intervalIntegral.integral_of_le zero_le_one]
  simp [U, Vohra.Continuous.uniform]

-- For buyer value v above the cutoff, the gains v - s range from k to v.
private theorem integrate_gain {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) (f : ℝ → ℝ)
    (hi : Integrable (fun r => f (r.1 - r.2) * cutoff k r) joint) :
    (∫ r, f (r.1 - r.2) * cutoff k r ∂joint) = ∫ v in k..1, ∫ t in k..v, f t := by
  have he : EqOn (fun v => ∫ s, f (v - s) * cutoff k (v,s) ∂U.μ)
      ((Ioc k 1).indicator fun v => ∫ t in k..v, f t) (Ioc 0 1) := by
    intro v hv
    dsimp only
    have hs : EqOn (fun s => f (v - s) * cutoff k (v,s))
        ((Ioc 0 (v - k)).indicator fun s => f (v - s)) (Ioc 0 1) := by
      intro s h
      simp [cutoff, indicator_apply, h.1, le_sub_iff_add_le]
    rw [unit_integral, setIntegral_congr_fun measurableSet_Ioc hs,
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc le_rfl ((sub_le_self v hk.1).trans hv.2))]
    by_cases h : k < v
    · rw [indicator_of_mem (show v ∈ Ioc k 1 from ⟨h, hv.2⟩),
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr h.le),
        intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero]
    rw [indicator_of_notMem (show v ∉ Ioc k 1 from fun e => h e.1),
      Ioc_eq_empty_of_le (sub_nonpos.mpr (le_of_not_gt h)), setIntegral_empty]
  rw [integral_prod _ hi, unit_integral, setIntegral_congr_fun measurableSet_Ioc he,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc hk.1 le_rfl),
    ← intervalIntegral.integral_of_le hk.2]

/-- If the buyer's value and the seller's cost are independent and uniform on
[0,1] and k lies in [0,1], the chance that value exceeds or equals cost plus k
is (1 − k)²/2. -/
theorem cutoff_area {k : ℝ} (hk : k ∈ Set.Icc (0:ℝ) 1) :
    (∫ r, cutoff k r ∂joint) = (1 - k)^2 / 2 := by
  have h := integrate_gain hk (fun _ => 1) (by
    simpa only [one_mul] using ((feasible k).means U U).left)
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  rw [h, intervalIntegral.integral_comp_sub_right (fun x : ℝ => x), integral_id, sub_self]
  ring

/-- If the buyer's value and the seller's cost are independent and uniform on
[0,1] and k lies in [0,1], trading exactly when the gain is at least k yields
expected gains of (1 − k)²(1 + 2k)/6. -/
theorem cutoff_surplus {k : ℝ} (hk : k ∈ Set.Icc (0:ℝ) 1) :
    surplus U U (cutoff k) = (1 - k)^2 * (1 + 2*k) / 6 := by
  rw [surplus, integrate_gain hk (fun t => t) ((feasible k).gains U U)]
  simp_rw [integral_id]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    ((show Continuous (fun v : ℝ => v ^ 2) by fun_prop).intervalIntegrable _ _)
    intervalIntegrable_const, integral_pow, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- If the buyer's value and the seller's cost are independent and uniform on
[0,1], the buyer's value strictly exceeds the seller's cost half the time. -/
theorem strict_area : (∫ r, strictTrade r ∂joint) = 1 / 2 := by
  have : NullSingletonClass U.μ := by
    unfold Vohra.Continuous.Law.μ
    infer_instance
  have hne : ∀ᵐ r ∂joint, r.2 ≠ r.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_fst).compl).2
    exact Filter.Eventually.of_forall fun v => U.μ.ae_ne v
  calc
    _ = ∫ r, cutoff 0 r ∂joint := by
      apply integral_congr_ae
      filter_upwards [hne] with r hr
      simp only [strictTrade, cutoff, add_zero, hr.le_iff_lt]
    _ = 1 / 2 := by simpa using cutoff_area (left_mem_Icc.mpr zero_le_one)

end
end Vohra.Bargain.UnitMarket
