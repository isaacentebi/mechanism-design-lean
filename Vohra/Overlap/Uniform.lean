module

public import Vohra.Overlap.Positive
public import Vohra.Continuous.Examples

@[expose] public section

/-! Chapter 1, p. 3.  A calculation for the unit-interval uniform law. -/

namespace Vohra.Bargain
open MeasureTheory Set
open Vohra.Continuous (uniform)
noncomputable section

/-- At buyer value t in the unit interval, the mean gap against a uniformly distributed seller cost on that interval is t²/2. -/
theorem gap_uniform_inner {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ s, gap 0 1 (t, s) ∂uniform.μ) = t ^ 2 / 2 := by
  have he : EqOn (fun s => uniform.pdf s * gap 0 1 (t, s))
      ((Ioc 0 t).indicator fun s => t - s) (Ioc 0 1) := by
    intro s hs
    simp only [uniform, gap, one_mul, min_eq_right ht.2, max_eq_right hs.1.le]
    by_cases h : s ≤ t
    · rw [indicator_of_mem (show s ∈ Ioc 0 t from ⟨hs.1, h⟩), max_eq_right (sub_nonneg.mpr h)]
    rw [indicator_of_notMem (show s ∉ Ioc 0 t from fun he => h he.2),
      max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
  rw [uniform.integral_eq, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc he, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc le_rfl ht.2), ← intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- Independent buyer and seller types uniform on the unit interval have expected gap one sixth. -/
theorem gap_uniform : (∫ r, gap 0 1 r ∂(uniform.μ.prod uniform.μ)) = 1 / 6 := by
  rw [integral_prod _ (gap_integrable uniform uniform)]
  calc
    _ = ∫ t, t ^ 2 / 2 ∂uniform.μ :=
      integral_congr_ae (uniform.ae_mem.mono fun _ ht => gap_uniform_inner ht)
    _ = 1 / 6 := by
      rw [uniform.integral_eq]
      simp only [uniform, one_mul, intervalIntegral.integral_div, integral_pow]
      norm_num

end
end Vohra.Bargain
