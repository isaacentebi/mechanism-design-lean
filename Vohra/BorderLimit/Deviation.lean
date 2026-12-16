module

public import Vohra.BorderLimit.Monotone

@[expose] public section

/-! A bounded random variable has mean absolute deviation at most half
its range. The linear term in the pointwise upper bound integrates to
zero. This gives a factor one half for averaging on bins. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Filter Vohra.Continuous.Grid
open Vohra.Continuous (Law)
noncomputable section

private theorem abs_bound {a b m x : ℝ} (hm : m ∈ Icc a b) (hx : x ∈ Icc a b) :
    2 * (b-a) * |x-m| ≤ (b-a)^2 + (2 * (a+b-2*m)) * (x-m) := by
  rcases le_total m x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [sq_nonneg (a+b-2*m),mul_nonneg (sub_nonneg.mpr hm.1) (sub_nonneg.mpr hx.2)]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith [sq_nonneg (a+b-2*m),mul_nonneg (sub_nonneg.mpr hm.2) (sub_nonneg.mpr hx.1)]

/-- Under a finite measure, the integral of the absolute deviation of a bounded integrable function from its mean is at most the total mass times half its range. -/
theorem deviation {μ : Measure ℝ} [IsFiniteMeasure μ] {A : ℝ → ℝ} {a b m : ℝ}
    (hi : Integrable A μ) (ha : ∀ᵐ t ∂μ, A t ∈ Icc a b)
    (hm : m ∈ Icc a b) (mean : (∫ t, A t ∂μ) = μ.real univ * m) :
    (∫ t, |A t - m| ∂μ) ≤ μ.real univ * (b-a) / 2 := by
  rcases (hm.1.trans hm.2).eq_or_lt with he|lt
  · have eq : (fun t => |A t - m|) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [ha] with t ht
      rw [show A t - m = 0 by linarith [hm.1,hm.2,ht.1,ht.2],abs_zero]
    rw [integral_congr_ae eq,integral_zero,he]
    simp
  have hd : Integrable (fun t => A t - m) μ := hi.sub (integrable_const m)
  have zero : (∫ t, A t - m ∂μ) = 0 := by
    rw [integral_sub hi (integrable_const _),mean,integral_const,smul_eq_mul,sub_self]
  have cmp : (∫ t, 2 * (b-a) * |A t - m| ∂μ) ≤
      ∫ t, (b-a)^2 + (2 * (a+b-2*m)) * (A t - m) ∂μ :=
    integral_mono_ae (hd.abs.const_mul _) ((integrable_const _).add (hd.const_mul _))
      (ha.mono fun _ h => abs_bound hm h)
  rw [integral_const_mul,integral_add (integrable_const _) (hd.const_mul _),integral_const,
    smul_eq_mul,integral_const_mul,zero,mul_zero,add_zero] at cmp
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * (b-a) by linarith)).mp
  exact cmp.trans_eq (by ring)

variable {n : ℕ} (F : Law 0 1) {A : ℝ → ℝ}

/-- For a unit-interval density positive almost everywhere, a nondecreasing probability schedule in each bin differs from its bin mean in integrated absolute error by at most half the bin's mass times the change across its endpoints. -/
theorem average_error_cell (hf : F.Positive) (ha : Shape A) (k : Bin n) :
    (∫ t in cell k, |A t - average F n A k| ∂F.μ) ≤
      mass F n k * (A (high k) - A (low k)) / 2 := by
  have e : (F.μ.restrict (cell k)).real univ = mass F n k := by
    simp [measureReal_def,mass]
  rw [← e]
  apply deviation (ha.integrable F).integrableOn (cell_bounds F ha k) (between_average F hf ha n k)
  rw [e,average_mul F hf]

end
end Vohra.BorderLimit
