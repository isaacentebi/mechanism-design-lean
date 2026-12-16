module

public import Vohra.BorderLimit.Deviation

@[expose] public section

/-! Sum the local errors using the largest bin mass and the telescoping
increments of a probability schedule. Left endpoint sampling will be
useful for compactness, while averages preserve feasibility. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Function Filter Vohra.Continuous.Grid
open Vohra.Continuous (Law)
open scoped Topology
noncomputable section

variable {n : ℕ} (F : Law 0 1) {A : ℝ → ℝ} {a : Bin n → ℝ}

private theorem embed_indicator (a : Bin n → ℝ) :
    embed a = fun t => ∑ k, (cell k).indicator (fun _ => a k) t := by
  classical
  funext t
  simp [embed,cell,indicator_apply]

theorem measurable_embed (a : Bin n → ℝ) : Measurable (embed a) := by
  rw [embed_indicator]
  exact Finset.measurable_fun_sum _ fun k _ => measurable_const.indicator (cell_measurable k)

theorem integrable_embed (a : Bin n → ℝ) : Integrable (embed a) F.μ := by
  rw [embed_indicator]
  exact integrable_finsetSum _ fun k _ => (integrable_const _).indicator (cell_measurable k)

theorem split_error (hi : Integrable A F.μ) (a : Bin n → ℝ) :
    (∫ t, |A t - embed a t| ∂F.μ) = ∑ k, ∫ t in cell k, |A t - a k| ∂F.μ := by
  rw [split_integral F (A := fun t => |A t - embed a t|) (hi.sub (integrable_embed F a)).abs n]
  refine Finset.sum_congr rfl fun k _ => setIntegral_congr_fun (cell_measurable k) ?_
  intro t ht
  simp only [embed_on a ht]

private theorem variation_error (ha : Shape A) {r : ℝ} (hr : 0 ≤ r)
    (bound : ∀ k, (∫ t in cell k, |A t - a k| ∂F.μ) ≤
      r * (mass F n k * (A (high k) - A (low k)))) :
    (∫ t, |A t - embed a t| ∂F.μ) ≤ r * (largest F n * (A 1 - A 0)) := by
  rw [split_error F (ha.integrable F)]
  calc
    _ ≤ ∑ k : Bin n, r * (largest F n * (A (high k) - A (low k))) := by
      refine Finset.sum_le_sum fun k _ => (bound k).trans (mul_le_mul_of_nonneg_left ?_ hr)
      exact mul_le_mul_of_nonneg_right (mass_le_largest _ _)
        (sub_nonneg.mpr (ha.mono (low_in _) (high_in _) (low_lt _).le))
    _ = _ := by rw [← Finset.mul_sum,← Finset.mul_sum,sum_changes]

private theorem change_le_one (ha : Shape A) : A 1 - A 0 ≤ 1 :=
  (sub_le_self _ (ha.bounds 0 (left_mem_Icc.mpr zero_le_one)).1).trans
    (ha.bounds 1 (right_mem_Icc.mpr zero_le_one)).2

/-- Under a unit-interval density positive almost everywhere, the L¹ error of bin averages for nondecreasing interim probabilities is at most half the largest bin mass times the total increase. -/
theorem average_error_variation (hf : F.Positive) (ha : Shape A) (n : ℕ) :
    (∫ t, |A t - embed (average F n A) t| ∂F.μ) ≤ largest F n / 2 * (A 1 - A 0) := by
  rw [div_eq_inv_mul,mul_assoc]
  apply variation_error F ha (by norm_num)
  intro k
  rw [← div_eq_inv_mul]
  exact average_error_cell F hf ha k

/-- Under a unit-interval density positive almost everywhere, averaging any nondecreasing probability schedule on n+1 equal bins gives mean absolute error at most half the largest bin mass. -/
theorem average_error (hf : F.Positive) (ha : Shape A) (n : ℕ) :
    (∫ t, |A t - embed (average F n A) t| ∂F.μ) ≤ largest F n / 2 :=
  (average_error_variation F hf ha n).trans (mul_le_of_le_one_right
    (div_nonneg (largest_nonneg F n) zero_le_two) (change_le_one ha))

/-- Under any density on the unit interval, left endpoint sampling of a nondecreasing probability schedule has mean absolute error at most the largest bin mass. -/
theorem sample_error (ha : Shape A) (n : ℕ) :
    (∫ t, |A t - embed (fun k : Bin n => A (low k)) t| ∂F.μ) ≤ largest F n := by
  refine (variation_error F ha (a := fun k : Bin n => A (low k)) zero_le_one ?_).trans (by
    rw [one_mul]
    exact mul_le_of_le_one_right (largest_nonneg F n) (change_le_one ha))
  intro k
  rw [one_mul]
  have hi : Integrable A (F.μ.restrict (cell k)) := (ha.integrable F).integrableOn
  have cmp : (∫ t in cell k, |A t - A (low k)| ∂F.μ) ≤
      ∫ _t in cell k, A (high k) - A (low k) ∂F.μ := by
    apply integral_mono_ae (hi.sub (integrable_const _)).abs (integrable_const _)
    filter_upwards [cell_bounds F ha k] with t ht
    rw [Pi.sub_apply,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact sub_le_sub ht.2 le_rfl
  rw [setIntegral_const,smul_eq_mul] at cmp
  exact cmp

/-- For every sequence of nondecreasing probability schedules under the same unit-interval density positive almost everywhere, the mean absolute errors of bin averaging vanish as the grid is refined. -/
theorem average_error_tendsto (hf : F.Positive) {A : ℕ → ℝ → ℝ} (ha : ∀ n, Shape (A n)) :
    Tendsto (fun n => ∫ t, |A n t - embed (average F n (A n)) t| ∂F.μ) atTop (𝓝 0) := by
  have h := (largest_tendsto F).div_const 2
  rw [zero_div] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => average_error F hf (ha n) n)

end
end Vohra.BorderLimit
