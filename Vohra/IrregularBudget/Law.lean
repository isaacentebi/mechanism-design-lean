module

public import Vohra.BudgetLimit.Score
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! Page 139, equation (6.30). A positive continuous nonincreasing
density whose virtual values decline near one quarter. -/

namespace Vohra.BudgetLimit.Irregular
open MeasureTheory Set intervalIntegral
noncomputable section

def budget : ℝ := 7 / 32

def density (t : ℝ) : ℝ := 1/2 + 16 * max (1/4 - t) 0

theorem density_continuous : Continuous density :=
  continuous_const.add (continuous_const.mul
    ((continuous_const.sub continuous_id).max continuous_const))

theorem density_positive (t : ℝ) : 0 < density t :=
  add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (by norm_num) (le_max_right _ _))

theorem density_antitone : Antitone density := by
  intro s t h
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub_left h _) le_rfl) (by norm_num)) _

private theorem left_integral {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/4)) :
    (∫ x in (0:ℝ)..t, density x) = 9/2 * t - 8 * t^2 := by
  have eq : EqOn density (fun x => 9/2 - 16 * x) (Ioo 0 t) := by
    intro x hx
    rw [density,max_eq_left (sub_nonneg.mpr (hx.2.le.trans ht.2))]
    ring
  rw [integral_congr_Ioo_of_le ht.1 eq]
  have hd (x : ℝ) (_ : x ∈ uIcc (0:ℝ) t) :
      HasDerivAt (fun y : ℝ => 9/2 * y - 8 * y^2) (9/2 - 16 * x) x := by
    convert ((hasDerivAt_id' x).const_mul (9/2)).sub
      (((hasDerivAt_id' x).pow 2).const_mul 8) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  ring

private theorem right_integral {t : ℝ} (ht : 1/4 ≤ t) :
    (∫ x in (0:ℝ)..t, density x) = (1 + t) / 2 := by
  have eq : EqOn density (fun _ => 1/2) (Ioo (1/4) t) := by
    intro x hx
    rw [density,max_eq_right (sub_nonpos.mpr hx.1.le),mul_zero,add_zero]
  rw [← integral_add_adjacent_intervals (density_continuous.intervalIntegrable 0 (1/4))
    (density_continuous.intervalIntegrable (1/4) t),
    left_integral (by norm_num),integral_congr_Ioo_of_le ht eq,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

def law : Law where
  le := zero_le_one
  pdf := density
  nonneg := fun t _ => (density_positive t).le
  total := by rw [right_integral (by norm_num)]; norm_num

theorem positive : law.Positive :=
  Filter.Eventually.of_forall fun t _ => density_positive t

/-- On the unit interval the cumulative distribution for this density is quadratic up to one quarter and affine thereafter. -/
theorem cdf {t : ℝ} (ht : t ∈ unit) :
    law.cdf t = if t ≤ 1/4 then 9/2 * t - 8 * t^2 else (1 + t) / 2 := by
  split
  next h => exact left_integral ⟨ht.1,h⟩
  next h => exact right_integral (le_of_not_ge h)

/-- At types 3/16 and 1/4 the example law gives virtual values −5/48 and −1/2 respectively. -/
theorem virtual_values :
    law.virtual (3/16) = -5/48 ∧ law.virtual (1/4) = -1/2 := by
  constructor
  · rw [Continuous.Law.virtual,cdf (by norm_num [unit])]
    norm_num [law,density,max_def]
  rw [Continuous.Law.virtual,cdf (by norm_num [unit])]
  norm_num [law,density]

/-- On [0,1] the density 1/2 + 16 max(1/4 − t, 0) is strictly positive, continuous and nonincreasing
and integrates to one, yet it gives a lower virtual value at 1/4 than at 3/16. -/
theorem irregular :
    ContinuousOn law.pdf unit ∧ (∀ t ∈ unit, 0 < law.pdf t) ∧ AntitoneOn law.pdf unit ∧
    (∫ t in (0:ℝ)..1, law.pdf t) = 1 ∧ ¬MonotoneOn law.virtual unit ∧ ¬Regular law := by
  have h : ¬MonotoneOn law.virtual unit := by
    intro mono
    have := mono (show (3/16:ℝ) ∈ unit by norm_num [unit])
      (show (1/4:ℝ) ∈ unit by norm_num [unit]) (by norm_num)
    linarith [virtual_values.1,virtual_values.2]
  exact ⟨density_continuous.continuousOn,fun t _ => density_positive t,
    density_antitone.antitoneOn _,law.total,h,fun hr => h hr.regular.monotoneOn⟩

end
end Vohra.BudgetLimit.Irregular
