module

public import Vohra.Wilson.ContinuousRay

@[expose] public section

/-! Wilson's continuous allocation. The denominator below agrees with r²
in the served region and makes the coefficient continuous at zero. -/

namespace Vohra.Wilson.Disk
open IC Set MeasureTheory intervalIntegral
noncomputable section

def scale (r : ℝ) := (1 / 2 : ℝ) * (3 - 1 / max (1 / 3) (r ^ 2))
def quantity (r : ℝ) := scale r * r

private theorem denom_pos (r : ℝ) : 0 < max (1 / 3 : ℝ) (r ^ 2) :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem scale_nonneg (r : ℝ) : 0 ≤ scale r := by
  apply mul_nonneg (by norm_num)
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (denom_pos r)]
  linarith [le_max_left (1 / 3 : ℝ) (r ^ 2)]

theorem scale_eq {r : ℝ} (hr : 0 < r) :
    scale r = 1 / 2 * max 0 (3 - 1 / r ^ 2) := by
  unfold scale
  rcases le_total (1 / 3 : ℝ) (r ^ 2) with h | h
  · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr ((div_le_iff₀ (sq_pos_of_pos hr)).mpr
      (by linarith)))]
  · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr ((le_div_iff₀ (sq_pos_of_pos hr)).mpr
      (by linarith)))]
    norm_num

theorem continuous_scale : Continuous scale := by
  unfold scale
  have hn := fun r => (denom_pos r).ne'
  fun_prop

theorem continuous_quantity : Continuous quantity := continuous_scale.mul continuous_id

theorem quantity_nonneg (r : ℝ) (hr : r ∈ radii) : 0 ≤ quantity r :=
  mul_nonneg (scale_nonneg r) hr.1

/-- Wilson’s continuous length never falls as the radius increases on the unit ray. -/
theorem quantity_mono : MonotoneOn quantity radii := by
  have hs : MonotoneOn scale radii := by
    intro r hr s _ hrs
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sub_le_sub le_rfl
    exact div_le_div_of_nonneg_left zero_le_one (denom_pos r)
      (max_le_max le_rfl (pow_le_pow_left₀ hr.1 hrs _))
  exact hs.mul monotoneOn_id (fun _ _ => scale_nonneg _) (fun _ hr => hr.1)

/-- At any positive radius the continuous length is the positive part of the radial virtual value, and at zero both sides evaluate to zero. -/
theorem quantity_eq {r : ℝ} (hr : 0 ≤ r) :
    quantity r = max 0 ((3 * r ^ 2 - 1) / (2 * r)) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [quantity]
  rw [quantity, scale_eq hr, mul_assoc, max_mul_of_nonneg _ _ hr.le,
    mul_max_of_nonneg _ _ (by norm_num), zero_mul, mul_zero]
  congr 1
  field_simp

/-- At any nonnegative radius, Wilson’s length maximizes the radius-weighted virtual profit over nonnegative lengths. -/
theorem virtualNet_max {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    virtualNet r x ≤ virtualNet r (quantity r) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [virtualNet, quantity, mul_zero]
    linarith
  let v := (3 * r ^ 2 - 1) / (2 * r)
  have he (z : ℝ) : virtualNet r z = r * score v z := by
    unfold virtualNet score v
    field_simp
  rw [he, he, quantity_eq hr.le]
  exact mul_le_mul_of_nonneg_left (score_max v hx).1 hr.le

/-- Among all nonnegative nondecreasing lengths on the unit ray, Wilson's formula with the zero-bottom-rent envelope maximizes profit weighted by radius. -/
theorem scalar_optimum {y : ℝ → ℝ} (hm : MonotoneOn y radii) (hy0 : ∀ r ∈ radii, 0 ≤ y r) :
    (∫ r in (0 : ℝ)..1, weighted y r) ≤ ∫ r in (0 : ℝ)..1, weighted quantity r := by
  obtain ⟨_,hi,he⟩ := virtual_identity hm hy0
  obtain ⟨_,hq,heq⟩ := virtual_identity quantity_mono quantity_nonneg
  rw [he,heq]
  exact integral_mono_on zero_le_one hi hq fun r hr => virtualNet_max hr.1 (hy0 r hr)

/-- On each fixed ray the continuous Wilson schedule bounds profit even against signed two-good bundles with integrable radial profit, provided same-ray comparisons and voluntary participation hold. -/
theorem ray_optimum (a : ℝ) {z : ℝ → ℝ × ℝ} {p : ℝ → ℝ}
    (h : HonestOn radii (project a ∘ z) p)
    (hu : ∀ r ∈ radii, 0 ≤ r * project a (z r) - p r)
    (hint : IntervalIntegrable (fun r => r * (p r - expense (z r))) volume 0 1) :
    (∫ r in (0 : ℝ)..1, r * (p r - expense (z r))) ≤
      ∫ r in (0 : ℝ)..1, weighted quantity r := by
  let y (r : ℝ) := max 0 (project a (z r))
  have hm : MonotoneOn y radii := monotoneOn_const.max h.monotone
  have hy0 : ∀ r ∈ radii, 0 ≤ y r := fun _ _ => le_max_left _ _
  apply le_trans _ (scalar_optimum hm hy0)
  apply integral_mono_on zero_le_one hint (virtual_identity hm hy0).1
  intro r hr
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (signed_envelope h hu hr) (projection_cost a (z r)).1) hr.1

end
end Vohra.Wilson.Disk
