module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Section 6.5.1. A bundle can have arbitrary real coordinates.
Only its projection onto a ray matters to types on that ray. -/

namespace Vohra.Wilson
open Real
noncomputable section

def ray (a x : ℝ) : ℝ × ℝ := (x * cos a, x * sin a)
def gross (t z : ℝ × ℝ) : ℝ := t.1 * z.1 + t.2 * z.2
def project (a : ℝ) (z : ℝ × ℝ) : ℝ := cos a * z.1 + sin a * z.2
def expense (z : ℝ × ℝ) : ℝ := (z.1 ^ 2 + z.2 ^ 2) / 2
def score (v x : ℝ) : ℝ := v * x - x ^ 2 / 2

theorem gross_ray (a r : ℝ) (z : ℝ × ℝ) : gross (ray a r) z = r * project a z := by
  unfold gross ray project
  dsimp
  ring

theorem project_ray (a b x : ℝ) : project a (ray b x) = x * cos (a - b) := by
  rw [cos_sub]
  unfold project ray
  dsimp
  ring

@[simp] theorem project_self (a x : ℝ) : project a (ray a x) = x := by
  simp [project_ray]

theorem project_le (a b : ℝ) {x : ℝ} (hx : 0 ≤ x) : project a (ray b x) ≤ x := by
  rw [project_ray]
  exact mul_le_of_le_one_right hx (cos_le_one _)

@[simp] theorem expense_ray (a x : ℝ) : expense (ray a x) = x ^ 2 / 2 := by
  simp only [expense, ray, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]

theorem expense_gap (a : ℝ) (z : ℝ × ℝ) :
    expense z - (project a z)^2 / 2 =
      expense (z - ray a (project a z)) := by
  unfold expense ray
  simp only [Prod.fst_sub, Prod.snd_sub]
  have h := congrArg (fun c => c * (project a z)^2) (cos_sq_add_sin_sq a)
  unfold project at *
  linarith

theorem expense_nonneg (z : ℝ × ℝ) : 0 ≤ expense z := by
  unfold expense
  positivity

theorem expense_zero {z : ℝ × ℝ} (h : expense z = 0) : z = 0 := by
  unfold expense at h
  ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

/-- At quadratic cost, the positive part of any bundle's projection costs no more on its own ray, with equality only for the original bundle on that ray. -/
theorem projection_cost (a : ℝ) (z : ℝ × ℝ) :
    (max 0 (project a z))^2 / 2 ≤ expense z ∧
    ((max 0 (project a z))^2 / 2 = expense z → z = ray a (max 0 (project a z))) := by
  rcases le_total 0 (project a z) with h | h
  · rw [max_eq_right h]
    constructor
    · exact sub_nonneg.mp ((expense_gap a z).symm ▸ expense_nonneg _)
    · intro he
      apply sub_eq_zero.mp
      apply expense_zero
      rw [← expense_gap, he, sub_self]
  · rw [max_eq_left h]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    refine ⟨expense_nonneg _, fun he => ?_⟩
    simp [expense_zero he.symm, ray]
    rfl

/-- For a real virtual value and nonnegative quantity, profit net of half the squared quantity is greatest exactly at the positive part of the virtual value. -/
theorem score_max (v : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    score v x ≤ score v (max 0 v) ∧ (score v x = score v (max 0 v) → x = max 0 v) := by
  unfold score
  rcases le_total 0 v with hv | hv
  · rw [max_eq_right hv]
    constructor
    · nlinarith [sq_nonneg (x-v)]
    · intro he
      nlinarith [sq_nonneg (x-v)]
  · rw [max_eq_left hv]
    have h := mul_nonpos_of_nonpos_of_nonneg hv hx
    constructor
    · nlinarith
    · intro he
      nlinarith

end
end Vohra.Wilson
