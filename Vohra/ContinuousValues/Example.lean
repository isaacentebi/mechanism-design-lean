module

public import Vohra.ContinuousValues.Prices
public import Vohra.IC.ConvexValues

@[expose] public section

/-! A continuous convex example outside the supporting-function hypothesis
of the older proof of Theorem 4.2.12. -/

namespace Vohra.IC.Geometry.SquareRoot
open Set
noncomputable section

def value (x : ℝ) (z : Bool) : ℝ := if z then 1 - √x else 1/2
def assign (x : ℝ) : Bool := if √x ≤ 1/2 then true else false

/-- For types x in [0,1] assigned the higher of 1 − √x and 1/2 with ties favoring the first,
each assigned outcome’s value is convex in type and lower semicontinuous along every segment
starting at a type receiving it. -/
theorem regular : ConvexValues (Icc 0 1) value assign := by
  apply ConvexValues.of_continuous
  · rintro (_ | _)
    · exact convexOn_const (1/2) (convex_Icc _ _)
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb e
    have root : a * √x + b * √y ≤ √(a * x + b * y) := by
      apply Real.le_sqrt_of_sq_le
      calc
        _ ≤ (a * √x + b * √y)^2 + a * b * (√x - √y)^2 :=
          le_add_of_nonneg_right (by positivity)
        _ = (a + b) * (a * (√x)^2 + b * (√y)^2) := by ring
        _ = _ := by rw [Real.sq_sqrt hx.1, Real.sq_sqrt hy.1, e, one_mul]
    simp only [value, ite_true, smul_eq_mul]
    linarith
  · intro s _ t _ z
    cases z <;> simp only [value, line, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

/-- The assigned value one minus the square root on the unit interval has no finite supporting slope at zero. -/
theorem no_slope :
    ¬∃ d : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, x * d ≤ value x (assign 0) - value 0 (assign 0) := by
  rintro ⟨d, hd⟩
  obtain ⟨b, hb⟩ := exists_gt (max 1 (-d))
  obtain ⟨big, lt⟩ := max_lt_iff.mp hb
  have pos : 0 < b := zero_lt_one.trans big
  let r := (b⁻¹)^2
  have rp : 0 < r := by unfold r; positivity
  have hr : r ∈ Icc (0 : ℝ) 1 :=
    ⟨rp.le, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ big.le)⟩
  have low := hd r hr
  have root : √r = b⁻¹ := Real.sqrt_sq (by positivity)
  have pick : assign 0 = true := by norm_num [assign]
  simp only [pick, value, ite_true, Real.sqrt_zero, root] at low
  have small : r * b = b⁻¹ := by unfold r; field_simp
  linarith [mul_lt_mul_of_pos_left lt rp]

/-- For types x in [0,1] assigned the higher of 1 − √x and 1/2 with ties favoring the first,
no family of affine functions supports each assigned outcome’s value from below at its
assigned type. -/
theorem no_minorants : ¬∃ w, Minorants (Icc 0 1) value assign w := by
  rintro ⟨w, hw⟩
  refine no_slope ⟨w 1 0 - w 0 0, fun r hr => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have aff := hw.affine.along h0 h1 hr 0
  simp only [line, smul_eq_mul, mul_zero, mul_one, zero_add] at aff
  linarith [hw.bound 0 h0 r hr]

/-- For one quasilinear agent with private type x in [0,1], choosing the larger of the continuous
convex values 1 − √x and 1/2 with ties going to the first is truthful at zero prices and forces
every truthful price schedule to be constant, even though the chosen value has no finite supporting
slope at zero. -/
theorem example_without_support :
    ConvexValues (Icc 0 1) value assign ∧
    Obeys (Icc 0 1) value assign (fun _ => 0) ∧
    RevenueEquivalent (restricted (Icc 0 1) value assign) ∧
    ¬∃ w, Minorants (Icc 0 1) value assign w := by
  refine ⟨regular, ?_, regular.revenue (convex_Icc _ _), no_minorants⟩
  intro t _ s _
  unfold value assign
  split_ifs <;> simp_all <;> linarith

end
end Vohra.IC.Geometry.SquareRoot
