module

public import Vohra.Border.Independent
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-! Theorem 6.2.5. AM-GM converts a common-set bound to the bound
for an arbitrary collection of bidder-specific subsets. -/

namespace Vohra.Border
open Finset Optimal
noncomputable section

variable {I T : Type} [Fintype I] [Nonempty I] [Fintype T]

private theorem mean_bound (x : I → ℝ) (nn : ∀ i, 0 ≤ x i) :
    (Fintype.card I : ℝ) * ∏ i, x i ≤ ∑ i, (x i) ^ Fintype.card I := by
  let n := Fintype.card I
  have pos : 0 < (n : ℝ) := by exact_mod_cast Fintype.card_pos
  have sum : ∑ _ : I, (n : ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, card_univ]
    exact mul_inv_cancel₀ pos.ne'
  have cmp := Real.geom_mean_le_arith_mean_weighted univ (fun _ : I => (n : ℝ)⁻¹)
    (fun i => (x i)^n) (fun _ _ => (inv_pos.mpr pos).le) sum (fun i _ => pow_nonneg (nn i) _)
  have e (i : I) := Real.pow_rpow_inv_natCast (nn i) (show n ≠ 0 from Fintype.card_ne_zero)
  simp only [e, ← mul_sum] at cmp
  exact (le_inv_mul_iff₀ pos).mp cmp

def Common (F : Prior I T) (f : T → ℝ) := ∀ i, F.mass i = f

def Inequalities [DecidableEq T] (n : ℕ) (f a : T → ℝ) :=
  ∀ s : Finset T, (n : ℝ) * mass f a s ≤ 1 - (outside f s) ^ n

variable {F : Prior I T} {f a : T → ℝ}

omit [Fintype I] in
theorem Common.positive (h : Common F f) (t : T) : 0 < f t := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [← h i]
  exact F.pos _ _

omit [Fintype I] in
theorem Common.normalized (h : Common F f) : ∑ t, f t = 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [← h i]
  exact F.total _

variable [DecidableEq T]

/-- For n ≥ 1 independent bidders with the same positive finite type distribution and interim
schedule, the Border tests for bidder-specific sets are equivalent to testing every common set. -/
theorem common_sets (h : Common F f) :
    IndependentCuts F (fun _ => a) ↔ Inequalities (Fintype.card I) f a := by
  constructor
  · intro test s
    have same := show ∀ i, F.mass i = f from h
    simpa [same] using test (fun _ => s)
  · intro test s
    have pos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    have cmp := sum_le_sum (s := univ) (fun i _ => test (s i))
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at cmp
    have mean := mean_bound (fun i => outside f (s i))
      (fun _ => sum_nonneg fun t _ => (h.positive t).le)
    have same := show ∀ i, F.mass i = f from h
    simp only [same]
    apply (mul_le_mul_iff_right₀ pos).mp
    linarith

variable [DecidableEq I]

/-- For n ≥ 1 bidders drawing independently from one finite type distribution with positive
probabilities, a one-object lottery with optional withholding can deliver common interim chances
exactly when they are nonnegative and, for every type set, the total promised across bidders
weighted by type probabilities never exceeds the probability that someone draws a type in that set
(Border’s theorem, 6.2.5). -/
theorem border (h : Common F f) :
    Reduced F (fun _ => a) ↔ (∀ t, 0 ≤ a t) ∧ Inequalities (Fintype.card I) f a := by
  rw [independent_iff, common_sets h]
  simp

end
end Vohra.Border
