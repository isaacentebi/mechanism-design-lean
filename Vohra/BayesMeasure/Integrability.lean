module

public import Vohra.BayesMeasure.Interim
public import Mathlib.Probability.Distributions.Geometric

@[expose] public section

/-! The Bochner integral of a nonintegrable function defaults to zero in
Lean. Using bare inequalities between such integrals can mask a profitable
lie even with measurable charges and bounded gross values. -/

namespace Vohra.BayesMeasure.Integrability
open MeasureTheory ProbabilityTheory Network Function
attribute [local instance] Network.complete
noncomputable section

def half : unitInterval := ⟨1/2, by norm_num⟩
abbrev law : Measure ℕ := geometricMeasure half
def value (t r : Bool) (_ : ℕ) : ℝ := if t = r then 0 else 1
def charge (_ : Bool) (n : ℕ) : ℝ := 2 ^ n

private theorem half_ne_zero : half ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  norm_num [half] at this

/-- For the geometric law counting failures before the first success with success probability
one half, the probability of any nonnegative integer n is (1/2) raised to the power n + 1. -/
theorem mass (n : ℕ) : law.real {n} = (1/2 : ℝ) ^ (n + 1) := by
  rw [law, geometricMeasure_real_singleton half_ne_zero, pow_succ]
  norm_num [half]

private theorem not_integrable (r : Bool) : ¬ Integrable (charge r) law := by
  rw [law, integrable_geometricMeasure_iff half_ne_zero]
  have he : (fun n : ℕ => (1 - half : ℝ) ^ n * half * ‖charge r n‖) =
      fun _ => (1/2 : ℝ) := by
    funext n
    change (1 - 1/2 : ℝ) ^ n * (1/2) * ‖(2 : ℝ) ^ n‖ = 1/2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_right_comm, ← mul_pow]
    norm_num
  rw [he, summable_const_iff]
  norm_num

/-- For one risk-neutral quasilinear agent with two types, private gross value 0 for honesty and 1
for lying and opponent state n ≥ 0 of probability (1/2)ⁿ⁺¹, charging 2ⁿ for either report has
infinite mean and makes Lean return zero for every payoff integral, even though lying gains 1 in
every state and a negative cycle rules out integrable truthful charges. -/
theorem counterexample :
    Values law value ∧ Measurable (uncurry charge) ∧ (∀ r, ¬ Integrable (charge r) law) ∧
      (∀ t r, t ≠ r → ∀ n, value t r n - charge r n = value t t n - charge t n + 1) ∧
      (∀ t r, payoff law value charge t r = 0) ∧ ¬ NoNegative (length law value) ∧
      ¬ ∃ P, Bayesian law value P := by
  have hv : Values law value :=
    fun t r => ⟨measurable_const, integrable_const (if t = r then 0 else 1)⟩
  have hc : ¬ NoNegative (length law value) := by
    intro h
    obtain ⟨p,hp⟩ := (interim_iff_cycles hv).mpr h
    have htwo := hp.two_cycle true false
    norm_num [interim, value] at htwo
  refine ⟨hv,measurable_of_countable _,not_integrable,?_,?_,hc,(bayesian_iff hv).not.mpr hc⟩
  · intro t r h n
    simp only [value, charge, h, ite_false, ite_true]
    ring
  intro t r
  apply integral_undef
  intro h
  apply not_integrable r
  simpa only [Pi.sub_def, sub_sub_cancel] using (hv t r).2.sub h

end
end Vohra.BayesMeasure.Integrability
