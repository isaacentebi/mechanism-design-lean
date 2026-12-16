module

public import Vohra.BorderLimit.Unrestricted

@[expose] public section

/-! The separation without monotonicity is exact. Use zero if the
total winning mass is small. Otherwise use the constant given by
the slope of the Border quota at probability one half. -/

namespace Vohra.BorderLimit
open MeasureTheory Set
open Vohra.Continuous (Law)
noncomputable section

variable (m : ℕ) [NeZero m]

private def slope (m : ℕ) : ℝ := 2 * (1/2 : ℝ)^m

private theorem slope_bounds : slope m ∈ Icc 0 (1 / (m : ℝ)) := by
  refine ⟨by unfold slope; positivity,?_⟩
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) k
    norm_num at h
    have le : (k : ℝ) + 1 ≤ 2 ^ k := by linarith
    have e : slope (k+1) = 1 / (2 : ℝ)^k := by
      rw [slope,pow_succ,one_div,inv_pow]
      ring
    rw [e,Nat.cast_succ]
    exact one_div_le_one_div_of_le (by positivity) le

private theorem quota_tangent {p : ℝ} (hp : p ≤ 1) :
    quota m p ≤ quota m (1/2) + slope m * (p - 1/2) := by
  have h := mul_le_mul_of_nonneg_right
    (one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 - 2*p by linarith) m)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) m)
  rw [← mul_pow,show (1 + (1 - 2*p)) * (1/2) = 1 - p by ring] at h
  rw [quota,quota,slope,show (1 : ℝ) - 1/2 = 1/2 by norm_num]
  have hm := count_pos m
  field_simp
  linarith

variable (F : Law 0 1)

private theorem constant_mem (n : ℕ) {b : ℝ} (hb : b ∈ Icc 0 (1 / (m : ℝ))) :
    rep F (fun _ => b) ∈ unrestrictedGrid F m n := by
  refine ⟨fun _ => b,⟨fun _ => ⟨hb.1,hb.2.trans (one_div_bounds m).2⟩,fun s => ?_⟩,rfl⟩
  rw [Border.mass,← Finset.sum_mul,← cells_mass,outside_cells,mul_comm (m : ℝ),
    ← le_div_iff₀ (count_pos m)]
  refine (mul_le_mul_of_nonneg_left hb.2 measureReal_nonneg).trans ?_
  rw [← mul_div_assoc,mul_one]
  exact quota_lower m ⟨measureReal_nonneg,measureReal_le_one⟩

private theorem constant_dist {A : ℝ → ℝ} (ha : Measurable A) (hi : Integrable A F.μ)
    (b : ℝ) :
    dist (rep F A) (rep F (fun _ => b)) = b - (∫ t, A t ∂F.μ) +
      2 * ((∫ t in {t | b < A t}, A t ∂F.μ) - F.μ.real {t | b < A t} * b) := by
  let S := {t | b < A t}
  have hs : MeasurableSet S := measurableSet_lt measurable_const ha
  have e (t : ℝ) : |A t - b| = b - A t + 2 * S.indicator (fun t => A t - b) t := by
    by_cases h : b < A t
    · rw [indicator_of_mem (show t ∈ S from h),abs_of_pos (sub_pos.mpr h)]
      ring
    rw [indicator_of_notMem (show t ∉ S from h),abs_of_nonpos (sub_nonpos.mpr (not_lt.mp h))]
    ring
  rw [dist_rep F hi (integrable_const _)]
  simp_rw [e]
  have h1 : Integrable (fun t => b - A t) F.μ := (integrable_const _).sub hi
  have h2 : Integrable (fun t => A t - b) F.μ := hi.sub (integrable_const _)
  rw [integral_add h1 ((h2.indicator hs).const_mul 2),
    integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_indicator hs,integral_sub hi.integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul]

/-- Without monotonicity and with m positive, each feasible measurable schedule for a common unit-interval density lies within L¹ distance (1 − 2⁻ᵐ)/m of a feasible constant schedule on any grid. -/
theorem unrestricted_constant (n : ℕ) (x : Point F) (hx : x ∈ unrestricted F m) :
    ∃ b : ℝ, rep F (fun _ => b) ∈ unrestrictedGrid F m n ∧
      dist x (rep F (fun _ => b)) ≤ quota m (1/2) := by
  obtain ⟨A,⟨ha,hb,hc⟩,rfl⟩ := hx
  have hi := bounded_integrable F ha hb
  rcases le_total (∫ t, A t ∂F.μ) (quota m (1/2)) with h|h
  · refine ⟨0,constant_mem m F n ⟨le_rfl,(one_div_bounds m).1⟩,?_⟩
    rw [dist_rep F hi (integrable_const _)]
    simp only [sub_zero,abs_of_nonneg (hb _).1]
    exact h
  refine ⟨slope m,constant_mem m F n (slope_bounds m),?_⟩
  rw [constant_dist F ha hi]
  let S := {t | slope m < A t}
  have hS : MeasurableSet S := measurableSet_lt measurable_const ha
  have e := (Continuous.Cuts.measure_iff F m A).mp hc S hS
  rw [mul_comm (m : ℝ),← le_div_iff₀ (count_pos m)] at e
  have bound := e.trans (quota_tangent m measureReal_le_one)
  change slope m - _ + 2 * ((∫ t in S, A t ∂F.μ) - F.μ.real S * slope m) ≤ _
  linarith

/-- With m positive and a common unit-interval density positive almost everywhere, omitting monotonicity gives the same positive L¹ Hausdorff distance (1 − 2⁻ᵐ)/m on every grid. -/
theorem unrestricted_hausdorff_exact (hf : F.Positive) (n : ℕ) :
    Metric.hausdorffDist (unrestricted F m) (unrestrictedGrid F m n) = quota m (1/2) := by
  refine le_antisymm ?_ (unrestricted_hausdorff_lower F m hf n)
  have nn := (half_quota_pos m).le
  refine Metric.hausdorffDist_le_of_mem_dist nn ?_
    (fun x hx => ⟨x,unrestrictedGrid_subset F m hf n hx,(dist_self x).trans_le nn⟩)
  intro x hx
  obtain ⟨b,hb,e⟩ := unrestricted_constant m F n x hx
  exact ⟨_,hb,e⟩

end
end Vohra.BorderLimit
