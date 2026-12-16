module

public import Vohra.BorderLimit.Common
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-! Compare schedules in the space of integrable functions modulo
equality almost everywhere under the bidder's law. The definition of
`rep` outside the integrable functions is immaterial. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Function Filter Vohra.Continuous.Grid
open Vohra.Continuous (Law)
open scoped Topology
noncomputable section

variable {n : ℕ} (F : Law 0 1) {A B : ℝ → ℝ}

abbrev Point := Lp ℝ 1 F.μ

def rep (A : ℝ → ℝ) : Point F := by
  classical
  exact if h : Integrable A F.μ then h.toL1 A else 0

theorem rep_ae (hi : Integrable A F.μ) : (rep F A : ℝ → ℝ) =ᵐ[F.μ] A := by
  rw [rep,dite_eq_left hi]
  exact hi.coeFn_toL1

theorem rep_congr (hi : Integrable A F.μ) (e : A =ᵐ[F.μ] B) :
    rep F A = rep F B :=
  Lp.ext (((rep_ae F hi).trans e).trans (rep_ae F (hi.congr e)).symm)

theorem dist_rep (hi : Integrable A F.μ) (hj : Integrable B F.μ) :
    dist (rep F A) (rep F B) = ∫ t, |A t - B t| ∂F.μ := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [rep_ae F hi,rep_ae F hj] with t ht hu
  rw [ht,hu,Real.dist_eq]

/-- Under any unit-interval density, the L¹ distance of two step embeddings is the mass-weighted sum of their absolute coordinate differences. -/
theorem dist_embed (a b : Bin n → ℝ) :
    dist (rep F (embed a)) (rep F (embed b)) = ∑ k, mass F n k * |a k - b k| := by
  rw [dist_rep F (integrable_embed F a) (integrable_embed F b),
    split_error F (integrable_embed F a)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : EqOn (fun t => |embed a t - b k|) (fun _ => |a k - b k|) (cell k) := by
    intro t ht
    simp only [embed_on a ht]
  rw [setIntegral_congr_fun (cell_measurable k) e,setIntegral_const,smul_eq_mul]
  rfl

/-- Under a unit-interval density positive almost everywhere, distinct finite schedules remain distinct even after embedding in L¹. -/
theorem embed_injective (hf : F.Positive) (n : ℕ) :
    Injective (fun a : Bin n → ℝ => rep F (embed a)) := by
  intro a b h
  have he := dist_embed F a b
  rw [show rep F (embed a) = rep F (embed b) from h,dist_self] at he
  have nn (k : Bin n) (_ : k ∈ Finset.univ) : 0 ≤ mass F n k * |a k - b k| :=
    mul_nonneg measureReal_nonneg (abs_nonneg _)
  funext k
  have hk := (Finset.sum_eq_zero_iff_of_nonneg nn).mp he.symm k (Finset.mem_univ _)
  rw [mul_eq_zero,or_iff_right (mass_positive F hf k).ne',abs_eq_zero,sub_eq_zero] at hk
  exact hk

theorem embed_continuous (n : ℕ) :
    Continuous (fun a : Bin n → ℝ => rep F (embed a)) := by
  refine Metric.continuous_iff.mpr fun a ε hε => ⟨ε,hε,fun b hb => lt_of_le_of_lt ?_ hb⟩
  rw [dist_embed]
  calc
    _ ≤ ∑ k, mass F n k * dist b a := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      rw [← Real.dist_eq]
      exact (dist_pi_le_iff dist_nonneg).mp (le_refl (dist b a)) k
    _ = _ := by rw [← Finset.sum_mul,mass_total,one_mul]

/-- For nondecreasing interim probabilities under a positive unit-interval density, the L¹ distance to their bin averages is at most half the largest bin mass. -/
theorem dist_average (hf : F.Positive) (ha : Shape A) (n : ℕ) :
    dist (rep F A) (rep F (embed (average F n A))) ≤ largest F n / 2 := by
  rw [dist_rep F (ha.integrable F) (integrable_embed F _)]
  exact average_error F hf ha n

/-- For a unit-interval density positive almost everywhere, bin averaging and step embedding cannot increase the L¹ distance between any two integrable functions. -/
theorem averaging_contraction (hf : F.Positive) (hi : Integrable A F.μ)
    (hj : Integrable B F.μ) (n : ℕ) :
    dist (rep F (embed (average F n A))) (rep F (embed (average F n B))) ≤
      dist (rep F A) (rep F B) := by
  rw [dist_embed,dist_rep F hi hj,
    split_integral F (A := fun t => |A t - B t|) (hi.sub hj).abs n]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← abs_of_nonneg (mass_positive F hf k).le,← abs_mul,mul_sub,
    average_mul F hf,average_mul F hf,← integral_sub hi.integrableOn hj.integrableOn]
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ := F.μ.restrict (cell k)) (fun t => A t - B t)

end
end Vohra.BorderLimit
