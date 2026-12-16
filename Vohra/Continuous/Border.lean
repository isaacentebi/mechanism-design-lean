module

public import Vohra.Continuous.Interim

@[expose] public section

/-! Section 6.2.7, p. 134.  A bidder who receives the object and has type
in its test set witnesses that at least one test set was hit. -/

namespace Vohra.Continuous
open MeasureTheory Set
open Vohra.Optimal (Rule)
noncomputable section

variable {a b : ℝ} {I : Type} [Fintype I] [DecidableEq I] {x : Rule I ℝ}

theorem Law.setIntegral_eq (F : Law a b) {S : Set ℝ} (hs : MeasurableSet S)
    (hsub : S ⊆ Icc a b) (g : ℝ → ℝ) :
    (∫ t in S, g t ∂F.μ) = ∫ t in S, F.pdf t * g t := by
  rw [← integral_indicator hs, F.integral_eq, intervalIntegral.integral_of_le F.le,
    ← integral_Icc_eq_integral_Ioc]
  simp_rw [← Set.indicator_mul_right S F.pdf g]
  rw [setIntegral_indicator hs, inter_eq_right.mpr hsub]

/-- For finitely many independent bids with densities on a common compact interval and a
measurable lottery awarding at most one item, the total expected allocation to bidders whose
bids fall in their respective measurable sets cannot exceed the probability that at least one
bid does. -/
theorem border (F : I → Law a b) (hx : Feasible a b x) (S : I → Set ℝ)
    (hs : ∀ i, MeasurableSet (S i)) :
    (∑ i, ∫ t in S i, interim F x i t ∂(F i).μ) ≤
      1 - ∏ i, (1 - (F i).μ.real (S i)) := by
  let miss := univ.pi (fun i => (S i)ᶜ)
  have hm : MeasurableSet miss := .univ_pi fun i => (hs i).compl
  have he : (joint F).real miss = ∏ i, (1 - (F i).μ.real (S i)) := by
    rw [measureReal_def, joint, Measure.pi_pi, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => probReal_compl_eq_one_sub (hs i)
  let w := fun i => (S i).indicator (1 : ℝ → ℝ)
  have hw (i : I) : Integrable (w i) (F i).μ := (integrable_const (1 : ℝ)).indicator (hs i)
  have eq (i : I) : (∫ t in S i, interim F x i t ∂(F i).μ) =
      ∫ r, w i (r i) * x r i ∂joint F := by
    rw [weighted_eq F hx i (hw i), ← integral_indicator (hs i)]
    simp only [w, ← Set.indicator_mul_left, Pi.one_apply, one_mul]
  simp_rw [eq]
  rw [← integral_finsetSum _ (fun i _ => weighted_integrable F hx i (hw i)), ← he,
    ← probReal_compl_eq_one_sub hm, ← integral_indicator_one hm.compl]
  apply integral_mono_ae (integrable_finsetSum _ fun i _ => weighted_integrable F hx i (hw i))
    ((integrable_const (1 : ℝ)).indicator hm.compl)
  filter_upwards [ae_box F] with r hr
  by_cases h : r ∈ miss
  · have hn := mem_univ_pi.mp h
    rw [indicator_of_notMem (notMem_compl_iff.mpr h)]
    exact le_of_eq (Finset.sum_eq_zero fun i _ => by
      rw [show w i (r i) = 0 from indicator_of_notMem (hn i) _, zero_mul])
  rw [indicator_of_mem (mem_compl h)]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hx.2 r hr).2
  by_cases hi : r i ∈ S i
  · simp [w, hi]
  simpa [w, hi] using (hx.2 r hr).1 i

/-- For finitely many independent bids drawn from one density on a compact interval and a
measurable lottery awarding at most one item with the same interim winning chances for all
bidders, the bidder count times the integral of that chance over any measurable subset of the
interval under the bid law cannot exceed the probability that some bid falls there. -/
theorem border_iid (F : Law a b) (hx : Feasible a b x) {A : ℝ → ℝ}
    (hsym : ∀ i, EqOn (interim (fun _ => F) x i) A (Icc a b))
    {S : Set ℝ} (hs : MeasurableSet S) (hsub : S ⊆ Icc a b) :
    (Fintype.card I : ℝ) * (∫ t in S, F.pdf t * A t) ≤
      1 - (1 - ∫ t in S, F.pdf t) ^ Fintype.card I := by
  have hm := border (fun _ => F) hx (fun _ => S) (fun _ => hs)
  have h1 (i : I) : (∫ t in S, interim (fun _ => F) x i t ∂F.μ) =
      ∫ t in S, F.pdf t * A t := by
    rw [setIntegral_congr_fun hs ((hsym i).mono hsub), F.setIntegral_eq hs hsub]
  have h2 : F.μ.real S = ∫ t in S, F.pdf t := by
    simpa using F.setIntegral_eq hs hsub (fun _ => 1)
  simpa only [h1, h2, Finset.sum_const, nsmul_eq_mul, Finset.prod_const,
    Finset.card_univ] using hm

end
end Vohra.Continuous
