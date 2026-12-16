module

public import Vohra.ContinuousIron.Allocation

@[expose] public section

namespace Vohra.ContinuousIron
open MeasureTheory Set Function Vohra.Continuous
open Vohra.Optimal (Rule offers)
noncomputable section

variable {a b : ℝ} {I : Type} [Fintype I] [DecidableEq I]
    (F : I → Law a b) {w : I → ℝ → ℝ} {x p : Rule I ℝ}

theorem interim_mem (hx : Feasible a b x) (i : I) {t : ℝ} (ht : t ∈ Icc a b) :
    interim F x i t ∈ Icc 0 1 := by
  constructor
  · exact integral_nonneg_of_ae ((ae_box F).mono fun _ hr => (hx.2 _ (hr.update i ht)).1 i)
  have he := integral_mono_ae (hx.offers_integrable F i ht) (integrable_const (1:ℝ))
    ((ae_box F).mono fun r hr => (le_abs_self _).trans
      ((Real.norm_eq_abs _).ge.trans (hx.norm_le (hr.update i ht) i)))
  simpa [interim] using he

/-- Under independent interval laws, every bidder in a feasible Bayesian
truthful one-item auction has nonnegative monotone interim probabilities
that extend by constants to a bounded monotone function on the real line. -/
theorem extend_score (hx : Feasible a b x) (hc : BIC F x p) (i : I) :
    Score (extend a b (interim F x) i) := by
  have bound (t : ℝ) : extend a b (interim F x) i t ∈ Icc 0 1 :=
    interim_mem F hx i ⟨le_max_left _ _,max_le (F i).le (min_le_left _ _)⟩
  exact ⟨extend_monotone (F i).le i (hc i).monotone, fun t => (bound t).1,
    1, fun t => (bound t).2⟩

/-- The auction with nondecreasing scores and equal positive ties gives
bounded nonnegative nondecreasing interim chances even on the extended
report line, regardless of the opponents' densities. -/
theorem sale_interim_score (hw : ∀ i, Score (w i)) (i : I) :
    Score (interim F (sale w) i) := by
  have h := Optimal.award_feasible (fun i => positive ∘ w i)
  have nn (t : ℝ) (r : I → ℝ) : 0 ≤ offers (sale w) i r t := h.1 _ _
  have bound (t : ℝ) (r : I → ℝ) : offers (sale w) i r t ≤ 1 :=
    (Finset.single_le_sum (f := sale w (update r i t)) (fun j _ => h.1 _ j)
      (Finset.mem_univ i)).trans (h.2 _)
  have hi (t : ℝ) : Integrable (fun r => offers (sale w) i r t) (joint F) := by
    have hm := (sale_feasible (a := a) (b := b) hw).1 i
    refine .of_bound (hm.comp (measurable_offer i t)).aestronglyMeasurable 1 ?_
    filter_upwards with r
    change ‖offers (sale w) i r t‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (nn t r)]
    exact bound t r
  refine ⟨fun s t hst => integral_mono (hi s) (hi t) (fun r => sale_mono hw i r hst),
    fun t => integral_nonneg (nn t),1,fun t => ?_⟩
  simpa [interim] using integral_mono (hi t) (integrable_const (1:ℝ)) (bound t)

end
end Vohra.ContinuousIron
