module

public import Vohra.MeasureFlow.Basic

@[expose] public section

/-! Section 6.2.7, p. 134. Weight each bidder's type law by the requested
interim probability, then express the Border inequalities as measure cuts. -/

namespace Vohra.MeasureFlow
open MeasureTheory Set Vohra.Continuous
noncomputable section

variable {a b : ℝ} {I : Type} (F : I → Law a b) (A : I → ℝ → ℝ)

/-- Weight the bidder's type law by the requested chance of receiving the object. -/
def target (i : I) : Measure ℝ :=
  (F i).μ.withDensity fun t => ENNReal.ofReal (A i t)

variable (hm : ∀ i, Measurable (A i)) (hb : ∀ i t, t ∈ Icc a b → A i t ∈ Icc 0 1)
include hm hb

/-- A measurable target between zero and one on the type interval is integrable
under any probability density on that interval. -/
theorem target_integrable (i : I) : Integrable (A i) (F i).μ := by
  refine .of_bound (hm i).aestronglyMeasurable 1 ?_
  filter_upwards [(F i).ae_mem] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hb i t ht).1]
  exact (hb i t ht).2

/-- For a type density on a compact interval and a measurable interim probability
between zero and one there, the requested allocation defines a finite measure. -/
theorem target_finite (i : I) : IsFiniteMeasure (target F A i) :=
  isFiniteMeasure_withDensity_ofReal (target_integrable F A hm hb i).hasFiniteIntegral

/-- For a type density and a measurable probability on its interval, the target
mass of a measurable set is the integral of the probability over that set. -/
theorem target_real (i : I) {S : Set ℝ} (hs : MeasurableSet S) :
    (target F A i).real S = ∫ t in S, A i t ∂(F i).μ := by
  rw [target, withDensity_real_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_ae ((F i).ae_mem.mono fun t ht => (hb i t ht).1))
    (hm i).aestronglyMeasurable).symm

variable [Fintype I]

/-- For finitely many independent bids with densities on a common compact interval and
measurable target chances in [0,1] there, if the total expected promises on any choice of one
measurable set per bidder are at most one minus the product of the individual miss
probabilities, weighting each bid law by its target gives measures whose combined mass on those
sets never exceeds the probability of at least one match. -/
theorem target_cuts
    (border : ∀ S : I → Set ℝ, (∀ i, MeasurableSet (S i)) →
      (∑ i, ∫ t in S i, A i t ∂(F i).μ) ≤ 1 - ∏ i, (1 - (F i).μ.real (S i))) :
    Cuts (joint F) id (target F A) := by
  intro S hs
  let miss := univ.pi (fun i => (S i)ᶜ)
  have hmiss : MeasurableSet miss := .univ_pi fun i => (hs i).compl
  have hit : {r : I → ℝ | ∃ i, id r i ∈ S i} = missᶜ := by
    ext r
    simp [miss]
  have prod : (joint F).real miss = ∏ i, (1 - (F i).μ.real (S i)) := by
    rw [measureReal_def, joint, Measure.pi_pi, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => probReal_compl_eq_one_sub (hs i)
  rw [hit, probReal_compl_eq_one_sub hmiss, prod]
  exact (Finset.sum_congr rfl fun i _ => target_real F A hm hb i (hs i)).trans_le (border S hs)

end
end Vohra.MeasureFlow
