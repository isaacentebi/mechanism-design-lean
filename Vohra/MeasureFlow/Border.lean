module

public import Vohra.MeasureFlow.Compact
public import Vohra.ExactInterim.All
public import Vohra.ContinuousCuts.All

@[expose] public section

/-! Section 6.2.7. The continuous Border inequalities are sufficient
even when every report, including each endpoint, has to be matched. -/

namespace Vohra.Continuous
open MeasureTheory Set
open Vohra.Optimal (Rule)
noncomputable section

variable {a b : ℝ} {I : Type} [Fintype I] [DecidableEq I]

/-- For one object and finite independent bidders with arbitrary
densities on a common compact interval, measurable target probabilities
are feasible at every report exactly when all bidder-specific measurable
sets pass the Border inequality. -/
theorem border_iff (F : I → Law a b) (A : I → ℝ → ℝ)
    (hm : ∀ i, Measurable (A i)) (hb : ∀ i t, t ∈ Icc a b → A i t ∈ Icc 0 1) :
    (∃ x, Feasible a b x ∧ ∀ i, EqOn (interim F x i) (A i) (Icc a b)) ↔
    ∀ S : I → Set ℝ, (∀ i, MeasurableSet (S i)) →
      (∑ i, ∫ t in S i, A i t ∂(F i).μ) ≤ 1 - ∏ i, (1 - (F i).μ.real (S i)) := by
  constructor
  · rintro ⟨x,hx,he⟩ S hs
    refine le_trans (le_of_eq ?_) (border F hx S hs)
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_restrict_of_ae ?_)
    exact (F i).ae_mem.mono fun _ ht => (he i ht).symm
  intro tests
  let : ∀ i, IsFiniteMeasure (MeasureFlow.target F A i) := MeasureFlow.target_finite F A hm hb
  exact MeasureFlow.exact_of_implements F A hm hb
    ((MeasureFlow.target_cuts F A hm hb tests).implements fun i => measurable_pi_apply i)

/-- With one item, a nonempty finite set of i.i.d. bidders with a density
on a compact interval and a common measurable probability schedule,
anonymous implementation at every report is equivalent to the common-set
inequalities on page 134. -/
theorem border_iid_iff (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (F : Law a b) (A : ℝ → ℝ) (hm : Measurable A) (hb : ∀ t ∈ Icc a b, A t ∈ Icc 0 1) :
    (∃ x : Rule I ℝ, Feasible a b x ∧ Border.Anonymous x ∧
      ∀ i, EqOn (interim (fun _ => F) x i) A (Icc a b)) ↔
      Cuts.Inequalities F (Fintype.card I) A := by
  rw [Cuts.common_sets I F A, ← border_iff (fun _ : I => F) (fun _ => A) (fun _ => hm)
    (fun _ => hb)]
  exact ⟨fun ⟨x,hx,_,he⟩ => ⟨x,hx,he⟩,fun ⟨_,hx,he⟩ => Cuts.anonymous F hx he⟩

/-- For common nondecreasing winning probabilities on a compact type
interval and a nonempty finite set of i.i.d. bidders with any density,
one-item feasibility at every report is equivalent to the upper-tail
bounds alone, and the lottery can be anonymous. -/
theorem border_tails_iff (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (F : Law a b) (A : ℝ → ℝ) (hm : Measurable A) (hb : ∀ t ∈ Icc a b, A t ∈ Icc 0 1)
    (mono : MonotoneOn A (Icc a b)) :
    (∃ x : Rule I ℝ, Feasible a b x ∧ Border.Anonymous x ∧
      ∀ i, EqOn (interim (fun _ => F) x i) A (Icc a b)) ↔
    ∀ s ∈ Icc a b, (Fintype.card I : ℝ) * (∫ t in s..b, F.pdf t * A t) ≤
      1 - F.cdf s ^ Fintype.card I :=
  (border_iid_iff I F A hm hb).trans (Cuts.tails_iff F _ mono)

end
end Vohra.Continuous
