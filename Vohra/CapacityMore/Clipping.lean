module

public import Vohra.CapacityMore.Continuous

@[expose] public section

/-! Continuous counterpart of the no-loss truncation on page 150.
Only nonnegative marginal values are needed for the comparison with
rules that assign quantities beyond reported capacity. -/

namespace Vohra.Capacity.Interval
open MeasureTheory Set Function
open Optimal (Rule offers)
noncomputable section

variable {a b C Q : ℝ} {I : Type} [Fintype I] [DecidableEq I]
  {F : I → Law a b C} {x p y z : Rule I Report}

def WithinSupply (a b C Q : ℝ) (x : Rule I Report) :=
  (∀ i, Measurable fun r => x r i) ∧
  ∀ r, InBox a b C r → (∀ i, 0 ≤ x r i) ∧ ∑ i, x r i ≤ Q

def clip (y : Rule I Report) : Rule I Report := fun r i => min (y r i) (r i).2

omit [DecidableEq I] in
theorem clip_feasible (h : WithinSupply a b C Q y) : Feasible a b C Q (clip y) := by
  refine ⟨fun i => (h.1 i).min (measurable_snd.comp (measurable_pi_apply i)),?_⟩
  intro r hr
  exact ⟨fun i => ⟨le_min ((h.2 r hr).1 i) (hr i).2.1, min_le_right _ _⟩,
    (Finset.sum_le_sum (fun _ _ => min_le_left _ _)).trans (h.2 r hr).2⟩

omit [DecidableEq I] in
theorem Feasible.within (h : Feasible a b C Q y) : WithinSupply a b C Q y :=
  ⟨h.1,fun r hr => ⟨fun i => ((h.2 r hr).1 i).1,(h.2 r hr).2⟩⟩

private theorem capped_integrable (h : WithinSupply a b C Q y) (hz : IntegrablePayments F z)
    (i : I) {t s : Report} (ht : t ∈ domain a b C) (hs : s ∈ domain a b C) :
    Integrable (fun r => t.1 * min (offers y i r s) t.2 - offers z i r s) (joint F) := by
  have hc : Integrable (fun r => min (offers y i r s) t.2) (joint F) := by
    refine Integrable.of_bound (((h.1 i).comp (measurable_offer i s)).min
      measurable_const).aestronglyMeasurable t.2 ?_
    filter_upwards [ae_box F] with r hr
    rw [offers,Real.norm_eq_abs,abs_of_nonneg (le_min ((h.2 _ (hr.update i hs)).1 i) ht.2.1)]
    exact min_le_right _ _
  exact (hc.const_mul _).sub (hz.2 i s hs)

theorem clip_true (F : I → Law a b C) (y z : Rule I Report) (i : I) (t : Report) :
    payoff F (clip y) z i t t = payoff F y z i t t := by
  simp only [payoff,offers,clip,update_self,min_assoc,min_self]

theorem clip_lie (ha : 0 ≤ a) (hy : WithinSupply a b C Q y) (hz : IntegrablePayments F z)
    (i : I) {t s : Report} (ht : t ∈ domain a b C) (hs : s ∈ domain a b C) :
    payoff F (clip y) z i t s ≤ payoff F y z i t s := by
  apply integral_mono (capped_integrable (clip_feasible hy).within hz i ht hs)
    (capped_integrable hy hz i ht hs)
  intro r
  exact sub_le_sub (mul_le_mul_of_nonneg_left (min_le_min (min_le_left _ _) le_rfl)
    (ha.trans ht.1.1)) le_rfl

/-- With nonnegative values the continuous optimum also beats any measurable, supply-feasible Bayesian truthful and voluntary rule delivering excess units, when actual value is capped at true capacity and payments are integrable. -/
theorem Optimum.with_excess (h : Optimum F Q x p) (ha : 0 ≤ a)
    (hy : WithinSupply a b C Q y) (hz : IntegrablePayments F z)
    (ht : ∀ i t, t ∈ domain a b C → ∀ s, s ∈ domain a b C → s.2 ≤ t.2 →
      payoff F y z i t s ≤ payoff F y z i t t)
    (hi : ∀ i t, t ∈ domain a b C → 0 ≤ payoff F y z i t t) :
    expected F z ≤ expected F p := by
  have hf := clip_feasible hy
  apply h.best (clip y) z hf hz
  · rw [bic_iff F hf hz]
    intro i t et s es e
    rw [clip_true]
    exact (clip_lie ha hy hz i et es).trans (ht i t et s es e)
  intro i t e
  rw [← payoff_eq F hf hz i t t e le_rfl,clip_true]
  exact hi i t e

end
end Vohra.Capacity.Interval
