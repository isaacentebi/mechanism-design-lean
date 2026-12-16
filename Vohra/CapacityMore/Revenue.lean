module

public import Vohra.CapacityMore.Interim

@[expose] public section

/-! Conditional virtual surplus bounds receipts even when competitors
have no monotonicity in reported capacity. -/

namespace Vohra.Capacity.Interval
open MeasureTheory Set Function
open Optimal (Rule offers)
noncomputable section

variable {a b C Q : ℝ} {I : Type} [Fintype I] [DecidableEq I]
  {x p : Rule I Report} (F : I → Law a b C)

theorem weighted_eq (hx : Feasible a b C Q x) (i : I) :
    Integrable (fun t => (F i).score t * interim F x i t) (F i).μ ∧
    (∫ r, (F i).score (r i) * x r i ∂joint F) =
      ∫ t, (F i).score t * interim F x i t ∂(F i).μ := by
  have he := resample F i (weighted_integrable F hx i)
  simp only [update_self, integral_const_mul] at he
  exact he

/-- For independent continuous value-capacity pairs with positive conditional densities almost everywhere, feasible measurable quantities and integrable charges, every Bayesian truthful auction earns expected conditional virtual surplus minus the sum of expected bottom rents. -/
theorem revenue_identity (hf : ∀ i, (F i).Positive)
    (hx : Feasible a b C Q x) (hp : IntegrablePayments F p) (h : BIC F x p) :
    expected F p = surplus F x -
      ∑ i, ∫ c, bottom a (interim F x i) (interim F p i) c ∂(F i).capacity := by
  unfold expected surplus
  rw [integral_finsetSum _ (fun i _ => hp.1 i),
    integral_finsetSum _ (fun i _ => weighted_integrable F hx i), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨ip,ep⟩ := resample F i (hp.1 i)
  obtain ⟨iq,eq⟩ := weighted_eq F hx i
  rw [ep,eq]
  exact (F i).revenue_eq (hf i) (h i) ip iq

/-- Under the same independent laws, interim participation at zero bounds revenue by conditional virtual surplus, without any restriction on competitors' capacity monotonicity. -/
theorem revenue_bound (hf : ∀ i, (F i).Positive)
    (hx : Feasible a b C Q x) (hp : IntegrablePayments F p) (h : BIC F x p)
    (hi : InterimIR F x p) : expected F p ≤ surplus F x := by
  rw [revenue_identity F hf hx hp h]
  refine sub_le_self _ (Finset.sum_nonneg fun i _ => integral_nonneg_of_ae ?_)
  filter_upwards [(F i).support] with c hc
  exact hi i (a,c) ⟨left_mem_Icc.mpr (F i).le,hc⟩

end
end Vohra.Capacity.Interval
