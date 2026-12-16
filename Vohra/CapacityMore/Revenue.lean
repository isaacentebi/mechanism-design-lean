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

/-- For finitely many independent bidders with arbitrary capacity laws on [0, C], jointly
measurable conditional densities of private unit value positive almost everywhere on a common
compact interval for almost every capacity, risk-neutral quasilinear payoffs up to capacity and no
overstating capacity, any auction that is Bayesian truthful for every type with measurable
nonnegative divisible deliveries within supply and reported capacity and payments integrable
overall and at each fixed report earns expected conditional virtual surplus minus the sum of each
bidder’s lowest-value utility averaged over capacities. -/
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

/-- For finitely many independent bidders with arbitrary capacity laws on [0, C], jointly
measurable conditional densities of private unit value positive almost everywhere on a common
compact interval for almost every capacity, risk-neutral quasilinear payoffs up to capacity and no
overstating capacity, Bayesian truthfulness and interim participation at zero for every type bound
expected revenue by expected conditional virtual surplus for measurable nonnegative divisible
deliveries within supply and reported capacity and payments integrable overall and at every fixed
report. -/
theorem revenue_bound (hf : ∀ i, (F i).Positive)
    (hx : Feasible a b C Q x) (hp : IntegrablePayments F p) (h : BIC F x p)
    (hi : InterimIR F x p) : expected F p ≤ surplus F x := by
  rw [revenue_identity F hf hx hp h]
  refine sub_le_self _ (Finset.sum_nonneg fun i _ => integral_nonneg_of_ae ?_)
  filter_upwards [(F i).support] with c hc
  exact hi i (a,c) ⟨left_mem_Icc.mpr (F i).le,hc⟩

end
end Vohra.Capacity.Interval
