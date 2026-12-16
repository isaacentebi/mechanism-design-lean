module

public import Vohra.Continuous.Payments

@[expose] public section

/-! Section 6.2.7.  Highest nonnegative virtual value, with equal shares
at ties.  A monotone version may also be specified at null reports. -/

namespace Vohra.Continuous
open MeasureTheory Set Function
open Vohra.Optimal (Rule share winners award offers)
noncomputable section

variable {a b : ℝ} {I : Type} [Fintype I] [DecidableEq I]

theorem share_measurable {α : Type} [MeasurableSpace α] {s : α → I → ℝ}
    (hm : ∀ i, Measurable fun r => s r i) (i : I) :
    Measurable fun r => share (s r) i := by
  have hw (j : I) : MeasurableSet {r | j ∈ winners (s r)} := by
    simp only [Optimal.mem_winners, ofPred_and, ofPred_forall]
    exact (measurableSet_le measurable_const (hm j)).inter
      (MeasurableSet.iInter fun k => measurableSet_le (hm k) (hm j))
  have hc : Measurable (fun r => ((winners (s r)).card : ℝ)) := by
    have he (r : α) : ((winners (s r)).card : ℝ) =
        ∑ j : I, if j ∈ winners (s r) then (1 : ℝ) else 0 := by
      simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [he]
    exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite (hw j) measurable_const measurable_const
  exact Measurable.ite (hw i) (measurable_const.fun_div hc) measurable_const

theorem share_feasible {s : Rule I ℝ} (hm : ∀ i, Measurable fun r => s r i) :
    Feasible a b (fun r => share (s r)) := by
  refine ⟨share_measurable hm, fun r _ => ⟨Optimal.share_nn _, ?_⟩⟩
  exact (Optimal.award_feasible (fun i (_ : Unit) => s r i)).2 (fun _ => ())

def OptimalAuction (F : I → Law a b) (x p : Rule I ℝ) : Prop :=
  Feasible a b x ∧ IntegrablePayments F p ∧ Dominant a b x p ∧ ExPostIR a b x p ∧
  BIC F x p ∧ InterimIR F x p ∧
  ∀ y z, Feasible a b y → IntegrablePayments F z → BIC F y z → InterimIR F y z →
    expected F z ≤ expected F p

variable (F : I → Law a b) {w : I → ℝ → ℝ}

def extend (a b : ℝ) (w : I → ℝ → ℝ) (i : I) (t : ℝ) : ℝ :=
  w i (max a (min b t))

omit [Fintype I] [DecidableEq I] in
theorem extend_eq (w : I → ℝ → ℝ) (i : I) {t : ℝ} (ht : t ∈ Icc a b) :
    extend a b w i t = w i t := by
  rw [extend, min_eq_right ht.2, max_eq_right ht.1]

omit [Fintype I] [DecidableEq I] in
theorem extend_monotone (hab : a ≤ b) (i : I) (hw : MonotoneOn (w i) (Icc a b)) :
    Monotone (extend a b w i) := by
  have mem (t : ℝ) : max a (min b t) ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  intro s t hst
  exact hw (mem s) (mem t) (max_le_max le_rfl (min_le_min le_rfl hst))

omit [DecidableEq I] in
theorem surplus_integrable (hf : ∀ i, (F i).Positive) {x : Rule I ℝ} (hx : Feasible a b x) :
    Integrable (fun r => ∑ i, (F i).virtual (r i) * x r i) (joint F) :=
  integrable_finsetSum _ fun i _ => weighted_integrable F hx i ((F i).virtual_integrable (hf i))

/-- For finitely many independent private values with densities positive almost everywhere on
one compact interval, payoffs of value times winning chance minus payment and nondecreasing
scores equal to virtual values almost surely, a fair draw among bidders tied for the highest
nonnegative score with envelope charges giving the lowest type zero payoff makes truth dominant,
ensures nonnegative payoffs at every profile and maximizes expected revenue among Bayesian
truthful one-item auctions with measurable allocations, nonnegative interim payoffs and payments
integrable jointly and at every fixed bid. -/
theorem myerson_of_version (hf : ∀ i, (F i).Positive)
    (hw : ∀ i, MonotoneOn (w i) (Icc a b)) (he : ∀ i, w i =ᵐ[(F i).μ] (F i).virtual) :
    OptimalAuction F (award (extend a b w)) (charges a (award (extend a b w))) := by
  have hm := fun i => extend_monotone (F i).le i (hw i)
  have hx : Feasible a b (award (extend a b w)) :=
    share_feasible (s := fun r i => extend a b w i (r i))
      (fun i => (hm i).measurable.comp (measurable_pi_apply i))
  have hp := charges_integrable F hx
  have hd : Dominant a b (award (extend a b w)) (charges a (award (extend a b w))) :=
    charges_dominant fun i r _ => (Optimal.award_monotone hm i r).monotoneOn _
  have hr := charges_IR hx
  refine ⟨hx, hp, hd, hr, hd.bic F hx hp, hr.interim F hx hp, ?_⟩
  intro y z hy hz h hIR
  rw [charges_revenue F hf hx hd]
  refine (revenue_bound F hf hy hz h hIR).trans ?_
  apply integral_mono_ae (surplus_integrable F hf hy) (surplus_integrable F hf hx)
  have hs : ∀ᵐ r ∂joint F, ∀ i, w i (r i) = (F i).virtual (r i) :=
    ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := fun j => (F j).μ) (i := i)).eventually (he i)
  filter_upwards [ae_box F, hs] with r hr hs
  have eq : (fun i => extend a b w i (r i)) = fun i => (F i).virtual (r i) :=
    funext fun i => (extend_eq w i (hr i)).trans (hs i)
  dsimp only [award]
  rw [eq]
  exact Optimal.share_best _ (y r) (hy.2 r hr).1 (hy.2 r hr).2

def auction := award (extend a b fun i => (F i).virtual)

/-- For finitely many independent private values with densities positive almost everywhere and
nondecreasing virtual values on one compact interval, with payoffs of value times winning chance
minus payment, a fair draw among bidders tied for the highest nonnegative virtual value with
envelope charges giving the lowest type zero payoff makes truth dominant, ensures nonnegative
payoffs at every profile and maximizes expected revenue among Bayesian truthful one-item
auctions with measurable allocations, nonnegative interim payoffs and payments integrable
jointly and at every fixed bid. -/
theorem myerson_regular (hf : ∀ i, (F i).Positive)
    (hreg : ∀ i, MonotoneOn (F i).virtual (Icc a b)) :
    OptimalAuction F (auction F) (charges a (auction F)) :=
  myerson_of_version F hf hreg (fun _ => Filter.EventuallyEq.rfl)

end
end Vohra.Continuous
