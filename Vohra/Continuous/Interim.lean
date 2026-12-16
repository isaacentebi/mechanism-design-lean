module

public import Vohra.Continuous.Product
public import Vohra.Optimal.Winner

@[expose] public section

/-! Section 6.2.7.  Rules take real profiles, but participation, feasibility
and incentives are tested on the stated closed interval, including endpoints. -/

namespace Vohra.Continuous
open MeasureTheory Set Function IC
open Vohra.Optimal (Rule offers)
noncomputable section

variable {a b : ℝ} {I : Type} [Fintype I] {x p : Rule I ℝ}

def Feasible (a b : ℝ) (x : Rule I ℝ) : Prop :=
  (∀ i, Measurable (fun r => x r i)) ∧
  ∀ r, InBox a b r → (∀ i, 0 ≤ x r i) ∧ ∑ i, x r i ≤ 1

theorem Feasible.norm_le (h : Feasible a b x) {r : I → ℝ} (hr : InBox a b r) (i : I) :
    ‖x r i‖ ≤ 1 := by
  obtain ⟨hn,hs⟩ := h.2 r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (hn i)]
  exact (Finset.single_le_sum (f := x r) (fun j _ => hn j) (Finset.mem_univ i)).trans hs

variable (F : I → Law a b)

def expected (p : Rule I ℝ) := ∫ r, ∑ i, p r i ∂joint F

def surplus (x : Rule I ℝ) := ∫ r, ∑ i, (F i).virtual (r i) * x r i ∂joint F

theorem Feasible.integrable (hx : Feasible a b x) (i : I) :
    Integrable (fun r => x r i) (joint F) :=
  .of_bound (hx.1 i).aestronglyMeasurable 1 ((ae_box F).mono fun _ hr => hx.norm_le hr i)

theorem weighted_integrable (hx : Feasible a b x) (i : I) {w : ℝ → ℝ}
    (hw : Integrable w (F i).μ) :
    Integrable (fun r => w (r i) * x r i) (joint F) := by
  have hi := (measurePreserving_eval (fun j => (F j).μ) i).integrable_comp_of_integrable hw
  exact hi.mul_bdd (hx.1 i).aestronglyMeasurable ((ae_box F).mono fun _ hr => hx.norm_le hr i)

variable [DecidableEq I]

def interim (x : Rule I ℝ) (i : I) (t : ℝ) : ℝ :=
  ∫ r, offers x i r t ∂joint F

/-- Each charge has an expectation both ex ante and at every allowed report. -/
def IntegrablePayments (p : Rule I ℝ) : Prop :=
  (∀ i, Integrable (fun r => p r i) (joint F)) ∧
  ∀ i t, t ∈ Icc a b → Integrable (fun r => offers p i r t) (joint F)

def BIC (x p : Rule I ℝ) : Prop :=
  ∀ i, HonestOn (Icc a b) (interim F x i) (interim F p i)

def InterimIR (x p : Rule I ℝ) : Prop :=
  ∀ i t, t ∈ Icc a b → 0 ≤ t * interim F x i t - interim F p i t

def Dominant (a b : ℝ) (x p : Rule I ℝ) : Prop :=
  ∀ i r, InBox a b r → HonestOn (Icc a b) (offers x i r) (offers p i r)

def ExPostIR (a b : ℝ) (x p : Rule I ℝ) : Prop :=
  ∀ i r, InBox a b r → ∀ t ∈ Icc a b, 0 ≤ t * offers x i r t - offers p i r t

omit [Fintype I] in
theorem measurable_offer (i : I) (t : ℝ) : Measurable fun r : I → ℝ => update r i t :=
  (measurable_replace i).comp (measurable_const.prodMk measurable_id)

theorem Feasible.offers_integrable (h : Feasible a b x) (i : I) {t : ℝ} (ht : t ∈ Icc a b) :
    Integrable (fun r => offers x i r t) (joint F) :=
  .of_bound ((h.1 i).comp (measurable_offer i t)).aestronglyMeasurable 1
    ((ae_box F).mono fun _ hr => h.norm_le (hr.update i ht) i)

theorem payoff (hx : Feasible a b x) (hp : IntegrablePayments F p)
    (i : I) (t : ℝ) {s : ℝ} (hs : s ∈ Icc a b) :
    (∫ r, t * offers x i r s - offers p i r s ∂joint F) =
    t * interim F x i s - interim F p i s := by
  rw [integral_sub ((hx.offers_integrable F i hs).const_mul t) (hp.2 i s hs),
    integral_const_mul]
  rfl

/-- For independent linear private values, a measurable feasible allocation and integrable charges at every report, interim truthfulness means exactly that each type maximizes its expected payoff by telling the truth. -/
theorem bic_iff (hx : Feasible a b x) (hp : IntegrablePayments F p) :
    BIC F x p ↔ ∀ i t, t ∈ Icc a b → ∀ s ∈ Icc a b,
      (∫ r, t * offers x i r s - offers p i r s ∂joint F) ≤
      ∫ r, t * offers x i r t - offers p i r t ∂joint F := by
  apply forall_congr' ; intro i
  apply forall_congr' ; intro t
  apply forall_congr' ; intro ht
  apply forall_congr' ; intro s
  apply forall_congr' ; intro hs
  rw [payoff F hx hp i t hs, payoff F hx hp i t ht]

theorem Dominant.bic (hd : Dominant a b x p) (hx : Feasible a b x)
    (hp : IntegrablePayments F p) : BIC F x p := by
  rw [bic_iff F hx hp]
  intro i t ht s hs
  apply integral_mono_ae (((hx.offers_integrable F i hs).const_mul t).sub (hp.2 i s hs))
    (((hx.offers_integrable F i ht).const_mul t).sub (hp.2 i t ht))
  exact (ae_box F).mono fun r hr => hd i r hr t ht s hs

theorem ExPostIR.interim (hr : ExPostIR a b x p) (hx : Feasible a b x)
    (hp : IntegrablePayments F p) : InterimIR F x p := by
  intro i t ht
  rw [← payoff F hx hp i t ht]
  exact integral_nonneg_of_ae ((ae_box F).mono fun r h => hr i r h t ht)

theorem weighted_eq (hx : Feasible a b x) (i : I) {w : ℝ → ℝ}
    (hw : Integrable w (F i).μ) :
    (∫ r, w (r i) * x r i ∂joint F) = ∫ t, w t * interim F x i t ∂(F i).μ := by
  rw [resample F i (weighted_integrable F hx i hw)]
  simp only [update_self, integral_const_mul]
  rfl

/-- For finitely many risk-neutral bidders with quasilinear payoffs and independent linear
private values with densities positive almost everywhere on a common compact interval, a
Bayesian truthful auction with a measurable allocation of at most one item and payments
integrable jointly and at each own report earns expected virtual surplus minus the sum of the
bidders’ expected payoffs at their lowest types. -/
theorem revenue_identity (hf : ∀ i, (F i).Positive) (hx : Feasible a b x)
    (hp : IntegrablePayments F p) (h : BIC F x p) :
    expected F p = surplus F x - ∑ i, (a * interim F x i a - interim F p i a) := by
  unfold expected surplus
  rw [integral_finsetSum _ (fun i _ => hp.1 i),
    integral_finsetSum _ (fun i _ => weighted_integrable F hx i ((F i).virtual_integrable (hf i))),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [resample F i (hp.1 i), weighted_eq F hx i ((F i).virtual_integrable (hf i))]
  exact (F i).revenue_eq (hf i) (h i)

/-- For finitely many risk-neutral bidders with quasilinear payoffs and independent linear
private values with densities positive almost everywhere on a common compact interval, expected
virtual surplus bounds revenue from above if the auction assigns at most one item measurably,
payments are integrable jointly and at each own report, and truthful bidding maximizes each
type’s expected payoff and gives at least zero. -/
theorem revenue_bound (hf : ∀ i, (F i).Positive) (hx : Feasible a b x)
    (hp : IntegrablePayments F p) (h : BIC F x p) (hr : InterimIR F x p) :
    expected F p ≤ surplus F x := by
  rw [revenue_identity F hf hx hp h]
  exact sub_le_self _ (Finset.sum_nonneg fun i _ => hr i a (left_mem_Icc.mpr (F i).le))

end
end Vohra.Continuous
