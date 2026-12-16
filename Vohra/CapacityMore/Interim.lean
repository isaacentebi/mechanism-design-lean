module

public import Vohra.CapacityMore.Menu
public import Vohra.CapacityMore.Product

@[expose] public section

/-! Page 158. Incentives concern all allowed reports, including points
of zero probability. Capacity may be understated but never overstated. -/

namespace Vohra.Capacity.Interval
open MeasureTheory Set Function
open Optimal (Rule offers)
noncomputable section

variable {a b C Q : ℝ} {I : Type} [Fintype I] {x p : Rule I Report}

def Feasible (a b C Q : ℝ) (x : Rule I Report) :=
  (∀ i, Measurable fun r => x r i) ∧
  ∀ r, InBox a b C r → (∀ i, 0 ≤ x r i ∧ x r i ≤ (r i).2) ∧ ∑ i, x r i ≤ Q

theorem Feasible.norm_le (h : Feasible a b C Q x) {r : I → Report} (hr : InBox a b C r)
    (i : I) : ‖x r i‖ ≤ C := by
  obtain ⟨hl,hu⟩ := (h.2 r hr).1 i
  rw [Real.norm_eq_abs,abs_of_nonneg hl]
  exact hu.trans (hr i).2.2

variable (F : I → Law a b C)

def expected (p : Rule I Report) := ∫ r, ∑ i, p r i ∂joint F

def surplus (x : Rule I Report) := ∫ r, ∑ i, (F i).score (r i) * x r i ∂joint F

theorem weighted_integrable (hx : Feasible a b C Q x) (i : I) :
    Integrable (fun r => (F i).score (r i) * x r i) (joint F) := by
  have hi := (measurePreserving_eval (fun j => (F j).μ) i).integrable_comp_of_integrable
    (F i).score_integrable
  exact hi.mul_bdd (hx.1 i).aestronglyMeasurable ((ae_box F).mono fun _ e => hx.norm_le e i)

variable [DecidableEq I]

def interim (x : Rule I Report) (i : I) (t : Report) :=
  ∫ r, offers x i r t ∂joint F

def IntegrablePayments (p : Rule I Report) :=
  (∀ i, Integrable (fun r => p r i) (joint F)) ∧
  ∀ i t, t ∈ domain a b C → Integrable (fun r => offers p i r t) (joint F)

def BIC (x p : Rule I Report) :=
  ∀ i, Honest a b C (interim F x i) (interim F p i)

def InterimIR (x p : Rule I Report) :=
  ∀ i, Voluntary a b C (interim F x i) (interim F p i)

def Dominant (a b C : ℝ) (x p : Rule I Report) :=
  ∀ i r, InBox a b C r → Honest a b C (offers x i r) (offers p i r)

def ExPostIR (a b C : ℝ) (x p : Rule I Report) :=
  ∀ i r, InBox a b C r → Voluntary a b C (offers x i r) (offers p i r)

def payoff (x p : Rule I Report) (i : I) (t s : Report) :=
  ∫ r, t.1 * min (offers x i r s) t.2 - offers p i r s ∂joint F

theorem Feasible.offers_integrable (hx : Feasible a b C Q x) (i : I) {t : Report}
    (ht : t ∈ domain a b C) : Integrable (fun r => offers x i r t) (joint F) :=
  .of_bound ((hx.1 i).comp (measurable_offer i t)).aestronglyMeasurable C
    ((ae_box F).mono fun _ hr => hx.norm_le (hr.update i ht) i)

/-- Under independent bidder draws, every feasible allocation with integrable payments has expected capped utility equal to the marginal value times interim quantity less the interim payment at any permitted report. -/
theorem payoff_eq (hx : Feasible a b C Q x) (hp : IntegrablePayments F p) (i : I)
    (t s : Report) (hs : s ∈ domain a b C) (h : s.2 ≤ t.2) :
    payoff F x p i t s = t.1 * interim F x i s - interim F p i s := by
  have e : payoff F x p i t s =
      ∫ r, t.1 * offers x i r s - offers p i r s ∂joint F := by
    apply integral_congr_ae
    filter_upwards [ae_box F] with r hr
    have le : offers x i r s ≤ s.2 := by
      simpa only [offers,update_self] using ((hx.2 _ (hr.update i hs)).1 i).2
    rw [min_eq_left (le.trans h)]
  rw [e, integral_sub ((hx.offers_integrable F i hs).const_mul _) (hp.2 i s hs),
    integral_const_mul]
  rfl

/-- For feasible allocations and integrable charges, the interim incentive constraints are equivalent to truth maximizing expected capped utility over permitted reports. -/
theorem bic_iff (hx : Feasible a b C Q x) (hp : IntegrablePayments F p) :
    BIC F x p ↔ ∀ i t, t ∈ domain a b C → ∀ s, s ∈ domain a b C → s.2 ≤ t.2 →
      payoff F x p i t s ≤ payoff F x p i t t := by
  constructor
  · intro h i t ht s hs e
    rw [payoff_eq F hx hp i t s hs e,payoff_eq F hx hp i t t ht le_rfl]
    exact h i t ht s hs e
  intro h i t ht s hs e
  specialize h i t ht s hs e
  rw [payoff_eq F hx hp i t s hs e,payoff_eq F hx hp i t t ht le_rfl] at h
  exact h

theorem Dominant.bic (hd : Dominant a b C x p) (hx : Feasible a b C Q x)
    (hp : IntegrablePayments F p) : BIC F x p := by
  intro i t ht s hs e
  have li (u : Report) (hu : u ∈ domain a b C) :
      Integrable (fun r => t.1 * offers x i r u - offers p i r u) (joint F) :=
    ((hx.offers_integrable F i hu).const_mul _).sub (hp.2 i u hu)
  have he := integral_mono_ae (li s hs) (li t ht)
    ((ae_box F).mono fun r hr => hd i r hr t ht s hs e)
  rw [integral_sub ((hx.offers_integrable F i hs).const_mul _) (hp.2 i s hs),
    integral_sub ((hx.offers_integrable F i ht).const_mul _) (hp.2 i t ht),
    integral_const_mul, integral_const_mul] at he
  exact he

theorem ExPostIR.interim (h : ExPostIR a b C x p) (hx : Feasible a b C Q x)
    (hp : IntegrablePayments F p) : InterimIR F x p := by
  intro i t ht
  have hn : 0 ≤ ∫ r, t.1 * offers x i r t - offers p i r t ∂joint F :=
    integral_nonneg_of_ae ((ae_box F).mono fun r hr => h i r hr t ht)
  rw [integral_sub ((hx.offers_integrable F i ht).const_mul _) (hp.2 i t ht),
    integral_const_mul] at hn
  exact hn

end
end Vohra.Capacity.Interval
