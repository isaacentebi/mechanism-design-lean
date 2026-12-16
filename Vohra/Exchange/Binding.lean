module

public import Vohra.Exchange.Auction
public import Vohra.Exchange.Optimal

@[expose] public section

/-! The payment formula determines expected charges at the revenue bound.
It does not restrict every transfer at every profile. -/

namespace Vohra.Exchange
open Finset Optimal IC Border
noncomputable section

private theorem payment_eq {T : Type} [Fintype T] [LinearOrder T] {f v a p : T → ℝ}
    (hf : ∀ t, 0 < f t) (h : Honest (table (linear v) a) p) (hr : IR (table (linear v) a) p) :
    (∑ t, f t * p t) = (∑ t, f t * virtual f v t * a t) ↔ p = price v a := by
  rw [← virtual_identity hf]
  have cmp (t) (_ : t ∈ univ) : f t * p t ≤ f t * price v a t :=
    mul_le_mul_of_nonneg_left (charge_upper h hr t) (hf t).le
  exact ⟨fun e => funext fun t => mul_left_cancel₀ (hf t).ne'
    ((sum_eq_sum_iff_of_le cmp).mp e t (mem_univ t)), fun e => by rw [e]⟩

section Auction
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [LinearOrder T]
  {F : Prior I T} {v : Target I T} {x p : Rule I T}

/-- For independent full-support laws on finite ordered types with linear private values, a Bayesian truthful interim-voluntary auction reaches virtual surplus exactly when each bidder's interim charges equal the discrete envelope prices. -/
theorem auction_binding (h : BIC F v x p) (hr : InterimIR F v x p) :
    F.expected p = objective F v (F.interim x) ↔
      ∀ i, F.interim p i = price (v i) (F.interim x i) := by
  rw [F.expected_eq, objective]
  unfold scores
  have cmp (i) (_ : i ∈ univ) := virtual_upper (F.pos i) (h i) (hr i)
  rw [sum_eq_sum_iff_of_le cmp]
  exact ⟨fun e i => (payment_eq (F.pos i) (h i) (hr i)).mp (e i (mem_univ i)),
    fun e i _ => (payment_eq (F.pos i) (h i) (hr i)).mpr (e i)⟩

/-- For one object that may be withheld and finitely many independent risk-neutral bidders with
full support on a common finite ordered type set, strictly increasing private values and
quasilinear payoffs, every auction maximizing revenue under Bayesian truthfulness, unrestricted
transfers and interim participation at zero sets each type’s expected charge equal to the discrete
envelope price for its interim winning chances. -/
theorem optimal_auction_payments (hv : ∀ i, StrictMono (v i)) (hx : Feasible x)
    (h : BIC F v x p) (hr : InterimIR F v x p)
    (opt : ∀ y z, Feasible y → BIC F v y z → InterimIR F v y z → F.expected z ≤ F.expected p) :
    ∀ i, F.interim p i = price (v i) (F.interim x i) := by
  have ⟨ok, le⟩ := (asymmetric_program hv _).mp ⟨x, p, hx, rfl, h, hr, le_rfl⟩
  obtain ⟨y, z, hy, _, hz, hir, ge⟩ := (asymmetric_program hv _).mpr ⟨ok, le_rfl⟩
  exact (auction_binding h hr).mp (le_antisymm le (ge.trans (opt y z hy hz hir)))

end Auction

variable {S B : Type} [Fintype S] [Fintype B] [LinearOrder S] [LinearOrder B]
  {F : Law S} {G : Law B} {c : S → ℝ} {v : B → ℝ} {x y p q : Sheet S B}

/-- With independent finite full-support private types and signed charges, a Bayesian truthful interim-voluntary broker earns the virtual surplus of actual sales and purchases exactly when both sides' interim charges equal the discrete envelope prices. -/
theorem broker_binding (h : Bayesian F G c v x y p q) (hr : Participation F G c v x y p q) :
    revenue F G p q = virtualGain F G c v (G.rows x) (F.cols y) ↔
      G.rows p = price (-c) (G.rows x) ∧ F.cols q = price v (F.cols y) := by
  rw [revenue_eq, Law.mean, Law.mean, virtualGain, surplus,
    ← payment_eq F.pos h.1 hr.1, ← payment_eq G.pos h.2 hr.2]
  have left := virtual_upper F.pos h.1 hr.1
  have right := virtual_upper G.pos h.2 hr.2
  constructor
  · intro e
    constructor <;> linarith
  · rintro ⟨e, k⟩
    rw [e, k]

/-- For one object traded without disposal between a seller and a buyer with independent
full-support finite private types, strictly decreasing costs and strictly increasing values in
report order and risk-neutral quasilinear payoffs, every broker maximizing revenue under Bayesian
truthfulness, unrestricted transfers and interim participation relative to no trade sets each
type’s expected charge equal to the discrete envelope price for its interim trade probabilities. -/
theorem optimal_broker_payments (hc : StrictAnti c) (hv : StrictMono v) (hx : Probability x)
    (h : Bayesian F G c v x x p q) (hr : Participation F G c v x x p q)
    (opt : ∀ z r t, Probability z → Bayesian F G c v z z r t → Participation F G c v z z r t →
      revenue F G r t ≤ revenue F G p q) :
    G.rows p = price (-c) (G.rows x) ∧ F.cols q = price v (F.cols x) := by
  have ⟨ok, le⟩ := (broker_program F G hc hv _).mp ⟨x, p, q, hx, rfl, rfl, h, hr, le_rfl⟩
  obtain ⟨z, r, t, hz, _, _, hp, hir, ge⟩ := (broker_program F G hc hv _).mpr ⟨ok, le_rfl⟩
  exact (broker_binding h hr).mp (le_antisymm le (ge.trans (opt z r t hz hp hir)))

end
end Vohra.Exchange
