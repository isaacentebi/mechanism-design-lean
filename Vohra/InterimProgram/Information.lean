module

public import Vohra.InterimProgram.Reduction

@[expose] public section

/-! Section 6.1. When types are observed, charge each bidder their own
realized value. No incentive inequalities apply to this benchmark. -/

namespace Vohra.InterimProgram
open IC Network SymmetryLaw Finset Function
attribute [local instance] Network.complete
noncomputable section

variable {I T A : Type}

/-- The full-information seller can condition both delivery and the bill on the observed types. -/
def observe (v : T → A → ℝ) (L : Plan I T A) : Mechanism I T A :=
  { L with draw := fun s r i => (L.draw s r i, v (r i) (L.draw s r i)) }

/-- If the seller sees the types and charges the realized private value of each allocation,
each bidder has zero quasilinear payoff for every profile and lottery draw. -/
theorem observed_payoff (v : T → A → ℝ) (L : Plan I T A) (s : L.Seed) (r : I → T) (i : I) :
    let a := (observe v L).draw s r i
    v (r i) a.1 - a.2 = 0 := sub_self _

variable [Fintype I] [DecidableEq I]

def welfare (D : Lottery T) (v : T → A → ℝ) (L : Plan I T A) :=
  (D.iid I).expected (fun y i => L.expect (fun a =>
    v (D.draw (y i)) (a (D.draw ∘ y) i)))

def diagonal (D : Lottery T) (v : T → A → ℝ) (L : Plan I T A) (i : I) (t : T) :=
  values D v L i t t

/-- With common independent finite type draws and observed private values, each bidder's
interim charge under realized-value pricing is exactly that type's expected gross value,
including at types the distribution never draws. -/
theorem payment_observe (D : Lottery T) (v : T → A → ℝ) (L : Plan I T A) :
    payment D (observe v L) = diagonal D v L := by
  funext i t
  simp only [diagonal, values, payment, SymmetryLaw.interim, atReport, score, Lottery.expect,
    observe, update_self]
  rfl

/-- With common independent finite type draws and private values, charging realized values
when types are observed yields expected revenue equal to expected total value. -/
theorem revenue_observe (D : Lottery T) (v : T → A → ℝ) (L : Plan I T A) :
    revenue D (observe v L) = welfare D v L := rfl

/-- For a finite allocation lottery with common independent finite draws and private values,
summing the expected gross values of truthful types gives expected total value. -/
theorem welfare_eq (D : Lottery T) (v : T → A → ℝ) (L : Plan I T A) :
    welfare D v L = receipts D (diagonal D v L) := by
  rw [← revenue_observe, revenue_eq, payment_observe]
  rfl

variable {D : Lottery T} {v : T → A → ℝ} {M : Mechanism I T A}
  {K : Set (I → A)} {L : Plan I T A}

/-- With common independent finite draws and risk-neutral private values, interim
participation at zero bounds expected receipts by the expected total value of the assigned
allocations even when there are no truthfulness constraints. -/
theorem upper_welfare (h : InterimIR D v M) :
    revenue D M ≤ welfare D v (allocations M) := by
  rw [revenue_eq, welfare_eq]
  exact receipts_mono D (fun i t => sub_nonneg.mp (h i t))

/-- If risk-neutral bidders with common independent finite type draws know their own private
values and can opt out for zero in expectation, receipts equal expected total value exactly
when every bidder has zero expected gain from taking part at every type of positive probability. -/
theorem welfare_iff (h : InterimIR D v M) :
    revenue D M = welfare D v (allocations M) ↔
      ∀ i s, payment D M i (D.draw s) = gross D v M i (D.draw s) (D.draw s) := by
  rw [revenue_eq, welfare_eq]
  exact receipts_eq_iff D (p := payment D M) (q := diagonal D v (allocations M))
    (fun i t => sub_nonneg.mp (h i t))

/-- For a fixed finite allocation lottery, common independent finite draws, observed types,
risk-neutral private values and unrestricted charges, the highest revenue under interim
participation at zero equals expected total value. -/
theorem full_information (D : Lottery T) (v : T → A → ℝ) (h : possible K L) :
    IsGreatest {z : ℝ | ∃ M, Feasible K M ∧ InterimIR D v M ∧
      allocations M = L ∧ revenue D M = z} (welfare D v L) := by
  refine ⟨⟨observe v L, h, ?_, rfl, rfl⟩, ?_⟩
  · rw [InterimIR, payment_observe]
    intro i t
    exact sub_nonneg.mpr le_rfl
  · rintro z ⟨M,_,hi,rfl,rfl⟩
    exact upper_welfare hi

/-- With observed types, common independent finite draws, risk-neutral private values
and unrestricted charges, a feasible interim voluntary mechanism reaches a revenue target
exactly when a feasible allocation lottery reaches it in expected total value. -/
theorem observed_reduction (K : Set (I → A)) (D : Lottery T) (v : T → A → ℝ) (z : ℝ) :
    (∃ M, Feasible K M ∧ InterimIR D v M ∧ z ≤ revenue D M) ↔
      ∃ L, possible K L ∧ z ≤ welfare D v L := by
  constructor
  · rintro ⟨M,h,hir,hz⟩
    exact ⟨allocations M,h,hz.trans (upper_welfare hir)⟩
  · rintro ⟨L,h,hz⟩
    obtain ⟨M,hk,hir,_,he⟩ := (full_information D v h).1
    exact ⟨_,hk,hir,hz.trans_eq he.symm⟩

/-- For a fixed feasible finite allocation lottery with common independent full-support type
draws, risk-neutral private values and unrestricted charges, Bayesian truth and interim
participation allow full-information revenue exactly when no type values another report's
allocation more in expectation than the reported type does. -/
theorem no_loss (h : possible K L) (hd : Surjective D.draw) (v : T → A → ℝ) :
    (∃ M, Admissible K D v M ∧ allocations M = L ∧ revenue D M = welfare D v L) ↔
      ∀ i t s, values D v L i t s ≤ values D v L i s s := by
  constructor
  · rintro ⟨M, hm, rfl, he⟩ i
    apply (extraction _).mp
    refine ⟨_, hm.truthful i, fun t => ?_⟩
    obtain ⟨s,rfl⟩ := hd t
    exact (welfare_iff hm.voluntary).mp he i s
  · intro hc
    refine ⟨observe v L, ⟨h, ?_, ?_⟩, rfl, rfl⟩
    · rw [BIC, payment_observe]
      intro i t s
      change values D v L i t s - values D v L i s s ≤
        values D v L i t t - values D v L i t t
      simpa using hc i t s
    · rw [InterimIR, payment_observe]
      intro i t
      exact sub_nonneg.mpr le_rfl

variable [Fintype T]

/-- With common independent finite draws that may omit reports, private values and a feasible
finite allocation lottery passing each interim cycle test, the highest Bayesian truthful revenue
with interim participation equals the full-information benchmark exactly when shortest-path
bills leave zero rent for each bidder at every type that can be drawn. -/
theorem supported_iff (h : passes K D v L) :
    objective D v L = welfare D v L ↔
      ∀ i s, rates D v L i (D.draw s) = values D v L i (D.draw s) (D.draw s) := by
  rw [welfare_eq]
  exact receipts_eq_iff D (p := rates D v L) (q := diagonal D v L) fun i t =>
    sub_nonneg.mp ((greatest (h.2 i)).1.2 t)

/-- Under common independent finite draws and risk-neutral private values, a feasible
allocation lottery passing all interim cycle tests loses exactly the sum of expected truthful
payoffs at the highest voluntary bills relative to a seller who observes every type. -/
theorem lost_revenue (h : passes K D v L) :
    0 ≤ welfare D v L - objective D v L ∧
      welfare D v L - objective D v L =
      ∑ i, D.expect (fun t => values D v L i t t - rates D v L i t) := by
  constructor
  · rw [welfare_eq, sub_nonneg]
    exact receipts_mono D (p := rates D v L) (q := diagonal D v L) fun i t =>
      sub_nonneg.mp ((greatest (h.2 i)).1.2 t)
  · simp only [welfare_eq, objective, receipts, Lottery.expect, diagonal, mul_sub,
      sum_sub_distrib]

end
end Vohra.InterimProgram
