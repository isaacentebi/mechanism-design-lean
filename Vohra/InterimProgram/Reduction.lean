module

public import Vohra.InterimProgram.Allocation

@[expose] public section

/-! Page 113, the optimal auction problem. A candidate is now just a
lottery over allocation rules, with no price variables. The value comes
from shortest distances in each bidder's interim table. -/

namespace Vohra.InterimProgram
open IC Network SymmetryLaw
attribute [local instance] Network.complete
noncomputable section

variable {I T A : Type} [Fintype I] [DecidableEq I]

def passes (K : Set (I → A)) (D : Lottery T) (v : T → A → ℝ) (L : Plan I T A) :=
  possible K L ∧ ∀ i, NoNegative (arc (values D v L i))

variable [Fintype T]

def rates (D : Lottery T) (v : T → A → ℝ) (L : Plan I T A) (i : I) :=
  bill (values D v L i)

def objective (D : Lottery T) (v : T → A → ℝ) (L : Plan I T A) :=
  receipts D (rates D v L)

variable {D : Lottery T} {v : T → A → ℝ} {M : Mechanism I T A}
  {K : Set (I → A)} {L : Plan I T A}

omit [Fintype T] in
/-- For finite bidders with identical independent finite draws and common quasilinear private
values, every feasible Bayesian truthful and interim voluntary lottery passes each bidder's
interim cycle test when the charges are removed. -/
theorem forget (h : Admissible K D v M) : passes K D v (allocations M) :=
  ⟨h.feasible, fun i => (rochet _).mp ⟨_, h.truthful i⟩⟩

/-- With common independent finite type draws and risk-neutral private values, each feasible
allocation lottery passing all interim cycle tests admits own-report bills that make honesty
Bayesian optimal and leave nonnegative expected payoff at every type. -/
theorem implement (h : passes K D v L) :
    Admissible K D v (offer L (rates D v L)) := by
  refine ⟨h.1, ?_, ?_⟩
  · rw [BIC, payment_offer, gross_offer]
    exact fun i => (greatest (h.2 i)).1.1
  · rw [InterimIR, payment_offer, gross_offer]
    exact fun i => (greatest (h.2 i)).1.2

/-- For finitely many bidders and types with identical independent draws and common
risk-neutral private values, a finite allocation lottery admits feasible Bayesian truthful
charges with interim participation at zero exactly when it is feasible and all interim cycles
have nonnegative cost. -/
theorem feasible_iff (K : Set (I → A)) (D : Lottery T) (v : T → A → ℝ) (L : Plan I T A) :
    (∃ M, Admissible K D v M ∧ allocations M = L) ↔ passes K D v L := by
  constructor
  · rintro ⟨M, h, rfl⟩
    exact forget h
  · exact fun h => ⟨_, implement h, rfl⟩

/-- For a fixed finite allocation lottery under identical independent finite type draws
and common private values, unrestricted contingent charges satisfying Bayesian truthfulness
and interim participation at zero cannot exceed the shortest-path bills in expectation
for any bidder at any report. -/
theorem compare (h : Admissible K D v M) (i : I) (t : T) :
    payment D M i t ≤ rates D v (allocations M) i t :=
  (greatest ((forget h).2 i)).2 ⟨h.truthful i, h.voluntary i⟩ t

/-- With common independent finite type draws and risk-neutral private values, the
allocation-only objective bounds the expected revenue of every Bayesian truthful and
interim voluntary mechanism with unrestricted lottery payments for that allocation. -/
theorem upper (h : Admissible K D v M) :
    revenue D M ≤ objective D v (allocations M) := by
  rw [revenue_eq]
  exact receipts_mono D (compare h)

/-- For a fixed feasible finite allocation lottery under identical independent finite draws,
private values, unrestricted charges, Bayesian truth and interim participation at zero,
revenue is maximal exactly when each interim charge at a positive-probability type equals
its shortest-path bill. -/
theorem optimal_iff (h : Admissible K D v M) :
    revenue D M = objective D v (allocations M) ↔
      ∀ i s, payment D M i (D.draw s) = rates D v (allocations M) i (D.draw s) := by
  rw [revenue_eq]
  exact receipts_eq_iff D (compare h)

/-- With common independent finite type draws, risk-neutral private values and unrestricted
real charges, every feasible allocation lottery passing all interim cycle tests attains its
allocation-only objective as maximum Bayesian truthful revenue with interim participation
at zero. -/
theorem maximum (h : passes K D v L) :
    IsGreatest {z : ℝ | ∃ M, Admissible K D v M ∧ allocations M = L ∧ revenue D M = z}
      (objective D v L) := by
  refine ⟨⟨_, implement h, rfl, revenue_offer _ _ _⟩, ?_⟩
  rintro z ⟨M, hm, rfl, rfl⟩
  exact upper hm

/-- For finite bidders with common independent finite type draws and risk-neutral private
values, some Bayesian truthful, feasible and interim voluntary mechanism with unrestricted
charges earns at least a given amount exactly when a feasible finite lottery over allocations
passes all interim cycle tests and its shortest-path objective reaches that amount. -/
theorem reduction (K : Set (I → A)) (D : Lottery T) (v : T → A → ℝ) (z : ℝ) :
    (∃ M, Admissible K D v M ∧ z ≤ revenue D M) ↔
      ∃ L, passes K D v L ∧ z ≤ objective D v L := by
  constructor
  · rintro ⟨M,h,hz⟩
    exact ⟨_,forget h,hz.trans (upper h)⟩
  · rintro ⟨L,h,hz⟩
    obtain ⟨M,hm,_,he⟩ := (maximum h).1
    exact ⟨M,hm,he.symm ▸ hz⟩

/-- Under symmetric feasibility, common independent finite type draws, risk-neutral private
values and unrestricted real charges, the allocation-only revenue test also characterizes
attainability by an anonymous Bayesian truthful finite lottery with interim participation. -/
theorem anonymous_reduction (hk : Symmetric K) (D : Lottery T) (v : T → A → ℝ) (z : ℝ) :
    (∃ M, Anonymous M ∧ Admissible K D v M ∧ z ≤ revenue D M) ↔
      ∃ L, passes K D v L ∧ z ≤ objective D v L := by
  rw [← reduction]
  constructor
  · rintro ⟨M,_,hm,hz⟩
    exact ⟨M,hm,hz⟩
  · rintro ⟨M,hm,hz⟩
    obtain ⟨anon,ha,he,_⟩ := symmetrization hk hm
    exact ⟨_,anon,ha,hz.trans_eq he.symm⟩

end
end Vohra.InterimProgram
