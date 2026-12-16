module

public import Vohra.IC.Basic

@[expose] public section

/-! Section 4.6. A state is a profile of the other agents' truthful reports.
The probability of that state does not depend on the agent's own type. -/

namespace Vohra.IC
open Network Finset
attribute [local instance] Network.complete
noncomputable section
variable {T S : Type} [Fintype S]

def interim (μ : S → ℝ) (V : T → T → S → ℝ) : Table T ℝ :=
  fun t r => ∑ s, μ s * V t r s

def expectedPay (μ : S → ℝ) (P : T → S → ℝ) (r : T) : ℝ := ∑ s, μ s * P r s

def Bayesian (μ : S → ℝ) (V : T → T → S → ℝ) (P : T → S → ℝ) : Prop :=
  ∀ t r, ∑ s, μ s * (V t r s - P r s) ≤ ∑ s, μ s * (V t t s - P t s)

theorem bayesian_interim (μ : S → ℝ) (V : T → T → S → ℝ) (P : T → S → ℝ) :
    Bayesian μ V P ↔ Honest (interim μ V) (expectedPay μ P) := by
  simp only [Bayesian, Honest, interim, expectedPay, mul_sub, sum_sub_distrib]

/-- For one risk-neutral agent with arbitrary types, possibly interdependent values and finitely
many truthful opponent states with probabilities independent of own type, real charges based on
all reports can make honesty maximize expected value minus expected charge exactly when expected
gross losses from lying sum to at least zero around every finite cycle (4.6.1). -/
theorem bayesian_iff (μ : S → ℝ) (_hμ : ∀ s, 0 ≤ μ s) (hm : ∑ s, μ s = 1)
    (V : T → T → S → ℝ) :
    (∃ P, Bayesian μ V P) ↔ NoNegative (arc (interim μ V)) := by
  rw [← rochet]
  constructor
  · rintro ⟨P,hP⟩
    exact ⟨_,(bayesian_interim _ _ _).mp hP⟩
  · rintro ⟨p,hp⟩
    refine ⟨fun t _ => p t, (bayesian_interim _ _ _).mpr ?_⟩
    simpa [Honest, expectedPay, ← sum_mul, hm] using hp

/-- With finitely many opponent states of nonnegative weight, quasilinear truthfulness in each state implies truthfulness in expectation under those weights. -/
theorem exPost_to_bayesian {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    {V : T → T → S → ℝ} {P : T → S → ℝ}
    (h : ∀ s, Honest (fun t r => V t r s) (fun r => P r s)) :
    Bayesian μ V P :=
  fun t r => sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s t r) (hμ s)

end
end Vohra.IC
