module

public import Vohra.SymmetryLaw.Revenue

@[expose] public section

/-! Specialization to the book's deterministic allocation and payment
tables with a common full-support prior from the auction library. -/

namespace Vohra.SymmetryLaw
open Finset Optimal
noncomputable section

variable {I T A : Type}

def direct (x : (I → T) → I → A) (p : Rule I T) : Mechanism I T A :=
  Lottery.certain (fun r i => (x r i, p r i))

/-- Each test on a deterministic rule evaluates the specified allocation and charge. -/
theorem score_direct (x : (I → T) → I → A) (p : Rule I T) (g : A × ℝ → ℝ) :
    score (direct x p) g = fun r i => g (x r i, p r i) := by
  funext r i
  simp [score, direct]

variable [Nonempty I] [Fintype T] {F : Prior I T} {f : T → ℝ}

def ofCommon (law : Border.Common F f) : Lottery T where
  Seed := T
  mass := f
  pos := law.positive
  total := law.normalized
  draw := id

variable [Fintype I] [DecidableEq I]

/-- For independent draws from a common full-support law, averaging each score over the other
bidders gives the same answer under either representation of the prior. -/
theorem interim_common (law : Border.Common F f) (M : Mechanism I T A) (g : A × ℝ → ℝ) :
    interim (ofCommon law) M g = F.interim (score M g) := by
  funext i t
  apply sum_congr rfl
  intro r _
  exact congrArg (· * offers (score M g) i r t)
    (prod_congr rfl fun j _ => (congrFun (law j) (r j)).symm)

/-- For independent draws from a common full-support law, averaging the charges over the lottery
before computing revenue gives the same expected total. -/
theorem revenue_common (law : Border.Common F f) (M : Mechanism I T A) :
    revenue (ofCommon law) M = F.expected (score M Prod.snd) := by
  rw [revenue_eq, Prior.expected_eq]
  simp only [payment, interim_common]
  exact sum_congr rfl fun i _ => sum_congr rfl fun t _ =>
    congrArg (· * F.interim (score M Prod.snd) i t) (congrFun (law i) t).symm

/-- With finitely many bidders, identical independent draws from a full-support finite law, common
private values and symmetric feasibility, a uniform shuffle of a deterministic rule yields an
anonymous lottery preserving feasibility, Bayesian truthfulness, interim participation at zero and
expected revenue for bidders maximizing expected value less payment. -/
theorem deterministic (law : Border.Common F f) {K : Set (I → A)} (hk : Symmetric K)
    (v : T → A → ℝ) (x : (I → T) → I → A) (p : Rule I T) (hx : ∀ r, x r ∈ K)
    (hb : ∀ i, IC.Honest (fun t => F.interim (fun r j => v t (x r j)) i) (F.interim p i))
    (hr : ∀ i, IC.IR (fun t => F.interim (fun r j => v t (x r j)) i) (F.interim p i)) :
    let M := symmetrize (direct x p)
    Anonymous M ∧ Admissible K (ofCommon law) v M ∧ revenue (ofCommon law) M = F.expected p ∧
    ∀ (i : I) (s : T) (g : A × ℝ → ℝ),
      interim (ofCommon law) M g i s =
        (∑ j, F.interim (fun r k => g (x r k, p r k)) j s) / Fintype.card I := by
  have ok : Admissible K (ofCommon law) v (direct x p) := by
    refine ⟨fun _ r => hx r, ?_, ?_⟩
    · intro i t r
      simpa only [gross, payment, interim_common, score_direct] using hb i t r
    · intro i t
      simpa only [gross, payment, interim_common, score_direct] using hr i t
  obtain ⟨anon, adm, rev, mean⟩ := symmetrization hk ok
  refine ⟨anon, adm, rev.trans ?_, fun i s g => (mean i s g).trans ?_⟩
  · rw [revenue_common, score_direct]
  · rw [interim_common, score_direct]

end
end Vohra.SymmetryLaw
