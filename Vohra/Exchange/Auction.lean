module

public import Vohra.Exchange.Asymmetric

@[expose] public section

/-! Section 6.4. The interim program has a separate monotonicity constraint
for each bidder. It maximizes raw virtual surplus, even for irregular laws. -/

namespace Vohra.Exchange
open Finset Border Optimal IC
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [LinearOrder T]
  {F : Prior I T} {v q : Target I T}

def Admissible (F : Prior I T) (q : Target I T) : Prop :=
  (∀ i, Monotone (q i)) ∧ (∀ i t, 0 ≤ q i t) ∧ Cutoffs F q

def objective (F : Prior I T) (v q : Target I T) :=
  ∑ i, ∑ t, F.mass i t * scores F v i t * q i t

/-- With independent full-support laws on a common finite ordered support and strictly increasing linear private values, every admissible interim allocation for one object admits Bayesian truthful zero-outside-option participation at its virtual surplus via the discrete payment formula. -/
theorem implement_auction (hv : ∀ i, StrictMono (v i)) (h : Admissible F q) :
    ∃ x : Rule I T, let p : Rule I T := fun r i => price (v i) (q i) (r i)
                    Feasible x ∧ F.interim x = q ∧ BIC F v x p ∧ InterimIR F v x p ∧
                    F.expected p = objective F v q := by
  obtain ⟨x, hx, e⟩ := (asymmetric_border h.1).mpr h.2
  refine ⟨x, ?_⟩
  intro p
  have ep (i : I) : F.interim p i = price (v i) (q i) := by
    funext t
    simp [Prior.interim, offers, p, ← sum_mul, F.prob_sum]
  refine ⟨hx, e, fun i => ?_, fun i => ?_, ?_⟩
  · rw [e, ep]
    exact price_IC (hv i) (h.1 i)
  · rw [e, ep]
    exact price_IR (hv i) (h.2.1 i)
  · rw [F.expected_eq]
    exact sum_congr rfl fun i _ => by rw [ep]; exact virtual_identity (F.pos i) _ _

/-- For one object and independent finite full-support bidder laws with strictly increasing linear private values, a given interim allocation and revenue floor are attainable under Bayesian truthfulness and interim participation at zero exactly when monotonicity, nonnegativity and the corrected cutoff tests hold and virtual surplus meets the floor. -/
theorem asymmetric_program (hv : ∀ i, StrictMono (v i)) (R : ℝ) :
    (∃ x p, Feasible x ∧ F.interim x = q ∧ BIC F v x p ∧ InterimIR F v x p ∧ R ≤ F.expected p) ↔
      Admissible F q ∧ R ≤ objective F v q := by
  constructor
  · rintro ⟨x, p, hx, rfl, hp, hr, hR⟩
    have hm := (bic_monotone hv).mp ⟨p, hp⟩
    refine ⟨⟨hm, (asymmetric_border hm).mp ⟨x, hx, rfl⟩⟩, ?_⟩
    exact (hR.trans (revenue_bound hp hr)).trans_eq (F.weighted_eq _ _)
  · rintro ⟨h, bound⟩
    obtain ⟨x, hx, e, hp, hr, eq⟩ := implement_auction hv h
    exact ⟨x, _, hx, e, hp, hr, bound.trans_eq eq.symm⟩

/-- With one object, independent finite full-support laws on a common ordered support, strictly increasing private values and quasilinear payoffs, the ironed auction with discrete charges solves the corrected asymmetric interim program and maximizes expected revenue among Bayesian truthful interim-voluntary rules. -/
theorem asymmetric_optimum (F : Prior I T) (hv : ∀ i, StrictMono (v i)) :
    ∃ w, let x := award w
         let p := charges v x
         (∀ i, Ironed (F.mass i) (scores F v i) (w i)) ∧
         OptimalAuction F v x p ∧ Admissible F (F.interim x) ∧
         F.expected p = objective F v (F.interim x) ∧
         ∀ q, Admissible F q → objective F v q ≤ F.expected p := by
  obtain ⟨w, hw, opt⟩ := myerson F hv
  refine ⟨w, hw, opt, ?_, ?_, fun q hq => ?_⟩
  all_goals obtain ⟨hx, _, _, hp, hr, best⟩ := opt
  · exact ((asymmetric_program hv _).mp ⟨_, _, hx, rfl, hp, hr, le_rfl⟩).1
  · exact (revenue_identity F v _).trans (F.weighted_eq _ _)
  · obtain ⟨y, z, hy, _, hz, hir, e⟩ := (asymmetric_program hv _).mpr ⟨hq, le_rfl⟩
    exact e.trans (best y z hy hz hir)

end
end Vohra.Exchange
