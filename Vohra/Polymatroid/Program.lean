module

public import Vohra.Polymatroid.Assignment

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype T] [LinearOrder T]
    {F : Prior I T} {f a v : T → ℝ}

/-- For n ≥ 1 bidders with independent draws from one finite ordered distribution with positive
probabilities and common strictly increasing private values, every feasible nondecreasing common
vector of interim chances for one object admits an anonymous allocation with charges making honesty
and participation at zero optimal for expected value minus payment at every profile and earning n
times the per-bidder virtual surplus. -/
theorem implement_payoff (law : Common F f) (hv : StrictMono v)
    (h : a ∈ region (Fintype.card I) f) :
    ∃ x p, Feasible x ∧ Anonymous x ∧ F.interim x = (fun _ => a) ∧
      Dominant (fun _ => v) x p ∧ ExPostIR (fun _ => v) x p ∧
      F.expected p = Fintype.card I * payoff f (virtual f v) a := by
  obtain ⟨J, inst, q, z, _, _, _, fx, anon, mono, eq⟩ := assignment_lottery law h
  refine ⟨_, _, fx, anon, eq, charges_dominant (fun _ => hv) mono,
    charges_IR (fun _ => hv) fx, ?_⟩
  have same := show ∀ j, F.mass j = f from law
  rw [revenue_identity, Prior.weighted_eq, eq]
  simp [scores, same, payoff]

/-- For n ≥ 1 bidders maximizing expected private value minus payment with common strictly
increasing values and independent full-support draws from one finite ordered type distribution, a
Bayesian truthful one-object lottery with unrestricted payments, optional withholding and interim
participation at zero can reach a revenue target exactly when common nonnegative nondecreasing
interim chances yield that much total expected virtual surplus or more while their
probability-weighted sum on each type set stays within its chance of appearing divided by n (OPT6). -/
theorem revenue_program (law : Common F f) (hv : StrictMono v) (r : ℝ) :
    (∃ x p, Feasible x ∧ BIC F (fun _ => v) x p ∧ InterimIR F (fun _ => v) x p ∧
      r ≤ F.expected p) ↔
    ∃ a : T → ℝ, Monotone a ∧ scaled f a ∈ poly (rank (Fintype.card I) f) ∧
      r ≤ Fintype.card I * ∑ t, virtual f v t * scaled f a t := by
  have obj (a : T → ℝ) : ∑ t, virtual f v t * scaled f a t = payoff f (virtual f v) a :=
    sum_congr rfl fun t _ => by unfold scaled; ring
  constructor
  · rintro ⟨x, p, fx, hp, ir, target⟩
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨w, _, cert, opt, earn⟩ := opt6_myerson law i hv
    refine ⟨chances F w i, cert.monotone,
      (reduced_iff_poly law _).mp ⟨_, opt.1, identical_chances law w i⟩, ?_⟩
    rw [obj]
    exact (target.trans (opt.2.2.2.2.2 x p fx hp ir)).trans_eq earn
  · rintro ⟨a, mono, mem, target⟩
    have feas := (border_tails law mono).mp ((reduced_iff_poly law _).mpr mem)
    obtain ⟨x, p, fx, _, _, dom, ir, earn⟩ := implement_payoff law hv ⟨feas, mono⟩
    rw [obj] at target
    exact ⟨x, p, fx, dom.bic F, ir.interim F, target.trans_eq earn.symm⟩

end
end Vohra.Polymatroid
