module

public import Vohra.AuctionExistence.Program

@[expose] public section

/-! Drop the zero entries of a rule distribution and bill each bidder the
chosen interim price, independently of the realized allocation. -/

namespace Vohra.AuctionExistence
open SymmetryLaw Finset
open scoped Classical
noncomputable section

private theorem support_sum {B : Type} [Fintype B] {w : B → ℝ} (hn : 0 ≤ w) (g : B → ℝ) :
    ∑ a : {a // 0 < w a}, w a.val * g a.val = ∑ a, w a * g a := by
  have zero : ∑ a : {a // ¬ 0 < w a}, w a.val * g a.val = 0 := by
    apply sum_eq_zero
    intro a _
    rw [le_antisymm (not_lt.mp a.property) (hn _), zero_mul]
  simpa only [zero, add_zero] using
    Fintype.sum_subtype_add_sum_subtype (fun a => 0 < w a) (fun a => w a * g a)

variable {I T A : Type} {K : Set (I → A)} {D : Lottery T} {v : T → A → ℝ}
  {x : Plan T K → ℝ} {p : I → T → ℝ}

/-- The fixed rule selected on a draw assigns the chosen bundle and charges the bidder's own report
price. -/
def priced (a : Plan T K) (p : I → T → ℝ) : Direct I T A :=
  fun r i => ((a r).val i, p i (r i))

variable [Fintype I] [DecidableEq I] [Fintype T] [Fintype K]

/-- Every rule with positive weight becomes one draw of the lottery, with fixed prices by bidder and
own report. -/
def sample (nn : 0 ≤ x) (total : ∑ a, x a = 1) (p : I → T → ℝ) : Mechanism I T A where
  Seed := {a // 0 < x a}
  mass := fun s => x s.val
  pos := fun s => s.property
  total := by simpa using (support_sum nn (fun _ => 1)).trans (by simpa using total)
  draw := fun s => priced s.val p

/-- For finite sets of bidders, types and feasible allocations, sampling rules with normalized
nonnegative weights and fixed report prices gives each test of the priced rule its specified
probability-weighted average. -/
theorem sample_expect (nn : 0 ≤ x) (total : ∑ a, x a = 1) (p : I → T → ℝ) (g : Direct I T A → ℝ) :
    (sample nn total p).expect g = ∑ a, x a * g (priced a p) :=
  support_sum nn (fun a => g (priced a p))

/-- The auction implementing a feasible point draws the rule and bills the chosen interim prices. -/
abbrev implement (h : Program K D v x p) := sample h.nonneg h.total p

/-- For a feasible point of the finite auction program, each draw assigns a feasible allocation and
bills every bidder the specified interim price for their report. -/
theorem implement_draw (h : Program K D v x p) :
    Feasible K (implement h) ∧ ∀ s r i, ((implement h).draw s r i).2 = p i (r i) :=
  ⟨fun s r => (s.val r).property, fun _ _ _ => rfl⟩

/-- Under common independent draws on finite types, a probability mixture of finitely many feasible
rules with fixed report prices reproduces the specified interim values for every type and report. -/
theorem sample_gross (D : Lottery T) (v : T → A → ℝ) (nn : 0 ≤ x) (total : ∑ a, x a = 1)
    (p : I → T → ℝ) : gross D v (sample nn total p) = mixed D v x := by
  funext i t r
  simp only [gross, interim, atReport, score, sample_expect, priced, mixed, coefficient,
    mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Under common independent draws on finite types, implementing a feasible point of the finite
auction program reproduces the stated expected price for every bidder and report. -/
theorem implement_payment (h : Program K D v x p) : payment D (implement h) = p := by
  funext i t
  simp only [implement, payment, interim, atReport, score, sample_expect, priced, Function.update_self,
    ← sum_mul, h.total, Optimal.Prior.prob_sum, one_mul]

/-- With common independent draws and arbitrary private values on finite sets of bidders, types and
feasible allocations, any feasible program point gives a finite lottery with Bayesian truthfulness,
interim participation and the stated total expected revenue. -/
theorem from_program (h : Program K D v x p) :
    Admissible K D v (implement h) ∧ revenue D (implement h) = receipts D p := by
  refine ⟨⟨(implement_draw h).1, ?_, ?_⟩, ?_⟩
  · rw [BIC, implement_payment, implement, sample_gross]
    exact h.truthful
  · rw [InterimIR, implement_payment, implement, sample_gross]
    exact h.voluntary
  · rw [revenue_eq, implement_payment]
    rfl

/-- With common independent draws and private values on finite sets of bidders, types and feasible
allocations, the rule and price program attains exactly the revenues possible under Bayesian
truthfulness and interim participation in finite lotteries. -/
theorem attainable_iff (K : Set (I → A)) [Fintype K] (D : Lottery T) (v : T → A → ℝ) (z : ℝ) :
    (∃ M, Admissible K D v M ∧ revenue D M = z) ↔
      ∃ x p, Program K D v x p ∧ receipts D p = z := by
  constructor
  · rintro ⟨M, h, rfl⟩
    exact ⟨_, _, to_program h⟩
  · rintro ⟨x, p, h, rfl⟩
    exact ⟨_, from_program h⟩

end
end Vohra.AuctionExistence
