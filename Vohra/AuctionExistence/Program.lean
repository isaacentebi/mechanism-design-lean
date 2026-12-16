module

public import Vohra.SymmetryLaw.All

@[expose] public section

/-! Pages 110–113. A probability vector selects a feasible allocation
rule for the complete table of reports. Prices are interim charges for
each bidder and report. Payoffs use the value of the realized outcome. -/

namespace Vohra.AuctionExistence
open SymmetryLaw Finset
open scoped Classical
noncomputable section

variable {I T A : Type}

/-- A deterministic rule chooses a feasible joint allocation at each profile. -/
abbrev Plan (T : Type) (K : Set (I → A)) := (I → T) → K

variable {K : Set (I → A)} {M : Mechanism I T A}

/-- Discard charges and retain the feasible allocation rule selected by the mechanism draw. -/
def plan (h : Feasible K M) (s : M.Seed) : Plan T K :=
  fun r => ⟨fun i => (M.draw s r i).1, h s r⟩

/-- The probability of a rule adds all the masses that select that rule. -/
def weights (h : Feasible K M) (a : Plan T K) : ℝ :=
  ∑ s, if plan h s = a then M.mass s else 0

/-- For any feasible finite lottery over mechanisms, the aggregated probability of every allocation
rule is nonnegative. -/
theorem weights_nonneg (h : Feasible K M) : 0 ≤ weights h := by
  intro a
  exact sum_nonneg fun s _ => by split <;> first | exact (M.pos s).le | exact le_rfl

variable [Fintype I] [DecidableEq I]

/-- Expected gross value to a given type making a given report under one deterministic rule. -/
def coefficient (D : Lottery T) (v : T → A → ℝ) (i : I) (t r : T) (a : Plan T K) : ℝ :=
  atReport D (fun b j => v t ((a b).val j)) i r

/-- Expected total revenue obtained from the interim charges under common type draws. -/
def receipts (D : Lottery T) (p : I → T → ℝ) := ∑ i, D.expect (p i)

variable [Fintype T] [Fintype K]

/-- Weighted gross values for every bidder, true type and report. -/
def mixed (D : Lottery T) (v : T → A → ℝ) (x : Plan T K → ℝ) (i : I) : IC.Table T ℝ :=
  fun t r => ∑ a, coefficient D v i t r a * x a

/-- The auction program uses nonnegative normalized rule weights and signed interim prices. -/
structure Program (K : Set (I → A)) [Fintype K] (D : Lottery T) (v : T → A → ℝ)
    (x : Plan T K → ℝ) (p : I → T → ℝ) : Prop where
  nonneg : 0 ≤ x
  total : ∑ a, x a = 1
  truthful : ∀ i, IC.Honest (mixed D v x i) (p i)
  voluntary : ∀ i, IC.IR (mixed D v x i) (p i)

/-- For finite sets of bidders, types and feasible allocations, grouping a feasible finite lottery
by allocation rule preserves the expectation of any real function of that rule. -/
theorem weights_expect (h : Feasible K M) (g : Plan T K → ℝ) :
    ∑ a, g a * weights h a = ∑ s, M.mass s * g (plan h s) := by
  simp only [weights, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp [mul_comm]

/-- For finite sets of bidders, types and feasible allocations, the rule probabilities obtained from
any feasible finite lottery sum to one. -/
theorem weights_total (h : Feasible K M) : ∑ a, weights h a = 1 := by
  simpa using (weights_expect h (fun _ => 1)).trans (by simpa using M.total)

variable {D : Lottery T} {v : T → A → ℝ} {x : Plan T K → ℝ} {p : I → T → ℝ}

/-- For finite sets of bidders, types and feasible allocations under common independent draws,
grouping lottery outcomes by rule preserves every bidder’s expected gross value for every true type
and report. -/
theorem mixed_weights (h : Feasible K M) (D : Lottery T) (v : T → A → ℝ) :
    mixed D v (weights h) = gross D v M := by
  funext i t r
  rw [mixed, weights_expect]
  simp only [coefficient, gross, interim, atReport, score, Lottery.expect, plan, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- For finite sets of bidders, types and feasible allocations under common independent draws and
private values, a Bayesian truthful lottery with interim participation gives a feasible program
point with the same interim charges and total expected revenue. -/
theorem to_program (h : Admissible K D v M) :
    Program K D v (weights h.feasible) (payment D M) ∧
    receipts D (payment D M) = revenue D M := by
  refine ⟨⟨weights_nonneg _, weights_total _, ?_, ?_⟩, (revenue_eq D M).symm⟩
  · rw [mixed_weights]
    exact h.truthful
  · rw [mixed_weights]
    exact h.voluntary

end
end Vohra.AuctionExistence
