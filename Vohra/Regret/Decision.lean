module

public import Vohra.Regret.Critical
public import Vohra.Voluntary.Optimal

@[expose] public section

/-! Chapter 4. The executable report preserves the two schedules
on success and pairs a sharp numerical bound with a cycle on failure. -/

namespace Vohra.Regret
open IC Checker
variable {n : ℕ}

inductive Verdict (n : ℕ) where
  | payments (baseline best : Fin n → ℚ)
  | cycle (cycle : Cycle n) (best : Result n)

/-- Keep the truthful schedules when they exist, otherwise explain how
much a misreport must pay under even the most favorable prices. -/
def assess (U : Input n) : Verdict n :=
  match solveWithHighest U with
  | .payments p best => .payments p best
  | .cycle i _ _ =>
    let _ : NeZero n := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
    let best := compute U
    .cycle (certificate U best) best

/-- A cycle carrying the largest possible average gain across reports. -/
def Sharp (U : Input n) (c : Cycle n) (e : ℚ) : Prop :=
  Correct U (.cycle c.start c.moves c.weight) ∧
  0 < e ∧
  (∀ p : Fin n → ℝ, ∃ m ∈ c.moves, (e : ℝ) ≤ gain (realTable U) p m.1 m.2) ∧
  ∀ p, Bound U e p → ∀ m ∈ c.moves, gain (realTable U) p m.1 m.2 = (e : ℝ)

/-- The selected cycle on an unimplementable finite rational table
rules out all real truthful prices, forces a gain at least as large as
the computed minimum and earns it on every move at optimal charges. -/
theorem sharp [NeZero n] (U : Input n) (h : 0 < (compute U).limit) :
    Sharp U (certificate U (compute U)) (compute U).limit :=
  ⟨certificate_correct U h,h,certificate_forces U⟩

def Verified (U : Input n) : Verdict n → Prop
  | .payments p best =>
      Correct U (.payments p) ∧ best = highest U ∧
      IsGreatest {q | Honest (realTable U) q ∧ IR (realTable U) q} (fun i => (best i : ℝ))
  | .cycle c r => r = compute U ∧ Sharp U c r.limit ∧
      IsGreatest {q | Bound U r.limit q ∧ IR (realTable U) q} (fun i => (r.prices i : ℝ))

/-- For any finite rational table with payoff equal to value less charge,
the checker returns truthful prices or a negative cycle forcing the least
unavoidable gain, together with the highest prices meeting that bound and
leaving every honest type at least its zero outside payoff. -/
theorem assess_correct (U : Input n) : Verified U (assess U) := by
  have hc := solve_correct U
  rw [assess,solveWithHighest_eq]
  cases h : solve U with
  | payments p =>
    rw [h] at hc
    exact ⟨hc,rfl,(highest_of_solve h).2.2⟩
  | cycle i m w =>
    let _ : NeZero n := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
    rw [h] at hc
    have pos := (limit_nonneg U).lt_of_ne (Ne.symm (mt (zero_iff U).mp hc.2.2.1))
    exact ⟨rfl,sharp U pos,optimal U⟩

end Vohra.Regret
