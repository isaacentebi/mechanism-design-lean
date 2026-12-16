module

public import Vohra.Introduction.Clock
public import Vohra.Revelation

@[expose] public section

/-! Page 3. A strategy chooses an exit threshold as a function of one's
own prevention cost. A lower expense is a higher payoff. -/

namespace Vohra.Introduction
open Party Function
open scoped NNReal
noncomputable section

/-- At every pair of exit thresholds the winner pays the other threshold
and the loser bears its true cost, including at a simultaneous exit. -/
theorem clock_expense (tie : Party) (b : Costs) (i : Party) (t : ℝ≥0) :
    (clock tie b).expense i t =
      if winner tie b = i then (b i.other : ℝ) else (t : ℝ) := by
  rcases (winner tie b).either i with hw | hw
  · have e := loser_threshold tie b
    rw [hw] at e
    simp [clock, Outcome.expense, hw, e]
  · simp [clock, Outcome.expense, hw]

/-- Against any rival threshold no exit can cost less than the smaller
of one's true cost and that threshold. -/
theorem expense_bound (tie : Party) (b : Costs) (i : Party) (t : ℝ≥0) :
    (min t (b i.other) : ℝ≥0) ≤ (clock tie b).expense i t := by
  rw [clock_expense]
  split
  · exact NNReal.coe_le_coe.mpr (min_le_right _ _)
  · exact NNReal.coe_le_coe.mpr (min_le_left _ _)

/-- Exiting at one's cost against any rival threshold incurs exactly the
lower of the two, regardless of which party wins a tie. -/
theorem exit_at_cost (tie : Party) (b : Costs) (i : Party) :
    (clock tie b).expense i (b i) = (least b : ℝ) := by
  rw [clock_expense]
  have e := loser_threshold tie b
  rcases (winner tie b).either i with hw | hw <;>
    simp [hw] at e ⊢ <;> exact e

/-- For every reported pair, replacing one's own threshold with one's
true cost attains the lowest possible expense. -/
theorem optimal_exit (tie : Party) (b : Costs) (i : Party) (t : ℝ≥0) :
    (clock tie (update b i t)).expense i t = (min t (b i.other) : ℝ≥0) := by
  simpa [least_at _ i] using exit_at_cost tie (update b i t) i

abbrev Types (_ : Party) := ℝ≥0

def utility : Revelation.Values Types Outcome := fun i t o => -o.expense i t

/-- When both parties minimize their own cost plus payment and use
nonnegative real exit thresholds, exiting at cost is weakly dominant. -/
theorem dominant (tie : Party) :
    Revelation.Dominant utility (clock tie) (Revelation.truthful Types) := by
  intro i t b x
  apply neg_le_neg
  change (clock tie (update b i t)).expense i t ≤ (clock tie (update b i x)).expense i t
  rw [optimal_exit]
  simpa using expense_bound tie (update b i x) i t

/-- On the full nonnegative real threshold domain, exiting at cost is
the only weakly dominant threshold strategy for either fixed tie rule. -/
theorem dominant_iff (tie : Party) (σ : Revelation.Strategies Types Types) :
    Revelation.Dominant utility (clock tie) σ ↔ σ = Revelation.truthful Types := by
  refine ⟨?_, fun h => h.symm ▸ dominant tie⟩
  intro h
  funext i t
  change σ i t = t
  have bound (s : ℝ≥0) :
      (clock tie (update (fun _ => s) i (σ i t))).expense i t ≤ (min t s : ℝ≥0) := by
    have d : (clock tie (update (fun _ => s) i (σ i t))).expense i t ≤
        (clock tie (update (fun _ => s) i t)).expense i t :=
      neg_le_neg_iff.mp (h i t (fun _ => s) t)
    simpa [optimal_exit] using d
  rcases lt_trichotomy (σ i t) t with lo | eq | hi
  · obtain ⟨s, a, b⟩ := exists_between lo
    let r : Costs := update (fun _ => s) i (σ i t)
    have hw : r i < r i.other := by simpa [r] using a
    have d := bound s
    rw [clock_expense, wins tie hw, ite_eq_right i.other_ne, min_eq_right b.le] at d
    exact (b.not_ge (NNReal.coe_le_coe.mp d)).elim
  · exact eq
  · obtain ⟨s, a, b⟩ := exists_between hi
    let r : Costs := update (fun _ => s) i (σ i t)
    have hw : r i.other < r i.other.other := by simpa [r] using b
    have d := bound s
    rw [clock_expense, wins tie hw, other_other, ite_eq_left rfl, min_eq_left a.le] at d
    exact (a.not_ge (by simpa using d)).elim

def ThresholdEquilibrium (tie : Party) (c b : Costs) :=
  ∀ i x, (clock tie b).expense i (c i) ≤ (clock tie (update b i x)).expense i (c i)

/-- At fixed true costs a pair of thresholds is a pure Nash equilibrium
exactly when each expense equals its minimum against the rival threshold. -/
theorem equilibrium_iff (tie : Party) (c b : Costs) :
    ThresholdEquilibrium tie c b ↔
      ∀ i, (clock tie b).expense i (c i) = (min (c i) (b i.other) : ℝ≥0) := by
  constructor
  · intro h i
    exact le_antisymm (by simpa [optimal_exit] using h i (c i)) (expense_bound tie b i (c i))
  · intro h i x
    rw [h]
    simpa using expense_bound tie (update b i x) i (c i)

end
end Vohra.Introduction
