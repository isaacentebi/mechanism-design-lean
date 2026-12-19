module

public import Vohra.Forecast.Scores
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! The forecaster's private type is a belief about an external binary event.
The outcome selected by a report is that report itself. The feasible outcomes
are the listed reports. The score is a value here, so the welfare test simply
asks whether the truthful report has maximal expected score in each row. -/

namespace Vohra.Forecast

open Profiles Regret
variable {n : ℕ} (rule : Rule) (v : Fin n → ℚ) (outside fee : ℚ)

/-- One risk-neutral forecaster, with all utilities measured above the outside option. -/
def market : Market 1 n n where
  value _ t a := expected rule (v t) (v a) - outside
  give r := r 0

/-- A fixed fee, possibly negative, independent of the forecast. -/
def entry (amount : ℚ) : Charges 1 n := fun _ _ => amount

/-- For one forecaster on a rational grid facing a fixed entry fee, the checker’s
payoff from a report is its expected reward for the external event under the
forecaster’s own belief, less the outside payoff and the fee. -/
theorem payoff_eq (i : Fin 1) (r : Profile 1 n) (s : Fin n) :
    payoff (market rule v outside) (entry fee) i r s =
      expected rule (v (r i)) (v s) - outside - fee := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [payoff, market, entry]

/-- For a risk-neutral forecaster of an external binary event whose beliefs and
reports use the same finite rational grid, the checker finds no profitable lie at
a fixed fee and outside payoff exactly when each truthful report maximizes expected reward. -/
theorem honest_iff :
    (Full.grade (market rule v outside) (entry fee)).lie = none ↔
      ∀ t s, expected rule (v t) (v s) ≤ expected rule (v t) (v t) := by
  rw [Full.grade, worstProfile_none_iff]
  simp only [payoff_eq, sub_le_sub_iff_right]
  exact ⟨fun h t s => h 0 (fun _ => t) s, fun h i r s => h (r i) s⟩

/-- For a risk-neutral forecaster of an external binary event with a common finite
rational grid of beliefs and reports, participation at a fixed fee passes exactly
when every truthful expected score covers that fee plus the outside payoff. -/
theorem participation_iff :
    (Full.grade (market rule v outside) (entry fee)).exit = none ↔
      ∀ t, outside + fee ≤ expected rule (v t) (v t) := by
  rw [Full.grade, refusal_iff]
  constructor
  · intro h t
    have le := h 0 (fun _ => t)
    change 0 ≤ ((↑(expected rule (v t) (v t) - outside) : ℝ) - ↑fee) at le
    rw [← Rat.cast_sub, Rat.cast_nonneg] at le
    linarith [le]
  · intro h i r
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change 0 ≤ ((↑(expected rule (v (r 0)) (v (r 0)) - outside) : ℝ) - ↑fee)
    rw [← Rat.cast_sub, Rat.cast_nonneg]
    linarith [h (r 0)]

/-- When the only outcomes are forecasts on the same finite rational grid as
beliefs, one forecaster’s expected score is the only value and the fee and outside
payoff are constant, the efficiency and honesty checks agree. -/
theorem efficiency_iff :
    (Full.grade (market rule v outside) (entry fee)).improvement = none ↔
      (Full.grade (market rule v outside) (entry fee)).lie = none := by
  rw [honest_iff, Full.grade, inefficient_iff]
  simp only [Efficiency.Efficient, ← total_real, Rat.cast_le, total, Fin.sum_univ_one, market,
    sub_le_sub_iff_right]
  exact ⟨fun h t s => h (fun _ => t) s, fun h r s => h (r 0) s⟩

/-- For one risk-neutral forecaster of an external binary event with expected score
as the only value, all three checks on the finite rational grid pass exactly when
every truthful report maximizes expected score and covers entry plus the outside payoff. -/
theorem passes_iff :
    (Full.grade (market rule v outside) (entry fee)).passes = true ↔
      (∀ t s, expected rule (v t) (v s) ≤ expected rule (v t) (v t)) ∧
      ∀ t, outside + fee ≤ expected rule (v t) (v t) := by
  simp only [Report.passes, Bool.and_eq_true, Option.isNone_iff_eq_none, efficiency_iff,
    honest_iff, participation_iff]
  tauto

/-- On any common finite rational grid for one risk-neutral forecaster’s beliefs
and reports about an external event, Brier scoring at a fixed fee and outside
payoff admits no profitable lie. -/
theorem brier_honest :
    (Full.grade (market .brier v outside) (entry fee)).lie = none := by
  rw [honest_iff]
  intro t s
  rw [← sub_nonneg, brier_loss]
  exact sq_nonneg _

/-- On a common finite rational grid for one risk-neutral forecaster of an external
event at a fixed fee and outside payoff, linear scoring passes honesty exactly when
every belief below half is a smallest grid point and every belief above half is a largest. -/
theorem linear_honest_iff :
    (Full.grade (market .linear v outside) (entry fee)).lie = none ↔
      ∀ t, (v t < 1/2 → ∀ s, v t ≤ v s) ∧ (1/2 < v t → ∀ s, v s ≤ v t) := by
  rw [honest_iff]
  constructor
  · intro h t
    exact ⟨fun lo s => le_of_not_gt fun lt =>
      (h t s).not_gt ((linear_improves _ _).mpr (.inr ⟨lo,lt⟩)),
      fun hi s => le_of_not_gt fun gt =>
      (h t s).not_gt ((linear_improves _ _).mpr (.inl ⟨hi,gt⟩))⟩
  · intro h t s
    apply le_of_not_gt
    rw [linear_improves]
    exact fun
      | .inl ⟨hi,gt⟩ => ((h t).2 hi s).not_gt gt
      | .inr ⟨lo,lt⟩ => ((h t).1 lo s).not_gt lt

/-- With one risk-neutral forecaster on a common finite rational grid and
confidence-only rewards, any fees depending solely on the report make truth
weakly optimal exactly when every report has identical net reward. -/
theorem confidence_fees_iff (charge : Fin n → ℚ) :
    (Full.grade (market .confidence v outside) (fun _ r => charge (r 0))).lie = none ↔
      ∀ a b, v a - charge a = v b - charge b := by
  rw [Full.grade, worstProfile_none_iff]
  have pay (i : Fin 1) (r : Profile 1 n) (s : Fin n) :
      payoff (market .confidence v outside) (fun _ r => charge (r 0)) i r s =
        v s - charge s - outside := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [payoff, market, confidence_expected]
    ring
  simp only [pay, sub_le_sub_iff_right]
  exact ⟨fun h a b => le_antisymm (h 0 (fun _ => b) a) (h 0 (fun _ => a) b),
    fun h i r s => (h s (r i)).le⟩

/-- For one risk-neutral forecaster on a common finite rational grid at a fixed
fee and outside payoff, confidence-only scoring passes honesty exactly when all
the listed probabilities coincide. -/
theorem confidence_honest_iff :
    (Full.grade (market .confidence v outside) (entry fee)).lie = none ↔
      ∀ a b, v a = v b := by
  rw [honest_iff]
  simp only [confidence_expected]
  exact ⟨fun h a b => le_antisymm (h b a) (h a b), fun h a b => (h b a).le⟩

end Vohra.Forecast
