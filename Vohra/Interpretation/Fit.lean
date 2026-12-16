module

public import Vohra.Regret.Report

@[expose] public section

/-! A conditional interpretation of the checks in Chapters 4 and 5.
An action can mean an entire policy with all its future consequences.
The payoff comparisons must all be made with the same information.
Nothing here infers a payoff or an error bound from observations. -/

namespace Vohra.Interpretation
open Profiles Regret
noncomputable section

variable {A B : Type} {x y u v e : ℝ}

/-- If two payoffs each have absolute error at most e, the gain from switching lies
within 2e of the estimated gain, regardless of how the errors are related. -/
theorem gain_bounds (hx : |u - x| ≤ e) (hy : |v - y| ≤ e) :
    y - x - 2*e ≤ v - u ∧ v - u ≤ y - x + 2*e := by
  rw [abs_le] at hx hy
  constructor <;> linarith

/-- If each feasible action's payoff may vary independently anywhere in its closed error
interval, the chosen action stays weakly optimal in every such table exactly when its lower
endpoint is at least every other action's upper endpoint. -/
theorem robust_iff (f δ : A → ℝ) (hδ : ∀ a, 0 ≤ δ a) (a : A) :
    (∀ g : A → ℝ, (∀ b, |g b - f b| ≤ δ b) → ∀ b, g b ≤ g a) ↔
      ∀ b, b ≠ a → f b + δ b ≤ f a - δ a := by
  classical
  constructor
  · intro h b hb
    let g (c : A) := if c = a then f c - δ c else f c + δ c
    have fit : ∀ c, |g c - f c| ≤ δ c := by
      intro c
      rw [abs_le]
      unfold g
      split <;> constructor <;> linarith [hδ c]
    simpa [g, hb] using h g fit b
  · intro h g fit b
    by_cases hb : b = a
    · exact le_of_eq (congrArg g hb)
    linarith [abs_le.mp (fit a), abs_le.mp (fit b), h b hb]

/-- If the model represents the chosen action within e, every feasible alternative has
a representative within e, and the model bounds every gain by k, no feasible change can
improve the payoff by more than k + 2e. -/
theorem cover_bound (actual : A → ℝ) (model : B → ℝ) (a : A) (b : B) {k : ℝ}
    (chosen : |actual a - model b| ≤ e)
    (covered : ∀ c, ∃ d, |actual c - model d| ≤ e)
    (bound : ∀ d, model d - model b ≤ k) :
    ∀ c, actual c - actual a ≤ k + 2*e := by
  intro c
  obtain ⟨d,hd⟩ := covered c
  exact (gain_bounds chosen hd).2.trans (add_le_add (bound d) le_rfl)

/-- If two feasible actions have payoffs within e of a model's two predictions, a predicted
gain strictly above 2e is a profitable switch even without a model of the other actions. -/
theorem witness (hx : |u - x| ≤ e) (hy : |v - y| ≤ e) (h : 2*e < y - x) : u < v := by
  linarith [(gain_bounds hx hy).1]

variable {m n k : ℕ} (M : Market m n k) (p : Charges m n)

/-- At any fixed profile of a finite rational market, if the honest payoff and each
available move's payoff match the honest bid and some checked bid respectively within e,
no move gains more than the checker's largest gain across all profiles plus 2e. -/
theorem checker_bound (i : Fin m) (r : Profile m n) (actual : A → ℝ) (a : A)
    (chosen : |actual a - (payoff M p i r (r i) : ℝ)| ≤ e)
    (covered : ∀ c, ∃ d, |actual c - (payoff M p i r d : ℝ)| ≤ e) :
    ∀ c, actual c - actual a ≤ (profileGain M p (worstProfile M p) : ℝ) + 2*e := by
  refine cover_bound actual (fun d => (payoff M p i r d : ℝ)) a (r i) chosen covered ?_
  intro d
  exact_mod_cast le_worstProfile M p i r d

/-- If a finite rational market passes all checks and the honest payoff at a profile
is within e of the model, leaving for a known zero payoff can add at most e. -/
theorem exit_bound (ok : (Full.grade M p).passes = true) (i : Fin m) (r : Profile m n)
    (fit : |u - (payoff M p i r (r i) : ℝ)| ≤ e) : 0 - u ≤ e := by
  have hp := ((Full.grade_correct M p).mp ok).2.1 i r
  rw [payoff_self, Rat.cast_sub] at fit
  unfold Market.realValue realCharges at hp
  linarith [abs_le.mp fit]

/-- If a finite rational market passes all checks, its selected outcome's total value is
within e of the modeled total and every feasible alternative has a modeled total within e,
changing the outcome can raise total value by at most 2e at that profile. -/
theorem welfare_bound (ok : (Full.grade M p).passes = true) (r : Profile m n)
    (actual : A → ℝ) (a : A)
    (chosen : |actual a - Efficiency.welfare M.realValue r (M.give r)| ≤ e)
    (covered : ∀ c, ∃ d, |actual c - Efficiency.welfare M.realValue r d| ≤ e) :
    ∀ c, actual c - actual a ≤ 2*e := by
  have he := ((Full.grade_correct M p).mp ok).2.2 r
  simpa only [zero_add] using cover_bound (k := 0) actual (Efficiency.welfare M.realValue r)
    a (M.give r) chosen covered (fun d => sub_nonpos.mpr (he d))

end
end Vohra.Interpretation
