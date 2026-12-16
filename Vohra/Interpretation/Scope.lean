module

public import Vohra.BayesMeasure.Profiles
public import Vohra.IC.Bayesian

@[expose] public section

/-! Footnote 1 on page 38 permits a different report space for each agent.
Sections 4.2 and 4.6 treat different information available at the time of a report. -/

namespace Vohra.Interpretation
open IC Network
attribute [local instance] Network.complete
noncomputable section

section
open BayesMeasure.Profiles
variable {I A : Type} {T : I → Type} [DecidableEq I]

def ownTable (v : ∀ i, T i → A → ℝ) (g : Profile T → A) (i : I) (s : Others T i) :
    Table (T i) ℝ := fun t r => v i t (g (join i r s))

/-- For any agents with possibly different type spaces and payoff equal to private value
minus a real bill, profile bills making honesty weakly dominant exist exactly when every
agent’s finite cycles of own reports have nonnegative total gross loss at each fixed list
of rival reports. -/
theorem different_types (v : ∀ i, T i → A → ℝ) (g : Profile T → A) :
    (∃ P : I → Profile T → ℝ, ∀ i s, Honest (ownTable v g i s) (fun r => P i (join i r s))) ↔
      ∀ i s, NoNegative (arc (ownTable v g i s)) := by
  constructor
  · rintro ⟨P,hP⟩ i s
    exact (rochet _).mp ⟨_,hP i s⟩
  · intro h
    choose p hp using fun i s => (rochet _).mpr (h i s)
    refine ⟨fun i r => p i (fun j => r j.val) (r i), fun i s => ?_⟩
    simpa only [join_self, join_other] using hp i s

end

namespace Information

variable {S T W : Type} [Fintype W] [Fintype S]
  (mass : S → W → ℝ) (u : T → T → W → ℝ)

/-- The joint weight of a clue and hidden state already includes how often that clue occurs. -/
def contribution (t r : T) (s : S) : ℝ :=
  ∑ w, mass s w * (u t r w - u t t w)

def gain (t : T) (policy : S → T) : ℝ :=
  ∑ s, contribution mass u t (policy s) s

/-- For a fixed true type, finite hidden states and finite clues, truth beats or ties every
clue-dependent report in the weighted total exactly when no fixed report gains on the joint
weights of any one clue, even if some clues have zero probability. -/
theorem conditional (t : T) :
    (∀ policy, gain mass u t policy ≤ 0) ↔ ∀ s r, contribution mass u t r s ≤ 0 := by
  classical
  constructor
  · intro h s r
    have hs := h (fun x => if x = s then r else t)
    rw [gain, Finset.sum_eq_single s] at hs
    · simpa only [ite_true] using hs
    · intro x _ hx
      simp [contribution, hx]
    · simp
  · intro h policy
    exact Finset.sum_nonpos (fun s _ => h s (policy s))

/-- With finite clues and hidden states and nonnegative joint weights, if changing a
report never helps at any fixed state, no strategy choosing a bid after a clue can improve
the weighted payoff, even when clues and states are dependent. -/
theorem known_state (t : T) (nonneg : ∀ s w, 0 ≤ mass s w)
    (dom : ∀ r w, u t r w ≤ u t t w) (policy : S → T) :
    gain mass u t policy ≤ 0 := by
  apply (conditional mass u t).mpr _ policy
  exact fun s r => Finset.sum_nonpos (fun w _ =>
    mul_nonpos_of_nonneg_of_nonpos (nonneg s w) (sub_nonpos.mpr (dom r w)))

/-- If a finite clue experiment is replaced by a single bid before any clue,
the no-gain test for value less payment under the marginal state weights is
exactly the test against every constant bidding strategy in the original experiment. -/
theorem ignore_clue (v : T → T → W → ℝ) (p : T → W → ℝ) :
    Bayesian (fun w => ∑ s, mass s w) v p ↔
      ∀ t r, gain mass (fun a b w => v a b w - p b w) t (fun _ => r) ≤ 0 := by
  unfold Bayesian
  refine forall_congr' fun t => forall_congr' fun r => ?_
  rw [← sub_nonpos, ← Finset.sum_sub_distrib]
  unfold gain contribution
  rw [Finset.sum_comm (f := fun s w => mass s w * _)]
  simp only [← mul_sub, ← Finset.sum_mul]

end Information

end
end Vohra.Interpretation
