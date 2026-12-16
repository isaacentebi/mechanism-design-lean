module

public import Vohra.Arrow.Choice

@[expose] public section

namespace Vohra.Arrow.Choice

open Classical
noncomputable section

/-- A majority of three strict votes on two alternatives. -/
def majority : Rule (Fin 3) Bool := fun P =>
  if ∃ i j, i ≠ j ∧ (P i).pref true false ∧ (P j).pref true false then true else false

theorem majority_true (P : Profile (Fin 3) Bool) :
    majority P = true ↔ ∃ i j, i ≠ j ∧ (P i).pref true false ∧ (P j).pref true false := by
  simp [majority]

theorem majority_pareto : Pareto majority := by
  intro P x y e all
  cases x <;> cases y
  · contradiction
  · intro h
    obtain ⟨i, _, _, a, _⟩ := (majority_true _).mp h
    exact (P i).asymm (all i) a
  · rw [(majority_true P).mpr ⟨0, 1, by decide, all _, all _⟩]
    decide
  · contradiction

private theorem preserve_vote {P Q : Profile (Fin 3) Bool} {i : Fin 3}
    (h : ∀ j, j ≠ i → P j = Q j) (k : (P i).pref true false → (Q i).pref true false)
    (w : majority P = true) : majority Q = true := by
  have move (j : Fin 3) (a : (P j).pref true false) : (Q j).pref true false := by
    by_cases e : j = i
    · subst j
      exact k a
    · rwa [← h _ e]
  obtain ⟨a, b, d, x, y⟩ := (majority_true _).mp w
  exact (majority_true _).mpr ⟨a, b, d, move _ x, move _ y⟩

theorem majority_honest : StrategyProof majority := by
  intro P Q i h k
  cases a : majority P <;> cases b : majority Q <;> rw [a, b] at k
  · exact (P i).irrefl _ k
  · have t := preserve_vote (fun j e => (h j e).symm) (fun _ => k) b
    exact Bool.false_ne_true (a.symm.trans t)
  · have t := preserve_vote h (fun u => False.elim ((P i).asymm k u)) a
    exact Bool.false_ne_true (b.symm.trans t)
  · exact (P i).irrefl _ k

/-- For three voters allowed any strict ranking of two alternatives, majority voting respects
unanimity, keeps any winner who loses no supporters, gives no voter a profitable unilateral
lie and gives no voter their favorite on every profile. -/
theorem two_alternatives :
    Pareto majority ∧ StrategyProof majority ∧ Positive majority ∧ ¬Dictator majority := by
  refine ⟨majority_pareto, majority_honest, strategyproof_positive majority_honest, ?_⟩
  rintro ⟨i, hi⟩
  let P : Profile (Fin 3) Bool := fun j =>
    if j = i then firstTwo true false else firstTwo false true
  have win : majority P = false := by
    by_contra e
    obtain ⟨a, b, ne, u, v⟩ := (majority_true P).mp (by simpa using e)
    have only (j : Fin 3) (p : (P j).pref true false) : j = i := by
      by_contra h
      rw [show P j = firstTwo false true by simp [P, h]] at p
      exact (firstTwo false true).asymm (firstTwo_pref (by decide)) p
    exact ne ((only _ u).trans (only _ v).symm)
  have := hi P true (by simp [win])
  rw [win, show P i = firstTwo true false by simp [P]] at this
  exact (firstTwo true false).asymm (firstTwo_pref (by decide)) this

end
end Vohra.Arrow.Choice
