module

public import Vohra.Arrow.TopPair

@[expose] public section

/-! Pages 15–17. The exclusion decision quantifies over all profiles with a
given split. A single ballot profile suffices when both alternatives are at
the top for every voter. -/

namespace Vohra.ChoiceChecks
open Vohra.Arrow Vohra.Arrow.Choice

variable {A I R : Type} {x y : A} {S : Set I}

/-- No alternative unanimously beaten at an admissible profile may be chosen. -/
def ParetoOn (b : R → Ranking A) (f : (I → R) → A) :=
  ∀ P x y, x ≠ y → (∀ i, (b (P i)).pref x y) → f P ≠ y

/-- A winner survives changes of admissible ballots that preserve every comparison in its favor.
-/
def MonotoneOn (b : R → Ranking A) (f : (I → R) → A) :=
  ∀ P Q, (∀ i y, (b (P i)).pref (f P) y → (b (Q i)).pref (f P) y) → f Q = f P

open Classical in
/-- The decision g in (2.9) records that y never wins on the specified split of a distinct pair.
-/
noncomputable def excludedDecision (b : R → Ranking A) (f : (I → R) → A) : Decisions I A :=
  fun x y S => if x ≠ y ∧ ∀ P, votes b P x y = S → f P ≠ y then 1 else 0

section Common
variable {b : R → Ranking A} {f : (I → R) → A} {P : I → R}

private theorem winner (hp : ParetoOn b f) (top : TopPair S x y (joint b P)) :
    f P = x ∨ f P = y := by
  by_contra! outside
  exact hp P x (f P) outside.1.symm
    (fun i => top.1 i x (by simp) _ (by simp [outside.1, outside.2])) rfl

/-- For a Pareto and monotone rule on a common strict domain, if all voters put distinct x and y
first and second in either order, x wins exactly when y never wins on the same split. -/
theorem top_pair_iff (hp : ParetoOn b f) (hm : MonotoneOn b f) (e : x ≠ y)
    (top : TopPair S x y (joint b P)) :
    f P = x ↔ ∀ Q, votes b Q x y = S → f Q ≠ y := by
  have split : votes b P x y = S := top.2
  constructor
  · intro win Q eq w
    have same : votes b Q y x = votes b P y x := by
      rw [votes_reverse b Q e, votes_reverse b P e, split, eq]
    have unchanged : f P = f Q := by
      apply hm Q P
      rw [w]
      intro i z a
      by_cases zx : z = x
      · subst z
        exact (Set.ext_iff.mp same i).mp a
      have zy : z ≠ y := by rintro rfl; exact (b (Q i)).irrefl _ a
      exact top.1 i y (by simp) z (by simp [zx, zy])
    exact e (win.symm.trans (unchanged.trans w))
  intro no
  exact (winner hp top).resolve_right (no P split)

/-- On any common strict domain, a Pareto and monotone choice rule satisfies (2.9) for every split
of two distinct alternatives realized with that pair at the top of every ballot. -/
theorem top_pair_complement (hp : ParetoOn b f) (hm : MonotoneOn b f) (e : x ≠ y)
    (top : TopPair S x y (joint b P)) :
    excludedDecision b f x y S + excludedDecision b f y x Sᶜ = 1 := by
  have rev : TopPair Sᶜ y x (joint b P) := by
    constructor
    · rw [Set.pair_comm]
      exact top.1
    rw [votes_reverse id _ e, top.2]
  rcases winner hp top with w | w <;>
    simp [excludedDecision, e, e.symm, ← top_pair_iff hp hm e top,
      ← top_pair_iff hp hm e.symm rev, w]

end Common

section Unrestricted
variable {P : Profile I A} {f : Rule I A}

/-- For an unrestricted Pareto choice rule whose distinct winners cannot have the same
head-to-head split, x beats distinct y exactly when y never wins on that split. -/
theorem excluded_iff (hp : Pareto f) (hc : Coherent f) (e : x ≠ y) :
    Beats f P x y ↔ ∀ Q, votes id Q x y = votes id P x y → f Q ≠ y := by
  constructor
  · intro a Q h w
    exact a.asymm hc ⟨e.symm, Q, w, by rw [votes_reverse id Q e, votes_reverse id P e, h]⟩
  intro no
  rcases beats_total hp P e with a | ⟨_, Q, w, h⟩
  · exact a
  exact False.elim (no Q (by rw [votes_reverse id Q e.symm, votes_reverse id P e.symm, h]) w)

/-- For an unrestricted Pareto choice rule whose distinct winners cannot have the same
head-to-head split, x beats distinct y exactly when x wins once with the same split and both at
the top. -/
theorem top_iff (hp : Pareto f) (hc : Coherent f) (e : x ≠ y) :
    Beats f P x y ↔ ∃ Q, TopPair (votes id P x y) x y Q ∧ f Q = x := by
  constructor
  · intro a
    let s : Set A := {x,y}
    have left : x ∈ s := by simp [s]
    have right : y ∈ s := by simp [s]
    have eq := raise_votes P left right
    refine ⟨raise s P, ⟨raise_above s P, eq⟩, ?_⟩
    have pair : f (raise s P) = x ∨ f (raise s P) = y :=
      hp.above ⟨_, left⟩ (raise_above s P)
    exact pair.resolve_right ((excluded_iff hp hc e).mp a _ eq)
  rintro ⟨Q, ⟨_,h⟩, w⟩
  exact ⟨e, Q, w, h⟩

/-- On unrestricted strict profiles a Pareto and monotone rule gives the same decisions by
universal exclusion and by winning once with the pair at the top. -/
theorem exclusion_eq_pair (hp : Pareto f) (hm : Positive f) :
    excludedDecision id f = pairDecision f := by
  classical
  funext x y S
  by_cases e : x = y
  · simp [excludedDecision, pairDecision, e]
  obtain ⟨P, rfl⟩ := pair_profile e S
  simp only [excludedDecision, pairDecision,
    ← excluded_iff hp hm.coherent e, ← top_iff hp hm.coherent e]

/-- On unrestricted strict profiles, the exclusion decisions of any Pareto and monotone choice
rule satisfy all the integer constraints including the cycle inequalities. -/
theorem exclusion_program (hp : Pareto f) (hm : Positive f) :
    IP id (excludedDecision id f) := by
  classical
  have h := ranking_arrovian hp hm.coherent
  have eq : excludedDecision id f = Domain.encode (joint id) (ranking hp hm.coherent) := by
    funext x y S
    by_cases e : x = y
    · subst y
      simp [excludedDecision, Domain.encode, ranking, Beats]
    obtain ⟨P, rfl⟩ := pair_profile e S
    have enc := Domain.encode_eq h P x y
    rw [joint_id] at enc
    rw [enc]
    simp [ranking, excluded_iff hp hm.coherent e, excludedDecision, e]
  rw [eq]
  exact h.toIP.1

/-- For unrestricted strict rankings, Pareto and monotonicity imply (2.9) for every distinct pair
and every coalition. -/
theorem exclusion_complement (hp : Pareto f) (hm : Positive f) (e : x ≠ y) (S : Set I) :
    excludedDecision id f x y S + excludedDecision id f y x Sᶜ = 1 :=
  (exclusion_program hp hm).opposite e S

/-- For any unrestricted Pareto rule and any split on distinct x and y, every third alternative
can win on some profile realizing that split. -/
theorem third_winner (hp : Pareto f) {z : A} (e : x ≠ y) (a : x ≠ z) (b : y ≠ z)
    (S : Set I) : ∃ P, votes id P x y = S ∧ f P = z := by
  obtain ⟨R, rfl⟩ := pair_profile e S
  refine ⟨raise {z} R, ?_, hp.above (s := {z}) (by simp) (raise_above {z} R)⟩
  ext i
  simp [votes, raise, Ranking.raise, a, b]

/-- For every Pareto rule on all strict rankings of three alternatives, two profiles can agree
unanimously on 1 above 0 while one elects 2 and the other elects 1. -/
theorem not_selected_once {f : Rule I (Fin 3)} (hp : Pareto f) :
    ∃ P Q, votes id P 0 1 = ∅ ∧ votes id Q 0 1 = ∅ ∧ f P = 2 ∧ f Q = 1 := by
  obtain ⟨P, split, wins⟩ := third_winner hp (x := 0) (y := 1) (z := 2)
    (by decide) (by decide) (by decide) ∅
  refine ⟨P, raise {1} P, split, ?_, wins, hp.above (s := {1}) (by simp) (raise_above {1} P)⟩
  ext i
  simp [votes, raise, Ranking.raise]

end Unrestricted
end Vohra.ChoiceChecks
