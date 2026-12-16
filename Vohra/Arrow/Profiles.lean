module

public import Vohra.Arrow.Program
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section

namespace Vohra.Arrow

variable {A I : Type} {x y z : A}

section
variable [LinearOrder A]

/-- Put a and b first in that order, breaking ties in the tail by a fixed order. -/
def firstTwo (a b : A) : Ranking A :=
  let f (c : A) := toLex ((if c = a then 0 else if c = b then 1 else 2 : ℕ), c)
  { pref := fun x y => f x < f y
    irrefl := fun _ => lt_irrefl _
    trans := fun h k => lt_trans h k
    total := by
      intro x y h
      have e : f x ≠ f y := fun k => h (congrArg (fun t => (ofLex t).2) k)
      exact lt_or_gt_of_ne e }

theorem firstTwo_pref (e : x ≠ y) : (firstTwo x y).pref x y := by
  simp [firstTwo, Prod.Lex.toLex_lt_toLex, e.symm]

end

theorem pair_profile (h : x ≠ y) (S : Set I) :
    ∃ P : I → Ranking A, votes id P x y = S := by
  classical
  let : LinearOrder A := linearOrderOfSTO WellOrderingRel
  refine ⟨fun i => if i ∈ S then firstTwo x y else firstTwo y x, Set.ext fun i => ?_⟩
  by_cases k : i ∈ S
  · simp [votes, k, firstTwo_pref h]
  · simp [votes, k, (firstTwo y x).asymm (firstTwo_pref h.symm)]

/-- With all strict rankings allowed and distinct x, y and z, prescribed voter sets for x over
y, y over z and x over z can occur together if the third contains the intersection of the
first two and lies inside their union. -/
theorem triple_profile (e : x ≠ y) (f : y ≠ z) (g : x ≠ z)
    {S T U : Set I} (lower : S ∩ T ⊆ U) (upper : U ⊆ S ∪ T) :
    ∃ P : I → Ranking A, votes id P x y = S ∧ votes id P y z = T ∧ votes id P x z = U := by
  classical
  let : LinearOrder A := linearOrderOfSTO WellOrderingRel
  have one (i : I) : ∃ r : Ranking A, (r.pref x y ↔ i ∈ S) ∧
      (r.pref y z ↔ i ∈ T) ∧ (r.pref x z ↔ i ∈ U) := by
    by_cases a : i ∈ S
    · by_cases c : i ∈ T
      · exact ⟨firstTwo x y, by simp [firstTwo, Prod.Lex.toLex_lt_toLex,
          e.symm, f.symm, g.symm, a, c, lower ⟨a, c⟩]⟩
      · by_cases u : i ∈ U
        · exact ⟨firstTwo x z, by simp [firstTwo, Prod.Lex.toLex_lt_toLex,
            e.symm, g.symm, f, a, c, u]⟩
        · exact ⟨firstTwo z x, by simp [firstTwo, Prod.Lex.toLex_lt_toLex,
            e.symm, g, f, a, c, u]⟩
    · by_cases c : i ∈ T
      · by_cases u : i ∈ U
        · exact ⟨firstTwo y x, by simp [firstTwo, Prod.Lex.toLex_lt_toLex,
            e, g.symm, f.symm, a, c, u]⟩
        · exact ⟨firstTwo y z, by simp [firstTwo, Prod.Lex.toLex_lt_toLex,
            e, g, f.symm, a, c, u]⟩
      · have u : i ∉ U := fun k => (upper k).elim a c
        exact ⟨firstTwo z y, by simp [firstTwo, Prod.Lex.toLex_lt_toLex, e, g, f, a, c, u]⟩
  choose P hP using one
  exact ⟨P, Set.ext fun i => (hP i).1, Set.ext fun i => (hP i).2.1, Set.ext fun i => (hP i).2.2⟩

variable {d : Decisions I A}

theorem IP.full (h : IP id d) (e : x ≠ y) : d x y Set.univ = 1 := by
  obtain ⟨P, a⟩ := pair_profile e (Set.univ : Set I)
  rw [← a]
  apply h.unanimous P x y e
  intro i
  show i ∈ votes id P x y
  rw [a]
  trivial

theorem IP.opposite (h : IP id d) (e : x ≠ y) (S : Set I) :
    d x y S + d y x Sᶜ = 1 := by
  obtain ⟨P, a⟩ := pair_profile e S
  simpa only [joint_id, votes_reverse id P e, a] using h.complement P x y e

theorem IP.compose (h : IP id d) (e : x ≠ y) (f : y ≠ z) (g : x ≠ z)
    {S T U : Set I} (lower : S ∩ T ⊆ U) (upper : U ⊆ S ∪ T)
    (a : d x y S = 1) (c : d y z T = 1) : d x z U = 1 := by
  obtain ⟨P, hS, hT, hU⟩ := triple_profile e f g lower upper
  have k := h.triangle P x y z e f g
  rw [joint_id] at k
  rw [hS, hT, votes_reverse id P g, hU, a, c] at k
  have := h.opposite g U
  omega

end Vohra.Arrow
