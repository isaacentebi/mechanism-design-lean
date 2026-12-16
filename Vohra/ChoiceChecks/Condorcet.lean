module

public import Vohra.ChoiceChecks.TwoVoters
public import Vohra.Arrow.Profiles
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace Vohra.ChoiceChecks.Condorcet
open Vohra.Arrow Finset

variable {I A : Type} [Fintype I]

open Classical in
noncomputable def size (S : Set I) := #{i | i ∈ S}

noncomputable def maj : Decisions I A :=
  fun _ _ S => if Fintype.card I < 2 * size S then 1 else 0

/-- With an odd number of voters, strict majority gives the full electorate a win and gives
exactly one of each pair of complementary coalitions a win. -/
theorem first_two (odd : ∃ k, Fintype.card I = 2 * k + 1) (x y : A) (S : Set I) :
    maj x y (Set.univ : Set I) = 1 ∧ maj x y S + maj y x Sᶜ = 1 := by
  classical
  obtain ⟨k, hk⟩ := odd
  have count : size S + size Sᶜ = Fintype.card I := by
    have other : size Sᶜ = #{i | i ∉ S} := by
      apply congrArg Finset.card
      ext i
      simp
    rw [other]
    exact card_filter_add_card_filter_not (s := univ) (fun i => i ∈ S)
  constructor
  · simp [maj, size, hk]
  · unfold maj
    split <;> split <;> omega

/-- The ballots in order are 012, 120 and 201, with the favorite listed first. -/
def ballot (i : Fin 3) : Ranking (Fin 3) :=
  if i = 0 then firstTwo 0 1 else if i = 1 then firstTwo 1 2 else firstTwo 2 0

/-- For the three cyclic strict ballots on three alternatives, the three majority decisions sum to
three. -/
theorem cycle :
    maj (A := Fin 3) 0 1 (votes id ballot 0 1) + maj (A := Fin 3) 1 2 (votes id ballot 1 2) +
      maj (A := Fin 3) 2 0 (votes id ballot 2 0) = 3 := by
  have win (x y i j : Fin 3) (e : i ≠ j) (a : (ballot i).pref x y)
      (b : (ballot j).pref x y) : maj x y (votes id ballot x y) = 1 := by
    classical
    have le : #{i, j} ≤ size (votes id ballot x y) := by
      unfold size
      apply card_le_card
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, a⟩
      · exact mem_filter.mpr ⟨mem_univ _, b⟩
    rw [card_pair e] at le
    unfold maj
    rw [Fintype.card_fin, ite_eq_left (by omega)]
  rw [win 0 1 0 2 (by decide), win 1 2 0 1 (by decide), win 2 0 1 2 (by decide)] <;>
    simp [ballot, firstTwo, Prod.Lex.toLex_lt_toLex]

/-- With three voters and unrestricted strict rankings of three alternatives, majority voting
violates the integer program's cycle constraint. -/
theorem fails : ¬IP id (maj : Decisions (Fin 3) (Fin 3)) := by
  intro h
  have k := h.triangle ballot 0 1 2 (by decide) (by decide) (by decide)
  rw [joint_id, cycle] at k
  omega

/-- For three voters and unrestricted strict rankings of three alternatives, majority satisfies
all four decisiveness inequalities and the page 9 conditions while violating (2.3). -/
theorem short_insufficient :
    Reduced id (maj : Decisions (Fin 3) (Fin 3)) ∧
    ¬ Printed id (maj : Decisions (Fin 3) (Fin 3)) := by
  let : Nonempty (Ranking (Fin 3)) := ⟨ballot 0⟩
  have odd : ∃ k, Fintype.card (Fin 3) = 2 * k + 1 := ⟨1, by decide⟩
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun h => fails h.toIP⟩
  · intro x y _
    exact (first_two odd x y ∅).1
  · intro x y e all
    exact False.elim ((firstTwo y x).asymm (firstTwo_pref e.symm) (all _))
  · intro x y _ _ S
    exact (first_two odd x y S).2
  · intro _ _ _ _ _ _ _ _ _ _
    exact ⟨le_rfl, le_rfl⟩
  · intro _ _ _ _ _ _ _
    unfold maj
    split <;> decide

end Vohra.ChoiceChecks.Condorcet
