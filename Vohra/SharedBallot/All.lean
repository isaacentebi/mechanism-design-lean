module

public import Vohra.Arrow.Candidacy
public import Vohra.ChoiceChecks.Bridge
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Page 18, dropping disjointness. Here a candidate who votes has one
ranking for both roles. We check the four stated conditions on this reading.
Vohra.Arrow.Choice.Stable allows the voter ballots to vary independently
of each candidate's ranking. -/

namespace Vohra.SharedBallot
open Vohra.Arrow Vohra.ChoiceChecks Finset

abbrev Person := Fin 5
abbrev Candidate := Fin 3
abbrev Profile := Person → Ranking Candidate
abbrev Field := {S : Finset Candidate // S.Nonempty}
abbrev Rule := Field → Profile → Candidate

def person (c : Candidate) : Person := ⟨c.val, by omega⟩
def voters : Finset Person := {0, 3, 4}

/-- Candidates 0, 1 and 2 and voters 0, 3 and 4 form two groups of three with only person 0
in both. -/
theorem participants :
    (univ.image person).card = 3 ∧ voters.card = 3 ∧ univ.image person ∩ voters = {0} := by
  decide

/-- Each person has one strict ranking, and each candidate ranks themselves first. -/
def Admissible (P : Profile) := ∀ c, Choice.Top (P (person c)) c

def full : Field := ⟨univ, ⟨0, mem_univ _⟩⟩

def without (c : Candidate) : Field :=
  ⟨univ.erase c, by
    by_cases h : c = 0
    · exact ⟨1, by simp [h]⟩
    exact ⟨0, by simp [Ne.symm h]⟩⟩

def Favorite (F : Field) (r : Ranking Candidate) (x : Candidate) :=
  x ∈ F.val ∧ ∀ y ∈ F.val, x ≠ y → r.pref x y

/-- Conditions 1–3 apply to every nonempty field and condition 4 compares the full field
with each single withdrawal, using the withdrawing person's own ranking. -/
structure Conditions (f : Rule) : Prop where
  eligible : ∀ F P, Admissible P → f F P ∈ F.val
  field : ∀ F P Q, Admissible P → Admissible Q →
    (∀ i, ∀ x ∈ F.val, ∀ y ∈ F.val, (P i).pref x y ↔ (Q i).pref x y) → f F P = f F Q
  electorate : ∀ F P Q, Admissible P → Admissible Q →
    (∀ i ∈ voters, P i = Q i) → f F P = f F Q
  unanimous : ∀ F P, Admissible P → ∀ x, (∀ i ∈ voters, Favorite F (P i) x) → f F P = x
  stable : ∀ P, Admissible P → ∀ c, ¬ (P (person c)).pref (f (without c) P) (f full P)

/-- The same voter must get their favorite in the full field and after every single exit. -/
def Dictatorial (f : Rule) :=
  ∃ i ∈ voters, ∀ P, Admissible P → Favorite full (P i) (f full P) ∧
    ∀ c, Favorite (without c) (P i) (f (without c) P)

def chooser (F : Field) : Person := if 0 ∈ F.val then 0 else 3

/-- Voter 0 chooses whenever running and voter 3 chooses otherwise. -/
noncomputable def elect (F : Field) (P : Profile) : Candidate :=
  (exists_max_image F.val (rankValue (chooser F) (P (chooser F))) F.property).choose

private theorem isFavorite (F : Field) (P : Profile) :
    Favorite F (P (chooser F)) (elect F P) := by
  have h := (exists_max_image F.val (rankValue (chooser F) (P (chooser F)))
    F.property).choose_spec
  refine ⟨h.1, fun y hy e => ((P (chooser F)).total e).resolve_right (fun k => ?_)⟩
  exact (not_lt_of_ge (h.2 y hy)) ((represented (chooser F) _ _ _).mp k)

private theorem unique {F : Field} {r : Ranking Candidate} {x y : Candidate}
    (a : Favorite F r x) (b : Favorite F r y) : x = y := by
  by_contra e
  exact r.asymm (a.2 y b.1 e) (b.2 x a.1 (Ne.symm e))

private theorem eligibleChooser (F : Field) : chooser F ∈ voters := by
  unfold chooser
  split <;> decide

private theorem wins {F : Field} {P : Profile} (h : Admissible P) (hr : 0 ∈ F.val) :
    elect F P = 0 := by
  apply unique (isFavorite F P)
  rw [chooser, ite_eq_left hr]
  exact ⟨hr, fun _ _ e => h 0 _ e⟩

/-- With three candidates who rank themselves first and three voters sharing only person 0,
letting voter 0 choose whenever running and voter 3 otherwise selects an eligible winner
using only voters' comparisons within each nonempty field, honors unanimity there and lets
no candidate gain by withdrawing from the full field. -/
theorem conditions : Conditions elect := by
  constructor
  · exact fun F P _ => (isFavorite F P).1
  · intro F P Q _ _ h
    have a := isFavorite F P
    apply unique _ (isFavorite F Q)
    exact ⟨a.1, fun y hy e => (h _ _ a.1 _ hy).mp (a.2 y hy e)⟩
  · intro F P Q _ _ h
    have a := isFavorite F P
    rw [h _ (eligibleChooser F)] at a
    exact unique a (isFavorite F Q)
  · intro F P _ x h
    exact unique (isFavorite F P) (h _ (eligibleChooser F))
  · intro P h c
    rw [wins (F := full) h (mem_univ _)]
    by_cases hc : c = 0
    · subst c
      have ne : 0 ≠ elect (without 0) P :=
        (mem_erase.mp (isFavorite (without 0) P).1).1.symm
      exact (P (person 0)).asymm (h 0 _ ne)
    rw [wins h (mem_erase.mpr ⟨Ne.symm hc, mem_univ _⟩)]
    exact (P (person c)).irrefl _

def witness (i : Person) : Ranking Candidate :=
  if h : i.val < 3 then firstTwo ⟨i.val, h⟩ 1 else firstTwo 2 1

private theorem first (x y : Candidate) : Choice.Top (firstTwo x y) x := by
  intro z e
  simp [firstTwo, Prod.Lex.toLex_lt_toLex, e.symm]
  split <;> exact Or.inl (by decide)

/-- With voter 0 ranking 0 above 1 above 2, the other voters ranking 2 above 1 above 0
and all candidates ranking themselves first, the full winner is 0 and the winner after
0 leaves is 2, so no voter gets their favorite in both fields. -/
theorem split_winners :
    Admissible witness ∧ elect full witness = 0 ∧ elect (without 0) witness = 2 ∧
    ¬ ∃ i ∈ voters, Favorite full (witness i) 0 ∧ Favorite (without 0) (witness i) 2 := by
  have valid : Admissible witness := by
    intro c
    simpa [witness, person, c.isLt] using first c 1
  have top : Choice.Top (witness 3) 2 := first 2 1
  have third : Favorite (without 0) (witness 3) 2 :=
    ⟨by simp [without], fun _ _ e => top _ e⟩
  refine ⟨valid, wins valid (mem_univ _), unique (isFavorite _ _) third, ?_⟩
  rintro ⟨i, hi, a, b⟩
  simp only [voters, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have h : (witness 0).pref 1 2 := by
      simp [witness, firstTwo, Prod.Lex.toLex_lt_toLex]
    exact (witness 0).asymm h (b.2 1 (by simp [without]) (by decide))
  · exact (witness 3).asymm (top 0 (by decide)) (a.2 2 (mem_univ _) (by decide))
  · exact (witness 4).asymm (first 2 1 0 (by decide)) (a.2 2 (mem_univ _) (by decide))

/-- With candidates 0, 1 and 2 ranking themselves first and voters 0, 3 and 4 using one
strict ranking per person, the four conditions on page 18 hold for this rule although
no fixed voter gets their favorite both in the full field and after every single withdrawal. -/
theorem counterexample : Conditions elect ∧ ¬ Dictatorial elect := by
  refine ⟨conditions, ?_⟩
  rintro ⟨i, hi, h⟩
  obtain ⟨valid, all, exit, no⟩ := split_winners
  obtain ⟨a, b⟩ := h witness valid
  exact no ⟨i, hi, all ▸ a, exit ▸ b 0⟩

end Vohra.SharedBallot
