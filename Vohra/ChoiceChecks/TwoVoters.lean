module

public import Vohra.ChoiceChecks.Decisions

@[expose] public section

namespace Vohra.ChoiceChecks
open Vohra.Arrow

variable {I A R : Type} {b : R → Ranking A} {x y z : A} {p : R}

/-- For all combinations of strict ballots from one set permitting x above y above z, if
decisions by pair and supporters respect unanimity, pick one side per pair and avoid three-way
cycles, giving 0 for empty support, 1 for full support and using any forced order for
remaining groups gives both transitivity bounds (2.6) and (2.7) for every group. -/
theorem printed_triangle {d : Decisions I A} (h : IP b d)
    (a : (b p).pref x y) (c : (b p).pref y z) (S : Set I) :
    printed b d x y S + printed b d y z S ≤ 1 + printed b d x z S ∧
    printed b d z x S ≤ printed b d z y S + printed b d y x S := by
  classical
  by_cases e : S = ∅
  · simp [printed, e]
  by_cases t : S = Set.univ
  · simp only [printed, ite_eq_right e, ite_eq_left t]
    decide
  simpa only [printed, ite_eq_right e, ite_eq_right t] using decisiveness_triangle h a c S

/-- The page 9 conditions and (2.4)–(2.7) on the original entries of one decision table. -/
structure Reduced (b : R → Ranking A) (d : Decisions I A) : Prop extends Defaults b d where
  shift : ∀ {x y z p q}, (b p).pref x y → (b p).pref y z →
    (b q).pref y z → (b q).pref z x → ∀ S,
    d x y S ≤ d x z S ∧ d z x S ≤ d y x S
  triple : ∀ {x y z p}, (b p).pref x y → (b p).pref y z → ∀ S,
    d x y S + d y z S ≤ 1 + d x z S ∧ d z x S ≤ d z y S + d y x S

/-- When voters freely combine strict ballots from a nonempty common set, if a 0–1 table by
pair and exact supporters awards 1 for full support and for nonempty groups backing a forced
order, makes opposite entries for complementary groups add to 1 and rules out cycles of three
on all allowed profiles, it satisfies the four decisiveness inequalities (2.4)–(2.7) whenever
the required rankings are allowed. -/
theorem Printed.reduced [Nonempty R] {d : Decisions I A} (h : Printed b d) : Reduced b d := by
  refine ⟨h.toDefaults, fun a c w v => decisiveness h.toIP a c w v, ?_⟩
  intro x y z p a c S
  have e : x ≠ y := by rintro rfl; exact (b p).irrefl _ a
  have f : y ≠ z := by rintro rfl; exact (b p).irrefl _ c
  have g : x ≠ z := by rintro rfl; exact (b p).asymm a c
  simpa only [h.fixed e, h.fixed f, h.fixed g, h.fixed g.symm, h.fixed f.symm, h.fixed e.symm]
    using printed_triangle h.toIP a c S

variable [Nonempty R] {d : Decisions Bool A} {P : Bool → R}

private theorem supporters (h : Reduced b d) (e : x ≠ y) (w : d x y (votes b P x y) = 1) :
    (b (P false)).pref x y ∨ (b (P true)).pref x y := by
  by_contra! contra
  have empty : votes b P x y = ∅ :=
    Set.eq_empty_of_forall_notMem fun i => by cases i; exact contra.1; exact contra.2
  rw [empty, h.empty e] at w
  contradiction

-- If one voter backs two successive winning comparisons, the implied comparison also wins.
-- The other voter either agrees on that third comparison or has one of three
-- possible orders, handled by (2.4), (2.5), and (2.6) respectively.
private theorem from_two (h : Reduced b d) (e : x ≠ z)
    (k : d x y (votes b P x y) = 1) (l : d y z (votes b P y z) = 1)
    (i : Bool) (a : (b (P i)).pref x y) (c : (b (P i)).pref y z) :
    d x z (votes b P x z) = 1 := by
  have either (j : Bool) : j = i ∨ j = !i := by cases i <;> cases j <;> simp
  have it : (b (P i)).pref x z := (b (P i)).trans a c
  by_cases u : (b (P (!i))).pref x z
  · apply h.unanimous P e
    intro j
    rcases either j with rfl | rfl <;> assumption
  have v := ((b (P (!i))).reverse e).mpr u
  have mixed (r s : A) (a : (b (P i)).pref r s) (b' : (b (P (!i))).pref s r) :
      votes b P r s = {i} := by
    ext j
    rcases either j with rfl | rfl
    · simp [votes, a]
    · simp [votes, (b (P (!i))).asymm b']
  rw [mixed x z it v]
  have bound := h.binary e {i}
  by_cases w : (b (P (!i))).pref y z
  · rw [mixed x y a ((b (P (!i))).trans w v)] at k
    have := (h.shift a c w v {i}).1
    omega
  by_cases u' : (b (P (!i))).pref x y
  · rw [mixed y z c ((b (P (!i))).trans v u')] at l
    have := (h.shift v u' a c {i}).2
    omega
  have wr := ((b (P (!i))).reverse (show y ≠ z by rintro rfl; exact (b (P i)).irrefl _ c)).mpr w
  have ur := ((b (P (!i))).reverse (show x ≠ y by rintro rfl; exact (b (P i)).irrefl _ a)).mpr u'
  rw [mixed x y a ur] at k
  rw [mixed y z c wr] at l
  have := (h.triple a c {i}).1
  omega

private theorem no_three (h : Reduced b d) (e : x ≠ z)
    (k : d x y (votes b P x y) = 1) (l : d y z (votes b P y z) = 1)
    (m : d z x (votes b P z x) = 1)
    (i : Bool) (a : (b (P i)).pref x y) (c : (b (P i)).pref y z) : False := by
  have := from_two h e k l i a c
  have := h.opposite P e
  omega

/-- For two voters freely choosing from a nonempty common set of strict ballots, a 0–1 table
by pair and supporters that awards 1 for full support and for nonempty groups backing a forced
order and makes opposite scores for complementary groups add to 1 avoids three-way cycles
exactly when it passes the four decisiveness tests (2.4)–(2.7). -/
theorem reduction : Printed b d ↔ Reduced b d := by
  refine ⟨Printed.reduced, fun h => ⟨h.toDefaults, ?_⟩⟩
  intro x y z e f g
  apply (Cells.common_iff _ _ e f g).mp
  intro P
  have := h.opposite P e
  have := h.opposite P f
  have := h.opposite P g.symm
  by_contra! large
  have k : d x y (votes b P x y) = 1 := by omega
  have l : d y z (votes b P y z) = 1 := by omega
  have m : d z x (votes b P z x) = 1 := by omega
  -- With two voters, at least one of them backs two edges of the alleged cycle.
  rcases supporters h e k with a | a <;> rcases supporters h f l with c | c
  · exact no_three h g k l m false a c
  · rcases supporters h g.symm m with u | u
    · exact no_three h f.symm m k l false u a
    · exact no_three h e.symm l m k true c u
  · rcases supporters h g.symm m with u | u
    · exact no_three h e.symm l m k false c u
    · exact no_three h f.symm m k l true u a
  exact no_three h g k l m true a c

/-- For two voters freely choosing from a nonempty common set of strict rankings, a strict
social ranking respects unanimity and uses only each pair’s votes exactly when a 0–1 table by
pair and supporters represents it, awards 1 for full support and for nonempty groups backing a
forced order, makes opposite scores for complementary groups add to 1 and satisfies
(2.4)–(2.7). -/
theorem two_voter_iff {F : (Bool → R) → Ranking A} :
    Arrovian b F ↔ ∃ d, Reduced b d ∧ Represents b d F := by
  simp only [paper_iff, reduction]

end Vohra.ChoiceChecks
