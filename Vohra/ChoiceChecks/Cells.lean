module

public import Vohra.Arrow.Program

@[expose] public section

/-! Figure 2.1 and equations (2.3) and (2.8). Assigning each voter a label
gives six disjoint sets covering the electorate, any of which may be empty. -/

namespace Vohra.ChoiceChecks.Cells
open Vohra.Arrow

inductive Cell | A | B | C | U | V | W
open Cell

variable {X I R : Type} {x y z : X}

def fits (r : Ranking X) (x y z : X) : Cell → Prop
  | A => r.pref x z ∧ r.pref z y
  | B => r.pref y x ∧ r.pref x z
  | C => r.pref z y ∧ r.pref y x
  | U => r.pref x y ∧ r.pref y z
  | V => r.pref z x ∧ r.pref x y
  | W => r.pref y z ∧ r.pref z x

def H (c : I → Cell) := {i | c i = A ∨ c i = U ∨ c i = V}
def J (c : I → Cell) := {i | c i = B ∨ c i = U ∨ c i = W}
def K (c : I → Cell) := {i | c i = C ∨ c i = V ∨ c i = W}

/-- Condition [*] requires an admissible ballot for each occupied cell. -/
def Allowed (b : R → Ranking X) (x y z : X) (c : I → Cell) :=
  ∀ t, t ∈ Set.range c → ∃ p, fits (b p) x y z t

/-- Any strict ranking of three distinct alternatives fits one of the six possible orders in
Figure 2.1. -/
theorem one (r : Ranking X) (e : x ≠ y) (f : y ≠ z) (g : x ≠ z) :
    ∃ c : Cell, fits r x y z c := by
  rcases r.total e with a | a
  · rcases r.total f with b | b
    · exact ⟨U, a, b⟩
    rcases r.total g with c | c
    · exact ⟨A, c, b⟩
    exact ⟨V, c, a⟩
  rcases r.total f with b | b
  · rcases r.total g with c | c
    · exact ⟨B, a, c⟩
    exact ⟨W, b, c⟩
  exact ⟨C, b, a⟩

/-- If each voter’s strict ballot matches its label in Figure 2.1, the groups supporting x
over y, y over z and z over x are respectively A ∪ U ∪ V, B ∪ U ∪ W and C ∪ V ∪ W. -/
theorem signs {c : I → Cell} (P : I → Ranking X) (h : ∀ i, fits (P i) x y z (c i)) :
    votes id P x y = H c ∧ votes id P y z = J c ∧ votes id P z x = K c := by
  have all (i : I) :
      ((P i).pref x y ↔ i ∈ H c) ∧ ((P i).pref y z ↔ i ∈ J c) ∧
        ((P i).pref z x ↔ i ∈ K c) := by
    have t := h i
    cases eq : c i <;> rw [eq] at t <;> simp only [fits] at t <;>
      have trans := (P i).trans t.1 t.2 <;>
      simp [H, J, K, eq, t.1, t.2, trans, (P i).asymm t.1, (P i).asymm t.2,
        (P i).asymm trans]
  exact ⟨Set.ext (fun i => (all i).1), Set.ext (fun i => (all i).2.1),
    Set.ext (fun i => (all i).2.2)⟩

/-- For three distinct alternatives and nonnegative integer scores by pair and exact
supporters, the three cyclic scores sum to at most two on every allowed strict voter profile
exactly when they do on every partition into six orders realized by one allowed profile (2.8).
-/
theorem joint_iff (b : R → I → Ranking X) (d : Decisions I X)
    (e : x ≠ y) (f : y ≠ z) (g : x ≠ z) :
    (∀ P, d x y (votes id (b P) x y) + d y z (votes id (b P) y z) +
      d z x (votes id (b P) z x) ≤ 2) ↔
    (∀ c : I → Cell, (∃ P, ∀ i, fits (b P i) x y z (c i)) →
      d x y (H c) + d y z (J c) + d z x (K c) ≤ 2) := by
  constructor
  · rintro h c ⟨P, hp⟩
    obtain ⟨u, v, w⟩ := signs _ hp
    simpa only [u, v, w] using h P
  intro h P
  choose c hc using fun i => one (b P i) e f g
  obtain ⟨u, v, w⟩ := signs _ hc
  rw [u, v, w]
  exact h c ⟨P, hc⟩

/-- For three distinct alternatives and nonnegative integer scores by pair and exact
supporters, the three cyclic scores sum to at most two on every combination of strict ballots
from a common set exactly when they do on every partition into six orders with an allowed
ballot for each occupied group (2.3). -/
theorem common_iff (b : R → Ranking X) (d : Decisions I X)
    (e : x ≠ y) (f : y ≠ z) (g : x ≠ z) :
    (∀ P, d x y (votes b P x y) + d y z (votes b P y z) +
      d z x (votes b P z x) ≤ 2) ↔
    (∀ c : I → Cell, Allowed b x y z c →
      d x y (H c) + d y z (J c) + d z x (K c) ≤ 2) := by
  apply (joint_iff (joint b) d e f g).trans
  constructor
  · intro h c hc
    choose P hP using fun i => hc (c i) ⟨i, rfl⟩
    exact h c ⟨P, hP⟩
  rintro h c ⟨P, hp⟩
  apply h c
  rintro _ ⟨i, rfl⟩
  exact ⟨P i, hp i⟩

/-- On any set of strict voter profiles, a strict social ranking respects unanimity and uses
only each pair’s votes exactly when a table of nonnegative integers by pair and exact
supporters represents it, respects unanimity, picks one side per attainable split and rules
out cycles of three for each partition into six orders realized by one profile (2.1.5 and
2.8). -/
theorem joint_program_iff (b : R → I → Ranking X) (F : R → Ranking X) :
    Domain.Arrovian b F ↔ ∃ d : Decisions I X,
      (∀ P x y, x ≠ y → (∀ i, (b P i).pref x y) → d x y Set.univ = 1) ∧
      (∀ P x y, x ≠ y → d x y (votes id (b P) x y) + d y x (votes id (b P) x y)ᶜ = 1) ∧
      (∀ x y z, x ≠ y → y ≠ z → x ≠ z → ∀ c : I → Cell,
        (∃ P, ∀ i, fits (b P i) x y z (c i)) →
        d x y (H c) + d y z (J c) + d z x (K c) ≤ 2) ∧
      Domain.Represents b d F := by
  rw [Domain.program_iff]
  constructor
  · rintro ⟨d, h, w⟩
    refine ⟨d, ?_, ?_, ?_, w⟩
    · intro P x y e all
      have eq : votes id (b P) x y = Set.univ := Set.eq_univ_of_forall (fun i => all i)
      rw [← eq]
      exact h.unanimous P x y e all
    · intro P x y e
      rw [← votes_reverse id (b P) e]
      exact h.complement P x y e
    · intro x y z e f g
      exact (joint_iff b d e f g).mp (fun P => h.triangle P x y z e f g)
  rintro ⟨d, full, comp, triangles, w⟩
  refine ⟨d, ⟨?_, ?_, ?_⟩, w⟩
  · intro P x y e all
    have eq : votes id (b P) x y = Set.univ := Set.eq_univ_of_forall (fun i => all i)
    rw [eq]
    exact full P x y e all
  · intro P x y e
    rw [votes_reverse id (b P) e]
    exact comp P x y e
  · intro P x y z e f g
    exact (joint_iff b d e f g).mpr (triangles x y z e f g) P

end Vohra.ChoiceChecks.Cells
