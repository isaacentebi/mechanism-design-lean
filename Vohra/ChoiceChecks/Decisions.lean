module

public import Vohra.ChoiceChecks.Cells
public import Vohra.Arrow.Constraints
public import Vohra.Arrow.Profiles

@[expose] public section

/-! Pages 9–12. A decision table has entries even on impossible splits of a
unanimously ordered pair. The printed convention gives the empty coalition
zero and the full electorate one in either direction. -/

namespace Vohra.ChoiceChecks
open Vohra.Arrow

section Restriction
variable {I A R U : Type} {b : R → I → Ranking A} {F : R → Ranking A}
  {d : Decisions I A}

/-- Restricting any joint domain of strict rankings preserves unanimity and pairwise independence
of a social welfare rule. -/
theorem restrict_rule (h : Domain.Arrovian b F) (e : U → R) :
    Domain.Arrovian (b ∘ e) (F ∘ e) :=
  ⟨fun P => h.unanimous (e P), fun P Q => h.independent (e P) (e Q)⟩

/-- On any joint domain, restricting admissible profiles preserves every integer constraint
imposed only on attainable votes. -/
theorem restrict_IP (h : Domain.IP b d) (e : U → R) : Domain.IP (b ∘ e) d :=
  ⟨fun P => h.unanimous (e P), fun P => h.complement (e P), fun P => h.triangle (e P)⟩
end Restriction

variable {I A R U : Type} {b : R → Ranking A} {d : Decisions I A}
  {F : (I → R) → Ranking A} {x y z : A} {p : R}

/-- The page 9 defaults, (2.1), and (2.2) for each ordered pair which some ballot reverses. -/
structure Defaults (b : R → Ranking A) (d : Decisions I A) : Prop where
  full : ∀ x y, x ≠ y → d x y Set.univ = 1
  forced : ∀ x y, x ≠ y → (∀ r, (b r).pref x y) → ∀ S, S ≠ ∅ → d x y S = 1
  nontrivial : ∀ x y, x ≠ y → (∃ r, (b r).pref y x) → ∀ S, d x y S + d y x Sᶜ = 1

/-- The printed constraints additionally test all six-cell partitions satisfying condition [*]. -/
structure Printed (b : R → Ranking A) (d : Decisions I A) : Prop extends Defaults b d where
  triangle : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → ∀ c : I → Cells.Cell,
    Cells.Allowed b x y z c → d x y (Cells.H c) + d y z (Cells.J c) + d z x (Cells.K c) ≤ 2

/-- On a nonempty common strict domain, (2.2) for nontrivial ordered pairs gives the complement
equation for every distinct pair and coalition. -/
theorem Defaults.complement [Nonempty R] (h : Defaults b d) (e : x ≠ y) (S : Set I) :
    d x y S + d y x Sᶜ = 1 := by
  obtain ⟨r⟩ := ‹Nonempty R›
  rcases (b r).total e with a | a
  · simpa only [compl_compl, Nat.add_comm] using h.nontrivial y x e.symm ⟨r, a⟩ Sᶜ
  exact h.nontrivial x y e ⟨r, a⟩ S

/-- On a nonempty common strict domain the page 9 defaults and (2.1)–(2.2) give the empty
coalition zero on every distinct pair. -/
theorem Defaults.empty [Nonempty R] (h : Defaults b d) (e : x ≠ y) :
    d x y ∅ = 0 := by
  simpa [h.full y x e.symm] using h.complement e ∅

/-- For distinct alternatives on a nonempty common strict domain, every natural-number entry
satisfying the page 9 conditions is zero or one. -/
theorem Defaults.binary [Nonempty R] (h : Defaults b d) (e : x ≠ y) (S : Set I) :
    d x y S = 0 ∨ d x y S = 1 := by
  have := h.complement e S
  omega

/-- Under the page 9 conditions on a common strict domain, unanimous support for one member of a
distinct pair gives that member a win. -/
theorem Defaults.unanimous (h : Defaults b d) (P : I → R) (e : x ≠ y)
    (all : ∀ i, (b (P i)).pref x y) : d x y (votes b P x y) = 1 := by
  have eq : votes b P x y = Set.univ := Set.eq_univ_of_forall (fun i => all i)
  rw [eq, h.full x y e]

/-- Under the page 9 conditions on a nonempty common strict domain, at each profile exactly one
orientation of each distinct pair wins. -/
theorem Defaults.opposite [Nonempty R] (h : Defaults b d) (P : I → R) (e : x ≠ y) :
    d x y (votes b P x y) + d y x (votes b P y x) = 1 := by
  rw [votes_reverse b P e]
  exact h.complement e _

/-- For a nonempty common strict domain the printed constraints imply all profile constraints on
the same table. -/
theorem Printed.toIP [Nonempty R] (h : Printed b d) : IP b d := by
  refine ⟨fun P _ _ e => h.unanimous P e, fun P _ _ e => h.opposite P e, ?_⟩
  intro P x y z e f g
  exact (Cells.common_iff b d e f g).mpr (h.triangle x y z e f g) P

/-- On a nonempty common strict domain, each table satisfying the literal printed program induces
a unanimous and pairwise-independent strict ranking represented by that same table. -/
theorem Printed.toArrovian [Nonempty R] (h : Printed b d) :
    Arrovian b h.toIP.rule ∧ Represents b d h.toIP.rule :=
  h.toIP.toArrovian

open Classical in
noncomputable def printed (b : R → Ranking A) (d : Decisions I A) : Decisions I A :=
  fun x y S => if S = ∅ then 0 else if S = Set.univ then 1 else fill b d x y S

/-- On any common strict domain, imposing the printed defaults on a feasible table preserves every
attainable decision between distinct alternatives. -/
theorem printed_votes (h : IP b d) (P : I → R) (e : x ≠ y) :
    printed b d x y (votes b P x y) = d x y (votes b P x y) := by
  classical
  unfold printed
  split
  · next empty =>
      have k := h.unanimous P y x e.symm (fun i => ((b (P i)).reverse e).mpr (by
        change i ∉ votes b P x y
        rw [empty]
        simp))
      have c := h.complement P x y e
      change d x y (votes b P x y) + _ = 1 at c
      omega
  split
  · next full =>
      exact (h.unanimous P x y e (fun i => by
        change i ∈ votes b P x y
        rw [full]
        trivial)).symm
  exact fill_votes h P e

/-- For a nonempty common strict domain the printed completion leaves a table satisfying the page
9 conditions unchanged on every distinct pair and coalition. -/
theorem Defaults.fixed [Nonempty R] (h : Defaults b d) (e : x ≠ y) (S : Set I) :
    printed b d x y S = d x y S := by
  classical
  by_cases empty : S = ∅
  · simp [printed, empty, h.empty e]
  by_cases full : S = Set.univ
  · simp [printed, full, h.full x y e, show (Set.univ : Set I) ≠ ∅ from full ▸ empty]
  simp only [printed, ite_eq_right empty, ite_eq_right full, fill]
  split
  · split
    · rfl
    · next no =>
      exact (h.forced x y e (fun r => ((b r).total e).resolve_right (fun k => no ⟨r,k⟩))
        S empty).symm
  · next no =>
    have reverse := h.forced y x e.symm
      (fun r => ((b r).total e).resolve_left (fun k => no ⟨r,k⟩)) Sᶜ (by simpa using full)
    have := h.complement e S
    omega

/-- With voters and a common strict ballot domain both nonempty, every feasible table on
attainable votes extends to the printed constraints including (2.3). -/
theorem printed_valid [Nonempty I] [Nonempty R] (h : IP b d) : Printed b (printed b d) := by
  classical
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y _
    simp [printed]
  · intro x y _ all S ne
    have pos : ∃ r, (b r).pref x y := ⟨Classical.arbitrary R, all _⟩
    have neg : ¬∃ r, (b r).pref y x := fun ⟨r,k⟩ => (b r).asymm (all r) k
    simp [printed, ne, fill, pos, neg]
  · intro x y e _ S
    by_cases empty : S = ∅
    · simp [printed, empty]
    by_cases full : S = Set.univ
    · simp [printed, full]
    have a : Sᶜ ≠ ∅ := by simpa using full
    have c : Sᶜ ≠ Set.univ := by simpa using empty
    simp only [printed, ite_eq_right empty, ite_eq_right full, ite_eq_right a, ite_eq_right c]
    exact fill_complement h _ e
  · intro x y z e f g
    apply (Cells.common_iff _ _ e f g).mp
    intro P
    rw [printed_votes h P e, printed_votes h P f, printed_votes h P g.symm]
    exact h.triangle P x y z e f g

/-- For nonempty electorates and nonempty common strict domains, a strict welfare rule is
unanimous and pairwise independent exactly when a table obeying the printed defaults and
(2.1)–(2.3) represents it. -/
theorem paper_iff [Nonempty I] [Nonempty R] :
    Arrovian b F ↔ ∃ d, Printed b d ∧ Represents b d F := by
  constructor
  · intro h
    obtain ⟨d, k, w⟩ := program_iff.mp h
    refine ⟨printed b d, printed_valid k, ?_⟩
    intro P x y e
    change (F P).pref x y ↔ printed b d x y (votes b P x y) = 1
    rw [printed_votes k P e]
    exact w P x y e
  rintro ⟨d, k, w⟩
  exact program_iff.mpr ⟨d, k.toIP, w⟩

/-- For nonempty electorates and a nonempty restriction of a common strict ballot domain,
refilling unused entries of any feasible representation gives a printed representation of the
restricted rule. -/
theorem restrict_printed [Nonempty I] [Nonempty U] (h : IP b d) (w : Represents b d F)
    (e : U → R) :
    Printed (b ∘ e) (printed (b ∘ e) d) ∧
      Represents (b ∘ e) (printed (b ∘ e) d) (fun P => F (e ∘ P)) := by
  have k : IP (b ∘ e) d := restrict_IP h (fun (P : I → U) => e ∘ P)
  refine ⟨printed_valid k, ?_⟩
  intro P x y ne
  change (F (e ∘ P)).pref x y ↔ printed (b ∘ e) d x y (votes (b ∘ e) P x y) = 1
  rw [printed_votes k P ne]
  exact w (e ∘ P) x y ne

/-- When a nonempty restriction forces x above distinct y, a nonempty coalition missing the
dictator changes from zero in any feasible unrestricted dictatorial table to one under the printed
defaults. -/
theorem forced_change [Nonempty R] (e : x ≠ y) (all : ∀ r, (b r).pref x y)
    {i : I} {S : Set I} (ne : S ≠ ∅) (absent : i ∉ S)
    (h : IP id d) (w : Represents id d (fun P => P i)) :
    d x y S = 0 ∧ printed b d x y S = 1 := by
  let : Nonempty I := ⟨i⟩
  obtain ⟨P, split⟩ := pair_profile e S
  have loses : d x y S ≠ 1 := by
    rw [← split] at absent ⊢
    exact fun win => absent ((w P x y e).mpr win)
  have := h.opposite e S
  have restricted : IP b d := restrict_IP h (fun (Q : I → R) => b ∘ Q)
  exact ⟨by omega, (printed_valid restricted).forced x y e all S ne⟩

end Vohra.ChoiceChecks
