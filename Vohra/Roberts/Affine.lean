module

public import Vohra.Roberts.Weights
public import Vohra.IC.Revenue

@[expose] public section

namespace Vohra.Roberts
open Function Finset IC Network
attribute [local instance] Network.complete
noncomputable section

variable {I T A : Type} [Fintype I]

def aggregate (v : I → T → A → ℝ) (w : I → ℝ) (r : I → T) (a : A) :=
  ∑ i, w i * v i (r i) a

def AffineMaximizer (v : I → T → A → ℝ) (g : (I → T) → A) :=
  ∃ (w : I → ℝ) (D : A → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ Menu (aggregate v w) g D

variable [DecidableEq I] {v : I → T → A → ℝ} {g : (I → T) → A}

theorem Rule.offsets (h : Rule v g) (o : A) :
    ∃ D : A → ℝ, ∀ a b, a ≠ b → D a - D b = threshold v g a b 0 := by
  classical
  refine ⟨fun a => if a = o then 0 else threshold v g a o 0, ?_⟩
  intro a b ab
  by_cases ao : a = o
  · subst a
    have e := h.reverse ab 0
    rw [neg_zero] at e
    simp [ab.symm, e]
  by_cases bo : b = o
  · subst b
    simp [ao]
  have k := h.add ab bo ao 0 0
  rw [add_zero] at k
  simp only [ite_eq_right ao, ite_eq_right bo]
  linarith

/-- With finitely many agents, at least three outcomes and unrestricted
private value differences, an onto rule satisfying every unilateral pair
inequality maximizes a weighted sum of values minus fixed outcome offsets,
with nonnegative weights adding to one. -/
theorem Rule.affine (h : Rule v g) (three : Arrow.Three A) : AffineMaximizer v g := by
  obtain ⟨o, _⟩ := id three
  obtain ⟨w, hw, one, eval⟩ := h.weights three
  obtain ⟨D, offset⟩ := h.offsets o
  refine ⟨w, D, hw, one, ?_⟩
  intro r b
  by_cases e : g r = b
  · subst b
    exact le_rfl
  have observed : threshold v g (g r) b (gap v r (g r) b) ≤ 0 :=
    h.won e rfl fun _ => by simp
  have bound : D (g r) - D b ≤ score v g (g r) b (gap v r (g r) b) := by
    rw [offset _ _ e, score]
    linarith
  rw [eval _ _ e] at bound
  simp only [gap, mul_sub, sum_sub_distrib] at bound
  unfold aggregate
  linarith

/-- Theorem 4.2.15. With finite agents, at least three outcomes, unrestricted
private value differences and an onto dominant-strategy quasilinear mechanism,
some nonnegative weights summing to one give finite lower bounds and no
negative cycles in the weighted outcome network. -/
theorem weighted_network (three : Arrow.Three A) (hv : Rich v) (hg : Surjective g)
    {P : I → (I → T) → ℝ} (hp : DSIC v g P) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ a b, BddBelow (differences (aggregate v w) g a b)) ∧
      NoNegative (outcomeArc (aggregate v w) g) := by
  obtain ⟨w, D, hw, one, menu⟩ := (of_dsic hv hg hp).affine three
  exact ⟨w, hw, one, fun a b => ⟨_, menu.bounds a b⟩, (menu.potential hg).noNegative⟩

abbrev Values (A : Type) := {u : A → ℝ // ∀ a, 0 ≤ u a}

def full (I A : Type) (_ : I) (t : Values A) := t.val

omit [Fintype I] [DecidableEq I] in
theorem full_rich [Finite A] : Rich (full I A) := by
  intro i u
  obtain ⟨b, hb⟩ := (Set.finite_range u).bddBelow
  refine ⟨⟨fun a => u a + -b, fun a => ?_⟩, -b, fun _ => rfl⟩
  have := hb (Set.mem_range_self a)
  linarith

/-- Roberts's theorem 4.2.14. For finite agents with all nonnegative private
value vectors over finitely many outcomes, at least three, every onto
dominant-strategy quasilinear rule maximizes weighted value minus outcome
offsets for some nonnegative weights summing to one. -/
theorem roberts [Finite A] (three : Arrow.Three A) {f : (I → Values A) → A} (onto : Surjective f)
    {P : I → (I → Values A) → ℝ} (hp : DSIC (full I A) f P) :
    AffineMaximizer (full I A) f := (of_dsic full_rich onto hp).affine three

end
end Vohra.Roberts
