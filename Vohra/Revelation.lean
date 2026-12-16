module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Section 2.3. Type and action sets can differ across agents. A strategy
profile is fixed once for all types. The direct rule reproduces its selected
outcome at each profile. Nothing about other equilibria is inferred. -/

namespace Vohra.Revelation

open Function

variable {I A : Type} {T S : I → Type}
abbrev Joint {I : Type} (T : I → Type) := ∀ i, T i
abbrev Strategies {I : Type} (T S : I → Type) := ∀ i, T i → S i
abbrev Values {I : Type} (T : I → Type) (A : Type) := ∀ i, T i → A → ℝ

def play (σ : Strategies T S) (r : Joint T) : Joint S := fun i => σ i (r i)

def truthful (T : I → Type) : Strategies T T := fun _ => id

def Realizes (g : Joint S → A) (σ : Strategies T S) (f : Joint T → A) :=
  ∀ r, g (play σ r) = f r

variable [DecidableEq I]

def Dominant (v : Values T A) (g : Joint S → A) (σ : Strategies T S) :=
  ∀ i t (s : Joint S) a,
    v i t (g (update s i a)) ≤ v i t (g (update s i (σ i t)))

variable {v : Values T A} {g : Joint S → A} {σ : Strategies T S} {f : Joint T → A}

theorem play_update (σ : Strategies T S) (r : Joint T) (i : I) (t : T i) :
    play σ (update r i t) = update (play σ r) i (σ i t) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [play]
  · simp [play, e]

/-- If fixed pure strategies in a mechanism with individual type and action sets reproduce a
direct rule at every profile, any one agent’s changed report gives the same outcome as playing
that report’s prescribed action against the unchanged actions of the others. -/
theorem Realizes.deviate (h : Realizes g σ f) (r : Joint T) (i : I) (t : T i) :
    f (update r i t) = g (update (play σ r) i (σ i t)) := by
  rw [← h (update r i t), play_update]

/-- For arbitrary agents with individual type and action sets and real payoffs depending only
on own type and outcome, if one fixed set of pure strategies is weakly dominant against all
opposing actions and reproduces the rule at every type profile, truthful direct reporting is
weakly dominant (2.3.1). -/
theorem revelation (d : Dominant v g σ) (h : Realizes g σ f) :
    Dominant v f (truthful T) := by
  intro i t r u
  rw [h.deviate, h.deviate]
  exact d i t _ _

/-- For arbitrary agents with individual type sets and real payoffs depending only on own type
and outcome, some mechanism with individual action sets reproduces a rule everywhere using one
fixed set of weakly dominant pure strategies exactly when truthful reporting is weakly
dominant in the direct rule. -/
theorem revelation_iff :
    (∃ (B : I → Type) (m : Joint B → A) (s : Strategies T B),
      Dominant v m s ∧ Realizes m s f) ↔ Dominant v f (truthful T) :=
  ⟨fun ⟨_, _, _, d, h⟩ => revelation d h, fun h => ⟨T, f, truthful T, h, fun _ => rfl⟩⟩

variable {W : Type} [Fintype W]

structure Beliefs (T : I → Type) (W : Type) [Fintype W] where
  state : ∀ i, T i → W → Joint T
  mass : ∀ i, T i → W → ℝ
  nonneg : ∀ i t w, 0 ≤ mass i t w
  total : ∀ i t, ∑ w, mass i t w = 1

def Bayesian (b : Beliefs T W) (v : Values T A) (g : Joint S → A) (σ : Strategies T S) :=
  ∀ i t a, let expected := fun s =>
    ∑ w, b.mass i t w * v i t (g (update (play σ (b.state i t w)) i s))
    expected a ≤ expected (σ i t)

/-- For arbitrary agents with individual type and action sets and real payoffs depending only
on own type and outcome, if one fixed pure Bayesian equilibrium under finite conditional
beliefs reproduces a rule at every type profile, truthful direct reporting is a Bayesian
equilibrium under those beliefs. -/
theorem bayesian_revelation {b : Beliefs T W} (d : Bayesian b v g σ) (h : Realizes g σ f) :
    Bayesian b v f (truthful T) := by
  intro i t u
  simp only [h.deviate]
  exact d i t (σ i u)

end Vohra.Revelation
