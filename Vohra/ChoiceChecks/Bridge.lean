module

public import Vohra.Arrow.Choice
public import Vohra.Revelation
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! Pages 21–22. For a finite electorate, strict rankings force all profiles
of pure dominant strategies to agree on the outcome at each type profile.
With ties, the order in which the type and strategy profiles are chosen matters. -/

namespace Vohra.ChoiceChecks
open Vohra.Arrow Vohra.Arrow.Choice Vohra.Revelation Function Finset
variable {I A : Type} {f : Rule I A}

def RepresentsRanking (v : Values (fun _ : I => Ranking A) A) :=
  ∀ i r a b, r.pref a b ↔ v i r b < v i r a

open Classical in
noncomputable def rankValue [Fintype A] : Values (fun _ : I => Ranking A) A :=
  fun _ r x => (#{y | r.pref x y} : ℕ)

/-- On a finite set of alternatives, the number of alternatives ranked strictly below each one
represents every strict ballot by real utilities. -/
theorem represented [Fintype A] :
    RepresentsRanking (rankValue (I := I) (A := A)) := by
  classical
  intro i r x y
  have increasing (a b : A) (ab : r.pref a b) :
      rankValue i r b < rankValue i r a := by
    apply Nat.cast_lt.mpr
    apply card_lt_card
    constructor
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _, r.trans ab (mem_filter.mp hz).2⟩
    · intro e
      exact r.irrefl b (mem_filter.mp (e (mem_filter.mpr ⟨mem_univ _, ab⟩))).2
  refine ⟨increasing x y, fun lt => ?_⟩
  have ne : x ≠ y := by rintro rfl; exact lt_irrefl _ lt
  exact (r.total ne).resolve_right (fun k => lt.asymm (increasing _ _ k))

/-- With strict rankings and deterministic choice, a rule always selecting one fixed voter's
favorite is Pareto and strategy-proof. -/
theorem dictator_pareto_honest (h : Dictator f) : Pareto f ∧ StrategyProof f := by
  obtain ⟨i, hi⟩ := h
  constructor
  · intro P x y e all he
    have := hi P x (he ▸ e.symm)
    rw [he] at this
    exact (P i).asymm (all i) this
  · intro P Q j same improved
    have e : f P ≠ f Q := by
      intro eq
      rw [eq] at improved
      exact (P j).irrefl _ improved
    have a := hi P (f Q) e
    by_cases h : i = j
    · subst j
      exact (P i).asymm a improved
    rw [same i h] at a
    exact (Q i).asymm a (hi Q _ e.symm)

variable [DecidableEq I] {v : Values (fun _ : I => Ranking A) A}

/-- For unrestricted strict rankings represented by real utilities, strategy-proofness is
equivalent to truthful reporting being weakly dominant in the direct mechanism. -/
theorem strategyproof_iff (hv : RepresentsRanking v) :
    StrategyProof f ↔ Dominant v f (truthful _) := by
  constructor
  · intro h i t r a
    have k := h (update r i t) (update r i a) i
      (fun j e => (update_of_ne e _ _).trans (update_of_ne e _ _).symm)
    rw [update_self, hv] at k
    exact le_of_not_gt k
  · intro h P Q i same
    have hq : update P i (Q i) = Q := by
      funext j
      by_cases e : j = i
      · subst j; exact update_self _ _ _
      · exact (update_of_ne e _ _).trans (same j e)
    have k := h i (P i) P (Q i)
    change v i (P i) (f (update P i (Q i))) ≤ v i (P i) (f (update P i (P i))) at k
    rw [hq, update_eq_self] at k
    exact fun e => not_lt_of_ge k ((hv _ _ _ _).mp e)

/-- With finitely many voters and all strict rankings of at least three alternatives represented
by real utilities, a rule is Pareto and implementable by one profile of pure dominant strategies
in some mechanism exactly when it is dictatorial. -/
theorem arbitrary_mechanisms [Finite I] (t : Three A) (hv : RepresentsRanking v) :
    (Pareto f ∧ ∃ (B : I → Type) (m : Joint B → A)
      (s : Strategies (fun _ => Ranking A) B), Dominant v m s ∧ Realizes m s f) ↔
      Dictator f := by
  rw [revelation_iff, ← strategyproof_iff hv]
  exact ⟨fun h => gibbard_satterthwaite t h.1 h.2, dictator_pareto_honest⟩

/-- With finitely many voters, a finite set of at least three alternatives and unrestricted strict
ballots valued by rank, the Pareto rules implementable by pure dominant strategies in arbitrary
mechanisms are exactly the dictatorships. -/
theorem finite_mechanisms [Finite I] [Fintype A] (t : Three A) :
    (Pareto f ∧ ∃ (B : I → Type) (m : Joint B → A)
      (s : Strategies (fun _ => Ranking A) B), Dominant rankValue m s ∧ Realizes m s f) ↔
      Dictator f :=
  arbitrary_mechanisms t represented

omit [DecidableEq I] in
/-- A real utility representing a strict ranking gives different values to different alternatives.
-/
theorem RepresentsRanking.injective (hv : RepresentsRanking v) (i : I) (r : Ranking A) :
    Injective (v i r) := by
  intro x y he
  by_contra e
  rcases r.total e with a | a
  · exact (ne_of_lt ((hv i r x y).mp a)) he.symm
  exact (ne_of_lt ((hv i r y x).mp a)) he

section Quantifiers
variable {T B : I → Type} {u : Values T A} {m : Joint B → A}
  {σ τ : Strategies T B} {target : Joint T → A}

/-- For finitely many agents whose private utilities distinguish every pair of outcomes at each
type, any two pure dominant strategy profiles give the same outcome at every type profile. -/
theorem unique_outcome [Finite I] (strict : ∀ i t, Injective (u i t))
    (hσ : Dominant u m σ) (hτ : Dominant u m τ) (r : Joint T) :
    m (play σ r) = m (play τ r) := by
  let := Fintype.ofFinite I
  let mix (s : Finset I) : Joint B := fun i => if i ∈ s then τ i (r i) else σ i (r i)
  have same (s : Finset I) : m (play σ r) = m (mix s) := by
    induction s using Finset.induction_on with
    | empty =>
      apply congrArg m
      funext i
      simp [Revelation.play, mix]
    | @insert i s hi ih =>
      have old : update (mix s) i (σ i (r i)) = mix s := by
        rw [← show mix s i = σ i (r i) by simp [mix, hi], update_eq_self]
      have new : update (mix s) i (τ i (r i)) = mix (insert i s) := by
        funext j
        by_cases e : j = i
        · subst j
          simp [mix]
        simp [mix, e]
      have a := hσ i (r i) (mix s) (τ i (r i))
      have b := hτ i (r i) (mix s) (σ i (r i))
      rw [old, new] at a b
      exact ih.trans (strict i (r i) (le_antisymm b a))
  refine (same univ).trans (congrArg m ?_)
  funext i
  simp [Revelation.play, mix]

/-- With finitely many agents, a nonempty joint type space and private utilities distinguishing
all outcomes, choosing a pure dominant equilibrium separately at every profile is equivalent to
choosing one that implements the whole rule. -/
theorem pointwise_iff_uniform [Finite I] [Nonempty (Joint T)] (strict : ∀ i t, Injective (u i t)) :
    (∀ r, ∃ σ : Strategies T B, Dominant u m σ ∧ m (play σ r) = target r) ↔
      ∃ σ : Strategies T B, Dominant u m σ ∧ Realizes m σ target := by
  constructor
  · intro h
    obtain ⟨r₀⟩ := ‹Nonempty (Joint T)›
    obtain ⟨σ, hσ, _⟩ := h r₀
    refine ⟨σ, hσ, fun r => ?_⟩
    obtain ⟨τ, hτ, eq⟩ := h r
    exact (unique_outcome strict hσ hτ r).trans eq
  rintro ⟨σ, hσ, eq⟩ r
  exact ⟨σ, hσ, eq r⟩

end Quantifiers

/-- With finitely many agents and unrestricted strict rankings of at least three outcomes
represented by real utilities, allowing separate pure dominant equilibria at different profiles
still characterizes dictatorships among Pareto rules. -/
theorem pointwise_mechanisms [Finite I] (t : Three A) (hv : RepresentsRanking v) :
    (Pareto f ∧ ∃ (B : I → Type) (m : Joint B → A), ∀ r,
      ∃ s : Strategies (fun _ => Ranking A) B, Dominant v m s ∧ m (play s r) = f r) ↔
      Dictator f := by
  obtain ⟨x,y,_,_,_,_⟩ := id t
  classical
  let : LinearOrder A := linearOrderOfSTO WellOrderingRel
  let : Nonempty (Joint (fun _ : I => Ranking A)) := ⟨fun _ => firstTwo x y⟩
  simp only [pointwise_iff_uniform hv.injective]
  exact arbitrary_mechanisms t hv

namespace Swapped

abbrev Types (_ : Bool) := Bool
def val : Values Types Bool := fun i t x => if i then (if t = x then 0 else 1) else 0
def game (r : Joint Types) : Bool := r false
def target (r : Joint Types) : Bool := r true

/-- With two binary types and actions per agent, an indifferent first agent deciding the outcome
can match the second agent's type at each profile by separately chosen pure dominant strategies.
-/
theorem pointwise :
    ∀ r : Joint Types, ∃ σ : Strategies Types Types,
      Dominant val game σ ∧ game (play σ r) = target r := by
  intro r
  refine ⟨fun _ _ => r true, ?_, rfl⟩
  intro i t s a
  cases i <;> simp [val, game]

/-- When the second agent prefers the outcome opposite to their binary type, reporting truthfully
to a rule returning that type fails dominance. -/
theorem fails : ¬ Dominant val target (truthful Types) := by
  intro h
  have k := h true false (fun _ => false) true
  simp [val, target, truthful] at k
  exact (not_le_of_gt zero_lt_one) k

/-- With two binary types per agent, an indifferent first agent and a second who prefers the
outcome opposite to their type, no mechanism has one pure dominant strategy profile always
returning the second agent’s type. -/
theorem impossible : ¬∃ (B : Bool → Type) (m : Joint B → Bool) (s : Strategies Types B),
    Dominant val m s ∧ Realizes m s target :=
  fun h => fails (revelation_iff.mp h)

end Swapped
end Vohra.ChoiceChecks
