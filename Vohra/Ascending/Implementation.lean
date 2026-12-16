module

public import Vohra.Ascending.Reports

@[expose] public section

/-! The direct mechanism induced by fixed valuations on every run.
This compares strategies that consistently bid according to one type. -/

namespace Vohra.Ascending
open Finset Efficiency Efficiency.Packages
noncomputable section

variable {I A B T : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
  [Fintype B] [Nonempty B] [DecidableEq B] {m : A → I → B} {e : B}
  {v : I → T → B → ℝ} {p : (I → T) → I → B → ℝ} {g : (I → T) → A}

/-- The price charged is the final personalized quote for the bundle
actually assigned to that bidder. -/
def bill (m : A → I → B) (p : (I → T) → I → B → ℝ) (g : (I → T) → A)
    (i : I) (r : I → T) := p r i (m (g r) i)

def Runs (m : A → I → B) (e : B) (v : I → T → B → ℝ)
    (p : (I → T) → I → B → ℝ) (g : (I → T) → A) :=
  ∀ r, Result m e (bids v r) (p r) (g r)

/-- For any type domain inducing normalized nonnegative integral
markets with free disposal, the fixed tie choices specify a completed
auction at every profile. -/
theorem runs_exist (env : ∀ r, Market m e (bids v r)) : ∃ p g, Runs m e v p g := by
  choose p g done using fun r => result_exists (env r)
  exact ⟨p, g, done⟩

/-- In a finite bundle market with at least one assignment and freedom to discard any buyer’s
bundle, if each buyer contributes least when joining last at every profile of fixed nonnegative
integer private reports (zero for nothing), unit raises from zero on every demanded bundle of a
minimally undersupplied group with fixed tie choices maximize welfare, charge nonnegative Clarke
payments and make truth weakly dominant with nonnegative net payoffs. -/
theorem implementation (env : ∀ r, Market m e (bids v r))
    (low : ∀ r i, LastContribution m (bids v r) i) (h : Runs m e v p g) :
    Efficient (privateValue m v) g ∧ bill m p g = pivotCharge m v g ∧
      IC.DSIC (privateValue m v) g (bill m p g) ∧
      ∀ i r, 0 ≤ bill m p g i r ∧ 0 ≤ privateValue m v i (r i) (g r) - bill m p g i r := by
  have efficient : Efficient (privateValue m v) g := by
    intro r a
    exact (assignment_le m (bids v r) univ a).trans_eq ((h r).1.optimal (env r)).1
  have eq : bill m p g = pivotCharge m v g := by
    funext i r
    exact vickrey (env r) (low r) (h r).1 i
  refine ⟨efficient, eq, ?_, ?_⟩
  · rw [eq]
    exact (vcg efficient (pivot_level m v)).1
  intro i r
  have prices := (h r).1.prices (env r)
  have pay : privateValue m v i (r i) (g r) - bill m p g i r =
      surplus (bids v r) (p r) i := (h r).1.2.2 i
  rw [pay]
  exact ⟨prices.normal.nonneg _ _, surplus_nonneg (env r).values prices.normal i⟩

end
end Vohra.Ascending
