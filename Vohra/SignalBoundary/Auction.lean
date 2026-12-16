module

public import Vohra.IC.Interdependent
public import Vohra.SignalBoundary.Geometry

@[expose] public section

/-! Section 4.5, pages 74–77. Bidder one is false and bidder two is true.
The vector a i j measures the effect of j's signal on i's winning value.
The signal map x allows arbitrary subsets of a finite-dimensional real space.
A single object always goes to one bidder and losing is worth zero. -/

namespace Vohra.SignalBoundary
open IC.Interdependent Function Set
noncomputable section

abbrev Weights (D : Type) := Bool → Bool → D → ℝ

variable {D S : Type} [Fintype D]

def value (a : Weights D) (x : S → D → ℝ) : Marginal Bool S :=
  fun i r => a i i ⬝ᵥ x (r i) + a i (!i) ⬝ᵥ x (r (!i))

def advantage (a : Weights D) (i : Bool) : D → ℝ := a i i - a (!i) i

def score (a : Weights D) (x : S → D → ℝ) (i : Bool) (s : S) : ℝ :=
  advantage a i ⬝ᵥ x s

/-- Some fixed rival signal permits both a strict win and a strict loss. -/
def Crosses (a : Weights D) (x : S → D → ℝ) (i : Bool) : Prop :=
  ∃ y s t, score a x i t < score a x (!i) y ∧ score a x (!i) y < score a x i s

/-- The nonconstant efficient threshold for one fixed rival cuts the signal set's interior. -/
def Boundary (a : Weights D) (x : S → D → ℝ) (i : Bool) : Prop :=
  advantage a i ≠ 0 ∧ ∃ y z, z ∈ interior (range x) ∧ advantage a i ⬝ᵥ z = score a x (!i) y

variable {a : Weights D} {x : S → D → ℝ} {w : (Bool → S) → Bool} {i : Bool}

/-- The difference between the two winning values equals the difference between
their separate advantage scores. -/
theorem value_gap (a : Weights D) (x : S → D → ℝ) (i : Bool) (r : Bool → S) :
    value a x i r - value a x (!i) r = score a x i (r i) - score a x (!i) (r (!i)) := by
  simp only [value, score, advantage, Bool.not_not, sub_dotProduct]
  linarith

/-- With two bidders an allocation is efficient exactly when the winner's score
is at least the other bidder's score. -/
theorem highest_iff :
    Highest (value a x) w ↔ ∀ r, score a x (!(w r)) (r (!(w r))) ≤ score a x (w r) (r (w r)) := by
  constructor
  · intro h r
    rw [← sub_nonneg, ← value_gap, sub_nonneg]
    exact h r _
  intro h r j
  have cmp := h r
  rw [← sub_nonneg, ← value_gap, sub_nonneg] at cmp
  by_cases e : j = w r
  · rw [e]
  · rwa [Bool.eq_not_of_ne e]

/-- At fixed rival signals, efficiency puts every winning report weakly above
the cutoff and every losing report weakly below it. -/
theorem efficient_scores (hw : Highest (value a x) w) (i : Bool) (r : Bool → S) (s : S) :
    (w (update r i s) = i → score a x (!i) (r (!i)) ≤ score a x i s) ∧
    (w (update r i s) ≠ i → score a x i s ≤ score a x (!i) (r (!i))) := by
  have h := highest_iff.mp hw (update r i s)
  constructor
  · intro e
    simpa [e] using h
  · intro ne
    simpa [Bool.eq_not_of_ne ne] using h

/-- An interior cut always allows a strict switch against a fixed rival. -/
theorem Boundary.crosses (h : Boundary a x i) : Crosses a x i := by
  obtain ⟨hd, y, z, hz, eq⟩ := h
  obtain ⟨v, hv⟩ := unit_direction hd
  obtain ⟨s, t, _, lo, hi, _⟩ := across_interior hz eq (show 0 < advantage a i ⬝ᵥ v by
    rw [hv]; exact zero_lt_one)
  exact ⟨y, s, t, lo, hi⟩

/-- In a convex signal set with nonempty interior a strict switch against one
fixed rival is equivalent to an interior cut. -/
theorem boundary_iff_crosses (conv : Convex ℝ (range x)) (rich : (interior (range x)).Nonempty) :
    Boundary a x i ↔ Crosses a x i := by
  refine ⟨Boundary.crosses, ?_⟩
  rintro ⟨y, s, t, lo, hi⟩
  refine ⟨?_, y, interior_cut (d := advantage a i) conv rich lo hi⟩
  intro hd
  have bad := lo.trans hi
  simp [score, hd] at bad

/-- If alignment fails at an interior cut, some strict winner values the object
less than a strict loser against the very same rival. -/
theorem strict_reversal (cut : Boundary a x i) (bad : ¬Aligned (a i i) (advantage a i)) :
    ∃ y s t, score a x i t < score a x (!i) y ∧ score a x (!i) y < score a x i s ∧
      a i i ⬝ᵥ x s < a i i ⬝ᵥ x t := by
  obtain ⟨hd, y, z, hz, eq⟩ := cut
  have fails := mt (strict_pairs_iff (a := a i i) hd hz eq).mp bad
  push Not at fails
  exact ⟨y, fails⟩

variable [Nonempty S]

/-- On any nonempty signal set ex-post truthful charges exist exactly when every
winning report has at least as much own value as every losing report against the same rival. -/
theorem epic_iff_switches :
    (∃ p, EPIC (utility (value a x)) (award w) p) ↔
    ∀ i r s t, w (update r i s) = i → w (update r i t) ≠ i →
      a i i ⬝ᵥ x t ≤ a i i ⬝ᵥ x s := by
  rw [epic_value]
  constructor
  · intro h i r s t win lose
    by_contra! bad
    have e := h i r s t (by simpa [value] using bad)
    norm_num [award, win, lose] at e
  intro h i r s t lt
  have less : a i i ⬝ᵥ x s < a i i ⬝ᵥ x t := by simpa [value] using lt
  by_cases win : w (update r i s) = i
  · have win' : w (update r i t) = i := by
      by_contra lose
      exact less.not_ge (h i r s t win lose)
    simp [award, win, win']
  · simp only [award, ite_eq_right win]
    split <;> norm_num

/-- For an efficient ex-post truthful sale, a single interior cut for one bidder forces
that bidder's own-value vector to be a nonnegative multiple of the advantage vector. -/
theorem necessary (hw : Highest (value a x) w)
    (ep : ∃ p, EPIC (utility (value a x)) (award w) p) (cut : Boundary a x i) :
    Aligned (a i i) (advantage a i) := by
  by_contra bad
  obtain ⟨y, s, t, lo, hi, lt⟩ := strict_reversal cut bad
  apply lt.not_ge
  apply epic_iff_switches.mp ep i (fun _ => y) s t
  · by_contra lose
    exact hi.not_ge ((efficient_scores hw i (fun _ => y) s).2 lose)
  · intro win
    exact lo.not_ge ((efficient_scores hw i (fun _ => y) t).1 win)

end
end Vohra.SignalBoundary
