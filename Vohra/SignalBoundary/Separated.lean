module

public import Vohra.SignalBoundary.Pricing
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Strict switches and an open signal set alone do not suffice. The
cutoffs in this example fall in gaps between two open rectangles. -/

namespace Vohra.SignalBoundary.Separated
open IC.Interdependent Function Set
noncomputable section

def domain : Set (Fin 2 → ℝ) :=
  {z | (z 0 ∈ Ioo 1 2 ∨ z 0 ∈ Ioo 4 5) ∧ z 1 ∈ Ioo 0 1}

abbrev Signal := ↥domain
def vector : Signal → Fin 2 → ℝ := Subtype.val
def low : Signal := ⟨![3/2, 1/2], by norm_num [domain]⟩
def high : Signal := ⟨![9/2, 1/2], by norm_num [domain]⟩

def weights : Weights (Fin 2) := fun i j =>
  if i = j then (if i then ![3, 1] else ![2, 1]) else ![1, 1]

def winner (r : Bool → Signal) : Bool :=
  if 4 < vector (r false) 0 ∧ vector (r true) 0 < 2 then false else true

def price (i : Bool) (t : Signal) : ℝ :=
  if i then (if 4 < vector t 0 then 9 + vector t 0 + vector t 1 else 0)
  else 4 + 3 * vector t 0 + vector t 1

/-- The signal space is a nonempty open subset of the plane. -/
theorem open_signals : IsOpen (range vector) ∧ (interior (range vector)).Nonempty := by
  have op : IsOpen (range vector) := by
    unfold vector
    rw [Subtype.range_coe]
    exact ((isOpen_Ioo.preimage (continuous_apply 0)).union
      (isOpen_Ioo.preimage (continuous_apply 0))).inter (isOpen_Ioo.preimage (continuous_apply 1))
  exact ⟨op, by rw [op.interior_eq]; exact ⟨_, mem_range_self low⟩⟩

/-- Every signal has a first coordinate between one and two or between four and
five and a second coordinate strictly between zero and one. -/
theorem regions (s : Signal) :
    ((1 < vector s 0 ∧ vector s 0 < 2) ∨ (4 < vector s 0 ∧ vector s 0 < 5)) ∧
    0 < vector s 1 ∧ vector s 1 < 1 := s.property

/-- The respective advantage scores are the first coordinate and twice the first coordinate. -/
theorem scores (s : Signal) :
    score weights vector false s = vector s 0 ∧
    score weights vector true s = 2 * vector s 0 := by
  simp only [score, Matrix.vec2_dotProduct]
  norm_num [advantage, weights]

/-- Every coefficient is positive and each bidder can switch strictly at one
fixed rival report despite having nonparallel own and advantage vectors. -/
theorem strict_switches :
    (∀ i j k, 0 < weights i j k) ∧
    ∀ i, Crosses weights vector i ∧ ¬ ∃ c : ℝ, weights i i = c • advantage weights i := by
  constructor
  · intro i j k
    cases i <;> cases j <;> fin_cases k <;> norm_num [weights]
  intro i
  constructor
  · refine ⟨if i then high else low, high, low, ?_⟩
    cases i <;> simp [(scores _).1, (scores _).2] <;> norm_num [vector, low, high]
  · rintro ⟨c, eq⟩
    have h := congrFun eq 1
    cases i <;> norm_num [advantage, weights] at h

/-- Bidder one wins only with a high first coordinate against a low one,
and the selected bidder always has strictly greater value. -/
theorem efficient :
    Highest (value weights vector) winner ∧
    ∀ r, value weights vector (!(winner r)) r < value weights vector (winner r) r := by
  have strict (r : Bool → Signal) :
      score weights vector (!(winner r)) (r (!(winner r))) <
      score weights vector (winner r) (r (winner r)) := by
    rcases (regions (r false)).1 with a | a <;> rcases (regions (r true)).1 with b | b <;>
      unfold winner <;> split <;> simp [(scores _).1, (scores _).2] at * <;> grind
  refine ⟨highest_iff.mpr (fun r => (strict r).le), fun r => ?_⟩
  rw [← sub_pos, value_gap]
  exact sub_pos.mpr (strict r)

/-- Charging a winning first bidder 4+3u+w and a winning second bidder zero
against a low rival or 9+x+y against a high rival makes truthful reporting optimal. -/
theorem truthful : EPIC (utility (value weights vector)) (award winner) (charge winner price) := by
  apply posted_price
  intro i r
  obtain ⟨a, y⟩ := regions (r false)
  obtain ⟨b, w⟩ := regions (r true)
  cases i <;> simp only [value, Matrix.vec2_dotProduct] <;> simp [weights, winner, price] <;> grind

/-- Neither bidder has an interior cutoff, even though each can win and lose
strictly at the same rival signal on this open domain. -/
theorem no_boundary (i : Bool) : Crosses weights vector i ∧ ¬ Boundary weights vector i := by
  let : Nonempty Signal := ⟨low⟩
  refine ⟨(strict_switches.2 i).1, fun h => ?_⟩
  obtain ⟨c, _, eq⟩ := necessary efficient.1 ⟨_, truthful⟩ h
  exact (strict_switches.2 i).2 ⟨c, eq⟩

end
end Vohra.SignalBoundary.Separated
