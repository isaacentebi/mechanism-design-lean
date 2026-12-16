module

public import Vohra.SignalBoundary.Pricing
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Section 4.5 permits any signal set. Both bidders here have the same
four possible signals. The first coordinate determines the winner, but
both coordinates of both signals strictly affect both winning values. -/

namespace Vohra.SignalBoundary.Binary
open IC.Interdependent Function
noncomputable section

abbrev Signal := Bool × Bool

def bit : Bool → ℝ
  | false => 0
  | true => 1

def vector (s : Signal) : Fin 2 → ℝ := ![bit s.1, bit s.2]

def weights : Weights (Fin 2) := fun i j => if i = j then ![2, 1] else ![1, 1]

def winner (r : Bool → Signal) : Bool :=
  if bit (r true).1 ≤ bit (r false).1 then false else true

def price (i : Bool) (t : Signal) : ℝ :=
  if i then 3 * bit t.1 + bit t.2 + 2 else 3 * bit t.1 + bit t.2

/-- Each binary coordinate lies between zero and one. -/
theorem bounds (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by cases b <;> norm_num [bit]

/-- At reports (x,y) and (u,w), the winning values are 2x+y+u+w and x+y+2u+w
and the respective winner prices are 3u+w and 3x+y+2. -/
theorem formulas (r : Bool → Signal) :
    let x := bit (r false).1
    let y := bit (r false).2
    let u := bit (r true).1
    let w := bit (r true).2
    value weights vector false r = 2*x + y + u + w ∧
    value weights vector true r = x + y + 2*u + w ∧
    price false (r true) = 3*u + w ∧ price true (r false) = 3*x + y + 2 := by
  simp [value, weights, vector, price]
  constructor <;> ring

/-- All coefficients are strictly positive, yet neither bidder's own vector (2,1)
is any real multiple of that bidder's advantage vector (1,0). -/
theorem nonparallel :
    (∀ i j k, 0 < weights i j k) ∧
    ∀ i, weights i i = ![2, 1] ∧ advantage weights i = ![1, 0] ∧
      ¬ ∃ c : ℝ, weights i i = c • advantage weights i := by
  constructor
  · intro i j k
    unfold weights
    split <;> fin_cases k <;> norm_num
  intro i
  refine ⟨by simp [weights], ?_, ?_⟩
  · funext k
    fin_cases k <;> norm_num [advantage, weights]
  · rintro ⟨c, eq⟩
    have h := congrFun eq 1
    norm_num [weights, advantage] at h

/-- The higher first coordinate wins with priority to bidder one at equality,
and the winner always has a highest value. -/
theorem efficient : Highest (value weights vector) winner := by
  apply highest_iff.mpr
  intro r
  unfold winner
  split <;> simp [score, advantage, weights, vector] <;> linarith

/-- At every profile the winner can afford the stated price and the losing
bidder values winning no more than the price that a win would cost. -/
theorem price_bounds (i : Bool) (r : Bool → Signal) :
    (winner r = i → price i (r (!i)) ≤ value weights vector i r) ∧
    (winner r ≠ i → value weights vector i r ≤ price i (r (!i))) := by
  have y := bounds (r false).2
  have w := bounds (r true).2
  cases i <;> cases hx : (r false).1 <;> cases hu : (r true).1 <;>
    norm_num [winner, price, value, weights, vector, hx, hu, bit] at y w ⊢ <;>
    linarith

/-- The stated winner charges and zero loser charges make truth optimal for
both bidders against every true rival signal and every alternative report. -/
theorem truthful : EPIC (utility (value weights vector)) (award winner) (charge winner price) :=
  posted_price price_bounds

/-- Either bidder can win strictly, but changing only the second bit changes own
value at an unchanged score and never changes the winner. -/
theorem comparison_fails (i : Bool) :
    (∃ r, value weights vector (!i) r < value weights vector i r) ∧
    ∃ s t, score weights vector i t ≤ score weights vector i s ∧
      weights i i ⬝ᵥ vector s < weights i i ⬝ᵥ vector t ∧
      ∀ r, winner (update r i s) = winner (update r i t) := by
  refine ⟨⟨fun j => (decide (i = j), false), ?_⟩, (false, false), (false, true), ?_, ?_, ?_⟩
  · cases i <;> norm_num [value, weights, vector, bit]
  · norm_num [score, advantage, weights, vector, bit]
  · norm_num [weights, vector, bit]
  · intro r
    cases i <;> simp [winner]

end
end Vohra.SignalBoundary.Binary
