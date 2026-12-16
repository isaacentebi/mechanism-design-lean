module

public import Vohra.Voluntary.Revenue
public import Vohra.Examples

@[expose] public section

/-! Exact checks of both displayed schedules in Example 9 and the
unchanged negative certificates in Examples 5 and 11. -/

namespace Vohra.Checker
open IC Floyd Examples

def voluntarySignature {n : ℕ} (a : VoluntaryAnswer n) :
    (List ℚ × List ℚ) ⊕ (List (Move n) × ℚ) :=
  match a with
  | .payments p best => .inl ((List.finRange n).map p,(List.finRange n).map best)
  | .cycle _ m w => .inr (m,w)

/-- With no types there is no constraint to check and both schedules are empty. -/
theorem empty_prices (U : Input 0) :
    voluntarySignature (solveWithHighest U) = .inl ([],[]) := by rfl

/-- For the two private value rows (1,1/2) and (0,1/2) with the better outcome assigned, the
checker returns baseline prices (0,1/2) and highest prices (1,1/2), which make honesty maximize
value minus price and leave both types at least zero payoff (Example 9). -/
theorem example9_prices :
    voluntarySignature (solveWithHighest ex9) = .inl ([0,1/2],[1,1/2]) ∧
    highest ex9 0 = 1 ∧ highest ex9 1 = 1/2 ∧
    audit ex9 (highest ex9) = none ∧ optOut ex9 (highest ex9) = none := by decide +kernel

/-- For equally likely private value rows (1,1/2) and (0,1/2) with the better outcome assigned,
the checker’s baseline charges (0,1/2) earn 1/4 on average and its highest truthful charges
(1,1/2) with a zero outside option earn 3/4 (Example 9). -/
theorem example9_revenue :
    let p := price (paths (arc ex9))
    (p 0 + p 1) / 2 = 1/4 ∧ (highest ex9 0 + highest ex9 1) / 2 = 3/4 := by decide +kernel

/-- For equally likely private value rows (1,1/2) and (0,1/2) with the better outcome assigned,
real charges making honesty maximize value minus charge and leaving each type at least zero payoff
earn at most 3/4 on average, with equality exactly at prices (1,1/2) (Example 9). -/
theorem example9_optimal {q : Fin 2 → ℝ} (h : Honest (realTable ex9) q)
    (hi : IR (realTable ex9) q) :
    (q 0 + q 1) / 2 ≤ 3/4 ∧ ((q 0 + q 1) / 2 = 3/4 ↔ q 0 = 1 ∧ q 1 = 1/2) := by
  have a := highest_dominates h hi 0
  have b := highest_dominates h hi 1
  rw [example9_prices.2.1,Rat.cast_one] at a
  rw [example9_prices.2.2.1] at b
  norm_num at b
  exact ⟨by linarith,fun e => ⟨by linarith,by linarith⟩,fun e => by rw [e.1,e.2]; norm_num⟩

/-- On the printed restrictions of Examples 5 and 11 the combined checker returns the same negative cycles with weights −1/12 and −3. -/
theorem negative_examples :
    voluntarySignature (solveWithHighest ex5) = .inr ([(2,1),(1,0),(0,2)],-1/12) ∧
    voluntarySignature (solveWithHighest ex11) = .inr ([(2,0),(0,1),(1,2)],-3) :=
  by decide +kernel

end Vohra.Checker
