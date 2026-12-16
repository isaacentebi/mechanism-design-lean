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

/-- Example 9, page 65. The original prices are 0 and 1/2, while the highest voluntary prices are 1 and 1/2 and pass both exact audits. -/
theorem example9_prices :
    voluntarySignature (solveWithHighest ex9) = .inl ([0,1/2],[1,1/2]) ∧
    highest ex9 0 = 1 ∧ highest ex9 1 = 1/2 ∧
    audit ex9 (highest ex9) = none ∧ optOut ex9 (highest ex9) = none := by decide +kernel

/-- For equal weights on the two valuation regions of Example 9 the original charges earn 1/4 and the highest voluntary charges earn 3/4. -/
theorem example9_revenue :
    let p := price (paths (arc ex9))
    (p 0 + p 1) / 2 = 1/4 ∧ (highest ex9 0 + highest ex9 1) / 2 = 3/4 := by decide +kernel

/-- In Example 9 with equal probabilities, no truthful voluntary real payment schedule earns more than 3/4, and attaining 3/4 requires both computed maximum prices. -/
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
