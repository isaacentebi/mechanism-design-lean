module

public import Vohra.IC.Checker

@[expose] public section

/-! Three finite restrictions of the supplied 2011 edition. Rows below are true
types. In Example 11 they are the columns of the matrix printed on page 71. -/

namespace Vohra.Examples
open IC Checker

def ex11Value : Fin 3 → Fin 3 → ℚ
  | 0, 0 => 2 | 0, 1 => 3 | 0, 2 => 0
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3
  | 2, 0 => 3 | 2, 1 => 0 | 2, 2 => 2

def ex11 : Input 3 := table ex11Value id

def ex5Types : Fin 3 → ℚ × ℚ
  | 0 => (1,0)
  | 1 => (0,1/2)
  | 2 => (0,1)

def ex5Alloc (s : Fin 3) : ℚ × ℚ :=
  let (a,b) := ex5Types s
  ((a + 2*b)/3, b/3)

def ex5Value (t : Fin 3) (q : ℚ × ℚ) : ℚ :=
  let (a,b) := ex5Types t
  a * q.1 + b * q.2

def ex5 : Input 3 := table ex5Value ex5Alloc

inductive Outcome where | a | b

def ex9Value : Fin 2 → Outcome → ℚ
  | 0, .a => 1
  | _, .a => 0
  | _, .b => 1/2

def ex9Alloc : Fin 2 → Outcome
  | 0 => .a
  | 1 => .b

def ex9 : Input 2 := table ex9Value ex9Alloc

def signature {n : ℕ} (a : Answer n) : Sum (List ℚ) (List (Floyd.Move n) × ℚ) :=
  match a with
  | .payments p => .inl ((List.finRange n).map p)
  | .cycle _ m w => .inr (m,w)

/-- Example 11. At the three pure types with the printed column valuations and identity allocation, the report cycle z to x to y to z has cost minus three. -/
theorem result11 : signature (check ex11Value id) =
    .inr ([(2,0),(0,1),(1,2)],-3) := by decide +kernel

/-- Example 5. On the three listed types, linear expected values for the two goods and the book's lottery rule give a cycle of cost minus one twelfth. -/
theorem result5 : signature (check ex5Value ex5Alloc) =
    .inr ([(2,1),(1,0),(0,2)],-1/12) := by decide +kernel

/-- Example 9. On the two valuation regions, the efficient allocation yields charges zero for a and one half for b. -/
theorem result9 : signature (check ex9Value ex9Alloc) = .inl [0,1/2] := by decide +kernel

/-- At zero charges on the three pure types in Example 11, the first profitable lie the checker
finds is x reporting y for a gain of 1. -/
theorem lie11 : audit ex11 (fun _ => 0) = some (0,1) ∧ gain ex11 (fun _ => 0) 0 1 = 1 :=
  by decide +kernel

/-- With zero charges on the three listed types in Example 5, the first profitable lie the checker
finds is (1,0) reporting (0,1) for an expected gain of 1/3. -/
theorem lie5 : audit ex5 (fun _ => 0) = some (0,2) ∧ gain ex5 (fun _ => 0) 0 2 = 1/3 :=
  by decide +kernel

/-- For Example 9’s two valuation regions, the checker finds no profitable lie or negative truthful
payoff when the efficient allocation charges 0 for a and 1/2 for b. -/
theorem check9 : audit ex9 (fun i => if i = 0 then 0 else 1/2) = none ∧
    optOut ex9 (fun i => if i = 0 then 0 else 1/2) = none := by decide +kernel

/-- For the three pure types in Example 11 with the printed column values, no pair can increase its
combined value by swapping the assigned outcomes. -/
theorem allPairs11 : ∀ i j, 0 ≤ arc ex11 i j + arc ex11 j i := by decide +kernel

/-- For the three listed types and the two-good lottery in Example 5, no pair can increase its
combined expected additive value by swapping reports. -/
theorem allPairs5 : ∀ i j, 0 ≤ arc ex5 i j + arc ex5 j i := by decide +kernel

end Vohra.Examples
