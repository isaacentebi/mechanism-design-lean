module

public import Vohra.IC.Decomposable
public import Vohra.Examples

@[expose] public section

/-! Examples 5 and 6, pp. 50 and 53. Pairwise comparisons range over all
types. A single three-report cycle suffices to rule out every payment rule. -/

namespace Vohra.Examples
open IC IC.Geometry Set
noncomputable section

private theorem negative_triangle {T A : Type} {S : Set T} {v : T → A → ℝ} {g : T → A}
    {x y z : T} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (neg : arc (table v g) x y + arc (table v g) y z + arc (table v g) z x < 0) :
    ¬Implementable (restricted S v g) := by
  intro hi
  obtain ⟨_, hp⟩ := implements_iff.mp hi
  simp only [arc, table] at neg
  linarith [hp y hy x hx, hp z hz y hy, hp x hx z hz]

namespace TwoGoods

abbrev Point := ℝ × ℝ

def square : Set Point := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

def allocation (r : Point) : Point := ((r.1 + 2 * r.2) / 3, r.2 / 3)

def value (t q : Point) := t.1 * q.1 + t.2 * q.2

/-- At every report in the unit square, both marginal probabilities lie in the unit interval. -/
theorem feasible : MapsTo allocation square square := by
  rintro ⟨x, y⟩ ⟨⟨hx, hx'⟩, hy, hy'⟩
  simp only [allocation, square, mem_prod, mem_Icc] at *
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- For any report (x,y) in [0,1]², a lottery over nothing, the first good and both goods gives
probabilities (x + 2y)/3 and y/3 for the two goods and the corresponding expected value for any
risk-neutral buyer with additive item values and zero value for nothing. -/
theorem lottery {r : Point} (hr : r ∈ square) :
    ∃ p₀ p₁ p₁₂ : ℝ, 0 ≤ p₀ ∧ 0 ≤ p₁ ∧ 0 ≤ p₁₂ ∧ p₀ + p₁ + p₁₂ = 1 ∧
      p₁ + p₁₂ = (allocation r).1 ∧ p₁₂ = (allocation r).2 ∧
      ∀ t, p₁ * t.1 + p₁₂ * (t.1 + t.2) = value t (allocation r) := by
  have h := feasible hr
  refine ⟨1 - (allocation r).1, (allocation r).1 - (allocation r).2, (allocation r).2,
    sub_nonneg.mpr h.1.2, ?_, h.2.1, by ring, by ring, rfl, fun t => ?_⟩
  · simp only [allocation]
    linarith [hr.1.1, hr.2.1]
  · unfold value
    ring

/-- If the two awards had to be mutually exclusive, the report (1,1)
would require total probability four thirds. -/
theorem exclusive_fails :
    (1, 1) ∈ square ∧ (allocation (1, 1)).1 + (allocation (1, 1)).2 = 4/3 := by
  norm_num [allocation, square]

/-- Every pair of reports for the printed linear lottery has round-trip
cost equal to one third of the squared difference of the two value sums. -/
theorem pair_cost (s t : Point) :
    arc (table value allocation) s t + arc (table value allocation) t s =
      ((s.1 + s.2) - (t.1 + t.2)) ^ 2 / 3 := by
  simp only [arc, table, value, allocation]
  ring

/-- The risk-neutral two-good lottery passes the pairwise test for all reports in the square. -/
theorem pairs : Pairwise square value allocation := by
  intro s _ t _
  have k := pair_cost s t
  simp only [arc, table] at k
  linarith [sq_nonneg ((s.1 + s.2) - (t.1 + t.2))]

/-- The matrix of Example 5 passes all pairs on the square, yet its
nonnegative quadratic form vanishes on the nonzero difference (1,−1). -/
theorem semidefinite_only :
    Pairwise square value allocation ∧
    (∀ d, 0 ≤ value d (allocation d)) ∧
    ∃ s ∈ square, ∃ t ∈ square, s ≠ t ∧ value (s - t) (allocation (s - t)) = 0 := by
  refine ⟨pairs, ?_, (1, 0), by norm_num [square], (0, 1), by norm_num [square],
    by norm_num, by norm_num [value, allocation]⟩
  intro d
  simp only [value, allocation]
  linarith [sq_nonneg (d.1 + d.2)]

def sample (i : Fin 3) : Point := ((ex5Types i).1, (ex5Types i).2)

/-- The three listed types under the real lottery give the exact rational table of Example 5. -/
theorem agrees (t r : Fin 3) : value (sample t) (allocation (sample r)) = (ex5 t r : ℝ) := by
  simp [sample, allocation, value, ex5, table, ex5Value, ex5Alloc]

/-- At the three listed types the risk-neutral allocation gives successive
arc costs of one twelfth, one sixth and minus one third. -/
theorem arc_costs :
    arc (table value allocation) (1, 0) (0, 1/2) = 1/12 ∧
    arc (table value allocation) (0, 1/2) (0, 1) = 1/6 ∧
    arc (table value allocation) (0, 1) (1, 0) = -1/3 := by
  norm_num [arc, table, value, allocation]

/-- With additive private values and report (x,y) giving probabilities (x + 2y)/3 and y/3 of the
two goods, the report-to-truth cycle (1,0) → (0,1/2) → (0,1) → (1,0) costs −1/12 in expected gross
losses (Example 5). -/
theorem cycle :
    arc (table value allocation) (1, 0) (0, 1/2) +
      arc (table value allocation) (0, 1/2) (0, 1) +
      arc (table value allocation) (0, 1) (1, 0) = -1/12 := by
  rw [arc_costs.1, arc_costs.2.1, arc_costs.2.2]
  norm_num

/-- For a buyer with additive private values in [0,1]² and zero for nothing, giving the two goods
with probabilities (x + 2y)/3 and y/3 at report (x,y), allowing joint awards, prevents any pair
from gaining in total by swapping lotteries, yet a cycle costing −1/12 rules out all charges
making honesty maximize expected value minus charge (Example 5). -/
theorem example5 :
    MapsTo allocation square square ∧ Pairwise square value allocation ∧
      ¬Implementable (restricted square value allocation) := by
  refine ⟨feasible, pairs, ?_⟩
  exact negative_triangle (x := (1, 0)) (y := (0, 1/2)) (z := (0, 1))
    (by norm_num [square]) (by norm_num [square]) (by norm_num [square])
    (by rw [cycle]; norm_num)

end TwoGoods

namespace Thirds

inductive Choice where
  | a | b | c

def allocation (t : ℝ) : Choice := if t ≤ 1/3 then .a else if t ≤ 2/3 then .b else .c

def value (t : ℝ) : Choice → ℝ
  | .a => if t ≤ 2/3 then 0 else 3*t - 2
  | .b => 3*t
  | .c => if t ≤ 1/3 then 2 - 3*t else 3*t

/-- On the full unit interval each private value in Example 6 is convex,
including at the breakpoints one third and two thirds. -/
theorem convex (o : Choice) : ConvexOn ℝ (Icc 0 1) (fun t => value t o) := by
  have aff (a b : ℝ) : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t => a * t + b) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x _ y _ u v _ _ e
    simp only [smul_eq_mul]
    linarith [congrArg (fun r => b * r) e]
  cases o with
  | a =>
    have e : (fun t => value t .a) = (fun _ => (0 : ℝ)) ⊔ (fun t => 3*t + (-2)) := by
      funext t
      change value t .a = max 0 (3*t + (-2))
      simp only [value]
      split
      · exact (max_eq_left (by linarith)).symm
      · rw [max_eq_right (by linarith)]; ring
    rw [e]
    exact (convexOn_const 0 (convex_Icc _ _)).sup (aff 3 (-2))
  | b => simpa [value] using aff 3 0
  | c =>
    have e : (fun t => value t .c) = (fun t => -3*t + 2) ⊔ (fun t => 3*t + 0) := by
      funext t
      change value t .c = max (-3*t + 2) (3*t + 0)
      simp only [value]
      split
      · rw [max_eq_left (by linarith)]; ring
      · rw [max_eq_right (by linarith)]; ring
    rw [e]
    exact (aff (-3) 2).sup (aff 3 0)

/-- The three-region allocation passes every pair on the unit interval, including both cutoffs. -/
theorem pairs : Pairwise (Icc 0 1) value allocation := by
  rintro s ⟨hs, _⟩ t ⟨ht, _⟩
  unfold allocation
  split_ifs <;> simp only [value] <;> (try split_ifs) <;> linarith

/-- For types t in [0,1] with values max(0,3t − 2), 3t and max(2 − 3t,3t) assigned the first
outcome through 1/3, the second through 2/3 and the third thereafter, the report-to-truth cycle 0
→ 1/2 → 1 → 0 costs −1/2 (Example 6). -/
theorem cycle :
    arc (table value allocation) 0 (1/2) + arc (table value allocation) (1/2) 1 +
      arc (table value allocation) 1 0 = -1/2 := by
  norm_num [arc, table, value, allocation]

/-- For the three-region rule, splitting the arc from one to zero at
one half raises its cost from minus two to zero. -/
theorem split_cost :
    arc (table value allocation) 1 0 = -2 ∧
    arc (table value allocation) 1 (1/2) + arc (table value allocation) (1/2) 0 = 0 := by
  norm_num [arc, table, value, allocation]

/-- For private types t in [0,1] with convex values max(0,3t − 2), 3t and max(2 − 3t,3t),
assigning the first outcome through 1/3, the second through 2/3 and the third thereafter prevents
gains from pairwise swaps, yet splitting a step can raise its cost and no charges make truth
maximize value minus charge (Example 6). -/
theorem example6 :
    (∀ o, ConvexOn ℝ (Icc 0 1) (fun t => value t o)) ∧
    Pairwise (Icc 0 1) value allocation ∧
    ¬Implementable (restricted (Icc 0 1) value allocation) ∧
    ¬Decomposes (Icc 0 1) value allocation := by
  refine ⟨convex, pairs, ?_, ?_⟩
  · exact negative_triangle (x := 0) (y := 1/2) (z := 1)
      (by norm_num) (by norm_num) (by norm_num) (by rw [cycle]; norm_num)
  · intro h
    have mid : (1/2 : ℝ) ∈ segment ℝ (1 : ℝ) 0 :=
      ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    linarith [h 1 (by norm_num) 0 (by norm_num) _ mid, split_cost.1, split_cost.2]

end Thirds
end
end Vohra.Examples
