module

public import Vohra.Border.Optimal
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

namespace Vohra.Polymatroid
open Finset
noncomputable section

variable {E : Type} [Fintype E]

/-- A vector on a finite set belongs to the convex hull of a finite family if each linear objective
is at least as large at some member of that family. -/
theorem mem_hull_of_domination {C : Set (E → ℝ)} (fin : C.Finite) {x : E → ℝ}
    (best : ∀ c : E → ℝ, ∃ y ∈ C, ∑ i, c i * x i ≤ ∑ i, c i * y i) :
    x ∈ convexHull ℝ C := by
  classical
  by_contra outside
  obtain ⟨l, b, low, high⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ C) (fin.isCompact_convexHull ℝ).isClosed outside
  let e (i : E) : E → ℝ := Pi.single i 1
  have eval (y : E → ℝ) : ∑ i, l (e i) * y i = l y := by
    have expand : ∑ i, y i • e i = y := by
      funext j
      simp [e, Pi.single_apply, mul_ite]
    conv_rhs => rw [← expand, map_sum]
    exact sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨y, hy, cmp⟩ := best (fun i => l (e i))
  rw [eval, eval] at cmp
  exact high.not_ge (cmp.trans (low y (subset_convexHull ℝ _ hy)).le)

/-- A weighted average of two real numbers with nonnegative weights summing to one preserves any
common upper bound. -/
theorem weighted_bound {x y a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (one : a + b = 1)
    (hx : x ≤ r) (hy : y ≤ r) : a * x + b * y ≤ r := by
  calc
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by rw [← add_mul, one, one_mul]

/-- If two real numbers share an upper bound and their weighted average with strictly positive
weights summing to one reaches it, then the first number reaches it. -/
theorem tight_left {x y a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (one : a + b = 1)
    (hx : x ≤ r) (hy : y ≤ r) (eq : a * x + b * y = r) : x = r := by
  by_contra ne
  have lt := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx.lt_of_ne ne) ha)
    (mul_le_mul_of_nonneg_left hy hb.le)
  rw [← add_mul, one, one_mul, eq] at lt
  exact (lt_irrefl _ lt)

omit [Fintype E] in
/-- For any finite subset and real coefficients, summing a linear combination of two functions over
the subset gives the same linear combination of their sums. -/
theorem sum_mix (s : Finset E) (x y : E → ℝ) (a b : ℝ) :
    ∑ i ∈ s, (a • x + b • y) i = a * (∑ i ∈ s, x i) + b * ∑ i ∈ s, y i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]

end
end Vohra.Polymatroid
