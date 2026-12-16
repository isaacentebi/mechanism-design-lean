module

public import Vohra.IC.Decomposable
public import Vohra.IC.Lines
public import Vohra.Examples
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! The full simplex of Example 11, including the two line integrals on page
71. The three columns of the printed matrix are the three pure types. -/

namespace Vohra.Examples.Simplex
open IC IC.Geometry Set MeasureTheory
noncomputable section

abbrev Vec := Fin 3 → ℝ

def domain : Set Vec :=
  {t | (∀ i, 0 ≤ t i) ∧ t 0 + t 1 + t 2 = 1}

def v (t r : Vec) : ℝ :=
  (2 * t 0 + 3 * t 2) * r 0 + (3 * t 0 + 2 * t 1) * r 1 + (3 * t 1 + 2 * t 2) * r 2

def vertex (i : Fin 3) : Vec := fun j => if i = j then 1 else 0

theorem mem (i : Fin 3) : vertex i ∈ domain := by
  constructor
  · intro j
    unfold vertex
    split <;> norm_num
  · fin_cases i <;> norm_num [vertex]

/-- When the report itself determines the lottery and private values interpolate linearly from
(2,3,0), (0,2,3) and (3,0,2) at the vertices of the three-outcome probability simplex, expected
values for all pairs of vertex types and reports match the checker’s rational table (Example 11). -/
theorem agrees (t r : Fin 3) : v (vertex t) (vertex r) = (ex11 t r : ℝ) := by
  fin_cases t <;> fin_cases r <;> norm_num [v, vertex, ex11, table, ex11Value]

theorem convex : Convex ℝ domain := by
  intro s hs t ht a b ha hb e
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hs.1 i)) (mul_nonneg hb (ht.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [congrArg (fun c => a * c) hs.2, congrArg (fun c => b * c) ht.2]

theorem affine : AffineValues domain v := by
  intro s _ t _ a b _ _ _ z
  simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- On the full three-outcome probability simplex, if each report gives its own lottery and
private values interpolate linearly from (2,3,0), (0,2,3) and (3,0,2) at the vertices, no two
types can raise their combined expected value by swapping lotteries (Example 11). -/
theorem pairs : Pairwise domain v id := by
  intro s _ t _
  simp only [v, id_eq]
  linarith only [sq_nonneg (s 0 - t 0), sq_nonneg (s 1 - t 1), sq_nonneg (s 2 - t 2),
    sq_nonneg ((s 0 - t 0) + (s 1 - t 1) + (s 2 - t 2))]

private theorem linear_integral (c : ℝ) :
    (∫ r in (0 : ℝ)..1, r + c) = 1/2 + c := by
  have hi : IntervalIntegrable (fun r : ℝ => r) volume 0 1 := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi
    (intervalIntegrable_const (c := c)), integral_id, intervalIntegral.integral_const]
  norm_num

/-- On the three-outcome probability simplex with each report used as its lottery and private
values interpolated linearly from (2,3,0), (0,2,3) and (3,0,2) at x, y and z respectively, the
integral of directional expected value from x to y is −3/2 directly and 3 via z (Example 11). -/
theorem path_values :
    integral v id (vertex 0) (vertex 1) = -3/2 ∧
    integral v id (vertex 0) (vertex 2) + integral v id (vertex 2) (vertex 1) = 3 := by
  have a : direction v id (vertex 0) (vertex 1) = fun r => r + (-2) := by
    funext r
    norm_num [direction, line, v, vertex]
    ring
  have b : direction v id (vertex 0) (vertex 2) = fun r => r + 1 := by
    funext r
    norm_num [direction, line, v, vertex]
    ring
  have c : direction v id (vertex 2) (vertex 1) = fun r => r + 1 := by
    funext r
    norm_num [direction, line, v, vertex]
    ring
  unfold Geometry.integral
  rw [a, b, c, linear_integral, linear_integral]
  norm_num

/-- On the three-outcome probability simplex with each report used as its lottery and private
values interpolated linearly from (2,3,0), (0,2,3) and (3,0,2) at the vertices, splitting a step
along its segment never increases cost and real charges can make honesty maximize expected value
minus charge on each segment but never on the full simplex (Example 11, 4.2.13). -/
theorem segment_counterexample :
    Decomposes domain v id ∧
    (∀ a ∈ domain, ∀ b ∈ domain, Implementable (restricted (segment ℝ a b) v id)) ∧
    ¬Implementable (restricted domain v id) := by
  refine ⟨pairs.decomposes convex affine, fun a ha b hb =>
    implements_iff.mpr (pairs.segment_prices convex affine ha hb), ?_⟩
  intro h
  obtain ⟨u, hu⟩ := ((path_iff convex affine).mp h).2
  obtain ⟨p, q⟩ := path_values
  linarith [hu _ (mem 0) _ (mem 1), hu _ (mem 0) _ (mem 2), hu _ (mem 2) _ (mem 1)]

/-- When every three-outcome probability vector gives its own lottery and private values
interpolate linearly from (2,3,0), (0,2,3) and (3,0,2) at the vertices, splitting a step along its
segment never raises cost and each collinear subset admits charges making honesty maximize
expected value minus charge, yet no charges work on the whole simplex (Example 11, 4.2.13). -/
theorem line_counterexample :
    Decomposes domain v id ∧
    (∀ D ⊆ domain, CollinearTypes D → Implementable (restricted D v id)) ∧
    ¬Implementable (restricted domain v id) :=
  ⟨segment_counterexample.1, fun _ sub col =>
    OnSegments.lines segment_counterexample.2.1 sub col, segment_counterexample.2.2⟩

end
end Vohra.Examples.Simplex
