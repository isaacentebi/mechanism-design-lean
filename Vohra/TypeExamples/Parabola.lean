module

public import Vohra.IC.Decomposable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-! Example 12, p. 72. The same polynomial extends the allocation outside
the unit interval for integration. It is a probability on the type domain. -/

namespace Vohra.Examples.Parabola
open IC IC.Geometry Set MeasureTheory
noncomputable section

def allocation (r : ℝ) := -(2*r - 1)^2 + 1

def value (t q : ℝ) := t * q

def primitive (r : ℝ) := 2 * r^2 - (4/3) * r^3

/-- The quadratic allocation is a valid probability for every report in the unit interval. -/
theorem feasible : MapsTo allocation (Icc 0 1) (Icc 0 1) := by
  rintro r ⟨hr, hr'⟩
  unfold allocation
  constructor
  · nlinarith
  · linarith [sq_nonneg (2*r - 1)]

/-- The cubic primitive differentiates to the quadratic allocation at every real argument. -/
theorem derivative (r : ℝ) : HasDerivAt primitive (allocation r) r := by
  have h := hasDerivAt_id' r
  convert ((h.pow 2).const_mul 2).sub ((h.pow 3).const_mul (4/3)) using 1
  · rfl
  · simp [allocation]
    ring

/-- On every absolutely continuous real path, integrating the quadratic
allocation against the change in type gives the change in its cubic primitive. -/
theorem along_path {a b : ℝ} {x : ℝ → ℝ} (hx : AbsolutelyContinuousOnInterval x a b) :
    IntervalIntegrable (fun r => allocation (x r) * deriv x r) volume a b ∧
    (∫ r in a..b, allocation (x r) * deriv x r) = primitive (x b) - primitive (x a) := by
  have cont : Continuous allocation := by unfold allocation; fun_prop
  refine ⟨hx.intervalIntegrable_deriv.continuousOn_mul (cont.comp_continuousOn hx.continuousOn), ?_⟩
  have ac : AbsolutelyContinuousOnInterval (primitive ∘ x) a b := by
    have sq := hx.fun_mul hx
    simpa only [primitive, Function.comp_def, pow_succ, pow_zero, one_mul] using
      (sq.const_mul 2).fun_sub ((sq.fun_mul hx).const_mul (4/3))
  change _ = (primitive ∘ x) b - (primitive ∘ x) a
  rw [← ac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hx.ae_differentiableAt] with r hr hmem
  exact ((derivative (x r)).comp r (hr (uIoc_subset_uIcc hmem)).hasDerivAt).deriv.symm

/-- For any two absolutely continuous real paths on [0,1] with the same starting and ending
values, integrating 1 − (2r − 1)² against the change in type r gives the same answer along both
paths, even with reversals (Example 12). -/
theorem path_independent {x y : ℝ → ℝ} (hx : AbsolutelyContinuousOnInterval x 0 1)
    (hy : AbsolutelyContinuousOnInterval y 0 1) (start : x 0 = y 0) (finish : x 1 = y 1) :
    (∫ r in (0 : ℝ)..1, allocation (x r) * deriv x r) =
    (∫ r in (0 : ℝ)..1, allocation (y r) * deriv y r) := by
  rw [(along_path hx).2, (along_path hy).2, start, finish]

/-- With linear expected value on the unit interval the cubic gives a potential for all segments. -/
theorem potential : Potential (Icc 0 1) value allocation := by
  refine ⟨primitive, fun s _ t _ => ?_⟩
  have smooth : ContDiff ℝ 1 (line s t) := by
    unfold line
    simp only [smul_eq_mul]
    fun_prop
  have d (r : ℝ) : HasDerivAt (line s t) (t - s) r := by
    have h := hasDerivAt_id' r
    unfold line
    simp only [smul_eq_mul]
    convert ((h.const_sub 1).mul_const s).add (h.mul_const t) using 1
    ring
  have h := (along_path (a := 0) (b := 1)
    smooth.contDiffOn.absolutelyContinuousOnInterval).2
  rw [line_one, line_zero] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [direction, value, (d r).deriv]
  ring

/-- For a risk-neutral buyer whose report r in [0,1] wins one good with probability 1 − (2r − 1)²,
the probability falls from one at 1/2 to zero at 1, giving a round-trip cost of −1/2 when each
type is its value for the good (Example 12). -/
theorem negative_pair :
    allocation (1/2) = 1 ∧ allocation 1 = 0 ∧
    arc (table value allocation) (1/2) 1 + arc (table value allocation) 1 (1/2) = -1/2 := by
  norm_num [allocation, value, table, arc]

/-- With the dot-product value of Example 12, splitting the arc from one
half to one at three quarters increases its cost, violating decomposition monotonicity. -/
theorem dot_product_fails_to_decompose :
    AffineValues (Icc 0 1) value ∧
    arc (table value allocation) (1/2) 1 = -1 ∧
    arc (table value allocation) (1/2) (3/4) + arc (table value allocation) (3/4) 1 = -15/16 ∧
    ¬Decomposes (Icc 0 1) value allocation := by
  refine ⟨?_, by norm_num [arc, table, value, allocation],
    by norm_num [arc, table, value, allocation], ?_⟩
  · intro s _ t _ a b _ _ _ q
    simp only [value, smul_eq_mul]
    ring
  · intro h
    have mid : (3/4 : ℝ) ∈ segment ℝ (1/2 : ℝ) 1 := by
      rw [segment_eq_Icc (by norm_num)]
      norm_num
    have k := h (1/2) (by norm_num) 1 (by norm_num) _ mid
    norm_num [arc, table, value, allocation] at k

/-- For one buyer with private value in [0,1] who wins with probability 1 − (2r − 1)² at report r,
the integral along polygonal paths depends only on the endpoints, yet the cycle between 1/2 and 1
costs −1/2 and rules out all charges making honesty maximize expected value minus charge (Example
12). -/
theorem example12 :
    MapsTo allocation (Icc 0 1) (Icc 0 1) ∧
    Potential (Icc 0 1) value allocation ∧
    Polygonal (Icc 0 1) (Geometry.integral value allocation) ∧
    ¬Pairwise (Icc 0 1) value allocation ∧
    ¬Implementable (restricted (Icc 0 1) value allocation) := by
  have fail : ¬Pairwise (Icc 0 1) value allocation := by
    intro h
    have k := h (1/2) (by norm_num) 1 (by norm_num)
    norm_num [value, allocation] at k
  refine ⟨feasible, potential, potential.polygonal, fail, ?_⟩
  intro h
  obtain ⟨_, hp⟩ := implements_iff.mp h
  exact fail hp.pairwise

end
end Vohra.Examples.Parabola
