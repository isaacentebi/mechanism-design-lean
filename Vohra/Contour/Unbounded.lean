module

public import Vohra.Contour.Riemann
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! A compact convex counterexample to the unrestricted smooth claim.
At type (x,y) the menu indexed by q gives payoff 2xq − (1−y)q².
Truth chooses its maximum. Along (r,1−r²) this maximum jumps from
zero to one, although the pairing with velocity is identically zero. -/

namespace Vohra.Contour.Unbounded
open IC IC.Geometry Set MeasureTheory
open scoped ContDiff
noncomputable section

abbrev Vec := Fin 2 → ℝ

def domain : Set Vec := Icc 0 1 ∩ {t | t 0 ^ 2 + t 1 ≤ 1}

def quantity (t : Vec) : ℝ := t 0 / (1 - t 1)
def allocation (t : Vec) : Vec := ![2 * quantity t, quantity t ^ 2]
def price (t : Vec) : ℝ := quantity t ^ 2

def curve (r : ℝ) : Vec := ![r, 1 - r ^ 2]
def chord := line (curve 0) (curve 1)

/-- The part of the closed unit square where x² + y ≤ 1 is compact. -/
theorem compact : IsCompact domain :=
  isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)

/-- The part of the closed unit square where x² + y ≤ 1 is convex. -/
theorem convex : Convex ℝ domain := by
  apply (convex_Icc 0 1).inter
  intro s hs t ht a b ha hb e
  simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  calc
    _ ≤ a * (s 0 ^ 2 + s 1) + b * (t 0 ^ 2 + t 1) := by
      linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (s 0 - t 0)),
        congrArg (fun z => z * (a * s 0 ^ 2 + b * t 0 ^ 2)) e]
    _ ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hs ha, mul_le_mul_of_nonneg_left ht hb]

/-- For every (x,y) in the unit square with x² + y ≤ 1, the allocation (2q,q²) has
nonnegative coordinates when q = x/(1 − y) and q = 0 at (0,1). -/
theorem nonnegative (t : Vec) (ht : t ∈ domain) : 0 ≤ allocation t := by
  have hq : 0 ≤ quantity t := div_nonneg (ht.1.1 0) (sub_nonneg.mpr (ht.1.2 1))
  intro i
  fin_cases i
  · exact mul_nonneg (by norm_num) hq
  · exact sq_nonneg _

/-- For reports (x,y) in the unit square with x² + y ≤ 1, assigning (2q,q²) at price q² with
q = x/(1 − y) and q = 0 at (0,1) makes truth maximize the type’s dot product with the
allocation minus price. -/
theorem truthful : Obeys domain dot allocation price := by
  intro t ht s _
  have hy : 0 ≤ 1 - t 1 := sub_nonneg.mpr (ht.1.2 1)
  have ex : t 0 = (1 - t 1) * quantity t := by
    rcases hy.eq_or_lt with h | h
    · have h0 : t 0 = 0 := by nlinarith [show t 0 ^ 2 + t 1 ≤ 1 from ht.2]
      rw [← h, zero_mul, h0]
    · exact (mul_div_cancel₀ _ h.ne').symm
  simp only [dot, Matrix.vec2_dotProduct, allocation, price, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith only [mul_nonneg hy (sq_nonneg (quantity t - quantity s)),
    congrArg (fun z => z * (quantity t - quantity s)) ex]

/-- The path r ↦ (r,1 − r²) is infinitely differentiable on the real line. -/
theorem curve_smooth : ContDiff ℝ ∞ curve := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [curve] <;> fun_prop

/-- For every r in [0,1], the point (r,1 − r²) lies in the unit square and satisfies x² + y ≤
1. -/
theorem curve_mem : MapsTo curve (Icc (0 : ℝ) 1) domain := by
  intro r hr
  have sq : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact hr.1
    · exact sub_nonneg.mpr sq
  · intro i
    fin_cases i
    · exact hr.2
    · exact sub_le_self _ (sq_nonneg _)
  · simp [curve]

/-- At (0,1) the allocation (2q,q²) at price q² with q set to zero gives truthful dot-product
value minus price equal to zero. -/
theorem rent_start : rent dot allocation price (curve 0) = 0 := by
  norm_num [rent, dot, allocation, price, quantity, curve]

/-- For any nonzero real r, at (x,y) = (r,1 − r²) the allocation (2q,q²) at price q² with q =
x/(1 − y) gives truthful dot-product value minus price equal to one. -/
theorem rent_after {r : ℝ} (hr : r ≠ 0) : rent dot allocation price (curve r) = 1 := by
  simp [rent, dot, allocation, price, quantity, curve]
  field_simp
  ring

/-- For a quasilinear buyer with private dot-product values on the part of [0,1]² where x² + y ≤ 1,
assigning (2q,q²) at price q² with q = x/(1 − y) and q = 0 at (0,1) makes truthful utility jump from
0 to 1 as the type leaves (0,1) along the parabola y = 1 − x². -/
theorem discontinuous : ¬ ContinuousOn (rent dot allocation price) domain := by
  intro hu
  have e : EqOn (rent dot allocation price ∘ curve) (fun _ => 1) (Ioo (0 : ℝ) 1) :=
    fun _ hr => rent_after hr.1.ne'
  have k := e.of_subset_closure (hu.comp curve_smooth.continuous.continuousOn curve_mem)
    continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
  have z : rent dot allocation price (curve 0) = 1 := k (left_mem_Icc.mpr zero_le_one)
  linarith [rent_start]

/-- Along (x,y) = (r,1 − r²), the velocity has zero dot product with (2q,q²) for every real r
when q = x/(1 − y) and q = 0 at (0,1). -/
theorem curve_density : density allocation curve = fun _ => 0 := by
  funext r
  have d : HasDerivAt curve ![1, -(2 * r)] r := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id' r
    · simpa [curve] using (((hasDerivAt_id' r).pow 2).const_sub 1)
  rw [density, d.deriv]
  by_cases e : r = 0
  · simp [e, allocation, curve, quantity]
  · simp [allocation, curve, quantity]
    field_simp
    ring

/-- For a quasilinear buyer with private dot-product values on the part of [0,1]² where x² + y ≤ 1,
the allocation (2q,q²) with q = x/(1 − y) and q = 0 at (0,1) has line integral 1 along the chord
from (0,1) to (1,0) and 0 along the parabola y = 1 − x² between the same endpoints. -/
theorem path_values :
    IntervalIntegrable (density allocation chord) volume 0 1 ∧
    IntervalIntegrable (density allocation curve) volume 0 1 ∧
    lineIntegral allocation chord = 1 ∧ lineIntegral allocation curve = 0 := by
  have a := curve_mem (left_mem_Icc.mpr zero_le_one)
  have b := curve_mem (right_mem_Icc.mpr zero_le_one)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [chord, density_line]
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact truthful.pairwise.monotone convex (dot_affine _) a b
  · rw [curve_density]
    exact intervalIntegrable_const
  · rw [chord, lineIntegral_line, truthful.envelope convex (dot_affine _) a b,
      rent_start, rent_after one_ne_zero, sub_zero]
  · simp [lineIntegral, curve_density]

/-- Along (x,y) = (r,1 − r), the velocity has dot product one with the allocation (2q,q²) for
every nonzero real r when q = x/(1 − y). -/
theorem chord_density {r : ℝ} (hr : r ≠ 0) : density allocation chord r = 1 := by
  rw [chord, density_line]
  norm_num [direction, line, dot, quantity, allocation, curve, hr]

/-- For a quasilinear buyer with private dot-product values on the part of [0,1]² where x² + y ≤ 1,
the allocation (2q,q²) with q = x/(1 − y) and q = 0 at (0,1) has tagged Riemann line integral 1
along the chord from (0,1) to (1,0) and 0 along the parabola y = 1 − x² between the same
endpoints. -/
theorem riemann_values :
    HasRiemannIntegral (density allocation chord) 1 ∧
    HasRiemannIntegral (density allocation curve) 0 := by
  obtain ⟨il, ic, vl, vc⟩ := path_values
  constructor
  · rw [← vl]
    apply hasRiemannIntegral_of_ae_continuous il
    · refine ⟨1, fun r _ => ?_⟩
      by_cases hr : r = 0
      · simp [hr, chord, density_line, direction, dot, quantity, allocation, curve]
      · simp [chord_density hr]
    · filter_upwards [volume.ae_ne (0 : ℝ)] with r hr _
      apply (continuousAt_const (y := (1 : ℝ))).congr
      filter_upwards [eventually_ne_nhds hr] with t ht
      exact (chord_density ht).symm
  · rw [← vc]
    apply hasRiemannIntegral_of_ae_continuous ic
    · exact ⟨0, by simp [curve_density]⟩
    · rw [curve_density]
      exact Filter.Eventually.of_forall fun _ _ => continuousAt_const

/-- For a quasilinear buyer with private dot-product values on the part of [0,1]² where x² + y ≤ 1,
the unbounded nonnegative allocation (2q,q²) with q = x/(1 − y) and q = 0 at (0,1) is truthful at
price q² and passes every pairwise swap test, yet its smooth line integrals from (0,1) to (1,0) are
1 along the chord and 0 along the parabola y = 1 − x². -/
theorem counterexample :
    IsCompact domain ∧ Convex ℝ domain ∧ (∀ t ∈ domain, 0 ≤ allocation t) ∧
    ¬ BoundedOnCompacts domain allocation ∧ Implementable (restricted domain dot allocation) ∧
    Pairwise domain dot allocation ∧ ¬ Independent domain allocation (ContDiff ℝ ∞) := by
  have fail : ¬ Independent domain allocation (ContDiff ℝ ∞) := by
    intro hi
    have hc : MapsTo chord (Icc (0 : ℝ) 1) domain :=
      fun _ hr => line_mem convex (curve_mem (left_mem_Icc.mpr zero_le_one))
        (curve_mem (right_mem_Icc.mpr zero_le_one)) hr
    have e := hi.2 chord curve (by unfold chord line; fun_prop) curve_smooth hc curve_mem
      (by simp [chord]) (by simp [chord])
    linarith [path_values.2.2.1, path_values.2.2.2]
  have hi := implements_iff.mpr ⟨price, truthful⟩
  exact ⟨compact, convex, nonnegative, fun h => fail (((smooth_iff convex h).mp hi).2),
    hi, truthful.pairwise, fail⟩

end
end Vohra.Contour.Unbounded
