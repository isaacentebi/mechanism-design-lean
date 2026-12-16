module

public import Vohra.Contour.Paths
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-! The converse only needs smooth tests. A smooth transition on each half
of the unit interval makes a path through any prescribed middle type.
Path independence compares the whole path and its rescaled halves with
straight segments. This gives the segment potential used by IC.Geometry. -/

namespace Vohra.Contour
open IC IC.Geometry Set MeasureTheory
open scoped ContDiff
noncomputable section

variable {K : Type} [Fintype K] {S : Set (K → ℝ)}
    {g : (K → ℝ) → K → ℝ} {x : ℝ → K → ℝ} {P : (ℝ → K → ℝ) → Prop}

/-- Along a straight path from s to t with constant velocity t − s in finite dimensions, the
dot product of velocity with any allocation equals the value at t minus the value at s of
that same allocation under dot-product values. -/
theorem density_line (g : (K → ℝ) → K → ℝ) (s t : K → ℝ) :
    density g (line s t) = direction dot g s t := by
  funext r
  have d : HasDerivAt (line s t) (t - s) r := by
    rw [show t - s = (-1 : ℝ) • s + (1 : ℝ) • t by simp [sub_eq_add_neg, add_comm]]
    exact (((hasDerivAt_id' r).const_sub 1).smul_const s).add ((hasDerivAt_id' r).smul_const t)
  rw [density, d.deriv, sub_dotProduct]
  rfl

/-- For any finite-dimensional allocation and types s and t with dot-product values, the line
integral along the straight path from s to t equals the segment integral of the difference
between their values for each allocation along the path. -/
theorem lineIntegral_line (g : (K → ℝ) → K → ℝ) (s t : K → ℝ) :
    lineIntegral g (line s t) = Geometry.integral dot g s t := by
  rw [lineIntegral, density_line]
  rfl

/-- For any finite-dimensional path and allocation and real endpoints a and b, linearly
rescaling the parameter from [0,1] to run from a to b gives the same line integral as
integrating velocity dotted with allocation from a to b, with undefined derivatives and
nonintegrable integrals taken as zero. -/
theorem lineIntegral_rescale (g : (K → ℝ) → K → ℝ) (x : ℝ → K → ℝ) (a b : ℝ) :
    lineIntegral g (fun r => x ((b - a) * r + a)) = ∫ r in a..b, density g x r := by
  have e : density g (fun r => x ((b - a) * r + a)) =
      fun r => (b - a) * density g x ((b - a) * r + a) := by
    funext r
    rw [density, deriv_comp_mul_left (b - a) (fun t => x (t + a)),
      deriv_comp_add_const, smul_dotProduct, smul_eq_mul]
    rfl
  rw [lineIntegral, e, intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_add]
  simp

private theorem smooth_via (hS : Convex ℝ S) {s m t : K → ℝ}
    (hs : s ∈ S) (hm : m ∈ S) (ht : t ∈ S) :
    ∃ x : ℝ → K → ℝ, ContDiff ℝ ∞ x ∧ MapsTo x (Icc (0 : ℝ) 1) S ∧
      x 0 = s ∧ x (1/2) = m ∧ x 1 = t := by
  refine ⟨fun r => line (line s m (Real.smoothTransition (2 * r))) t
    (Real.smoothTransition (2 * r - 1)), ?_, ?_, ?_, ?_, ?_⟩
  · unfold line
    fun_prop
  · have e (z : ℝ) : Real.smoothTransition z ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg z, Real.smoothTransition.le_one z⟩
    exact fun _ _ => line_mem hS (line_mem hS hs hm (e _)) ht (e _)
  · norm_num [Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]
  · norm_num
  · norm_num

/-- On a convex finite-dimensional type set, if an allocation’s line integrals exist and
depend only on endpoints for a path class containing all smooth paths, each such path in the
set over [0,1] has the same integral as its straight chord. -/
theorem Independent.chord (h : Independent S g P) (hS : Convex ℝ S)
    (smooth : ∀ y, ContDiff ℝ ∞ y → P y) (hx : P x) (hs : MapsTo x (Icc (0 : ℝ) 1) S) :
    lineIntegral g x = Geometry.integral dot g (x 0) (x 1) := by
  rw [← lineIntegral_line]
  apply h.2 _ _ hx (smooth _ (by unfold line; fun_prop)) hs
  · exact fun _ hr => line_mem hS (hs (left_mem_Icc.mpr zero_le_one))
      (hs (right_mem_Icc.mpr zero_le_one)) hr
  · simp
  · simp

/-- On a convex finite-dimensional type set, if line integrals along smooth paths exist and
depend only on endpoints, integrating along any such path in the set from any a to any b in
[0,1] gives the integral along the straight chord joining those points in that order. -/
theorem Independent.subinterval (h : Independent S g (ContDiff ℝ ∞)) (hS : Convex ℝ S)
    (hx : ContDiff ℝ ∞ x) (hs : MapsTo x (Icc (0 : ℝ) 1) S)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (∫ r in a..b, density g x r) = Geometry.integral dot g (x a) (x b) := by
  have hxs : MapsTo (fun r => x ((b - a) * r + a)) (Icc (0 : ℝ) 1) S := by
    intro r hr
    apply hs
    rw [show (b - a) * r + a = line a b r by simp only [line, smul_eq_mul]; ring]
    exact line_mem (convex_Icc _ _) ha hb hr
  simpa only [lineIntegral_rescale, mul_zero, zero_add, mul_one, sub_add_cancel] using
    h.chord hS (fun _ z => z) (by fun_prop) hxs

/-- On a convex finite-dimensional type set, path independence for smooth
paths alone gives a common potential for every straight segment. -/
theorem Independent.potential (h : Independent S g (ContDiff ℝ ∞)) (hS : Convex ℝ S) :
    Potential S dot g := by
  rcases S.eq_empty_or_nonempty with e | ⟨s, hs⟩
  · exact ⟨fun _ => 0, by simp [e]⟩
  refine ⟨Geometry.integral dot g s, fun m hm t ht => ?_⟩
  obtain ⟨x, hx, hxs, h0, hm', h1⟩ := smooth_via hS hs hm ht
  have a : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have b : (1/2 : ℝ) ∈ Icc 0 1 := by norm_num
  have c : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have cut : (1/2 : ℝ) ∈ uIcc 0 1 := Icc_subset_uIcc b
  obtain ⟨l, r⟩ := (IntervalIntegrable.trans_iff cut).mp (h.1 x hx hxs)
  have e := intervalIntegral.integral_add_adjacent_intervals l r
  rw [h.subinterval hS hx hxs a b, h.subinterval hS hx hxs b c,
    h.subinterval hS hx hxs a c, h0, hm', h1] at e
  linarith

/-- For convex dot-product types and any path class containing all smooth
paths, independence is equivalent to integrability and a single potential
whose differences give every path integral. -/
theorem independent_iff_potential (hS : Convex ℝ S) (smooth : ∀ y, ContDiff ℝ ∞ y → P y) :
    Independent S g P ↔ ∃ u : (K → ℝ) → ℝ, ∀ x, P x → MapsTo x (Icc (0 : ℝ) 1) S →
      IntervalIntegrable (density g x) volume 0 1 ∧ lineIntegral g x = u (x 1) - u (x 0) := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (h.mono smooth).potential hS
    refine ⟨u, fun x hx hs => ⟨h.1 x hx hs, ?_⟩⟩
    rw [h.chord hS smooth hx hs]
    exact hu _ (hs (left_mem_Icc.mpr zero_le_one)) _ (hs (right_mem_Icc.mpr zero_le_one))
  · rintro ⟨u, hu⟩
    refine ⟨fun x hx hs => (hu x hx hs).1, ?_⟩
    intro x y hx hy hxs hys h0 h1
    rw [(hu x hx hxs).2, (hu y hy hys).2, h0, h1]

/-- For one quasilinear agent with private dot-product values on a convex finite-dimensional type
set, even an unbounded allocation admits truthful real prices if no swap of two types’ allocations
raises their combined value and its line integrals along smooth paths exist and depend only on the
endpoints. -/
theorem implementable_of_smooth (hS : Convex ℝ S) (pairs : Pairwise S dot g)
    (h : Independent S g (ContDiff ℝ ∞)) : Implementable (restricted S dot g) :=
  (path_iff hS (dot_affine S)).mpr ⟨pairs, h.potential hS⟩

/-- For one quasilinear agent with private dot-product values on a convex finite-dimensional type
set and allocations bounded on compact subsets, real prices make truth optimal exactly when swapping
any two types’ allocations never raises their combined value and the allocation’s line integrals
exist and depend only on the endpoints for the chosen class of paths, which must include all smooth
paths and contain only absolutely continuous paths. -/
theorem characterization (hS : Convex ℝ S) (hb : BoundedOnCompacts S g)
    (smooth : ∀ y, ContDiff ℝ ∞ y → P y)
    (ac : ∀ y, P y → AbsolutelyContinuousOnInterval y 0 1) :
    Implementable (restricted S dot g) ↔ Pairwise S dot g ∧ Independent S g P := by
  constructor
  · intro hi
    obtain ⟨p, hp⟩ := implements_iff.mp hi
    exact ⟨hp.pairwise, (independent_ac hp hb).mono ac⟩
  · exact fun ⟨pairs, h⟩ => implementable_of_smooth hS pairs (h.mono smooth)

/-- Every infinitely differentiable path from the real line into a finite-dimensional real
coordinate space is piecewise continuously differentiable on [0,1]. -/
theorem smooth_piecewise (x : ℝ → K → ℝ) (hx : ContDiff ℝ ∞ x) :
    PiecewiseC1 x 0 1 :=
  .smooth zero_le_one (hx.of_le (by simp)).contDiffOn

/-- For one quasilinear agent with private dot-product values on a convex finite-dimensional type
set and allocations bounded on compact subsets, real prices make truth optimal exactly when swapping
any two types’ allocations never raises their combined value and the allocation’s line integrals
along all smooth paths exist and depend only on the endpoints. -/
theorem smooth_iff (hS : Convex ℝ S) (hb : BoundedOnCompacts S g) :
    Implementable (restricted S dot g) ↔ Pairwise S dot g ∧ Independent S g (ContDiff ℝ ∞) :=
  characterization hS hb (fun _ h => h) (fun y hy => (smooth_piecewise y hy).ac)

/-- For one quasilinear agent with private dot-product values on a convex finite-dimensional type
set and allocations bounded on compact subsets, real prices make truth optimal exactly when swapping
any two types’ allocations never raises their combined value and the allocation’s line integrals
along all continuous piecewise C¹ paths exist and depend only on the endpoints. -/
theorem piecewise_iff (hS : Convex ℝ S) (hb : BoundedOnCompacts S g) :
    Implementable (restricted S dot g) ↔ Pairwise S dot g ∧
      Independent S g (fun y => PiecewiseC1 y 0 1) :=
  characterization hS hb smooth_piecewise (fun _ h => h.ac)

/-- For one quasilinear agent with private dot-product values on a convex finite-dimensional type
set and allocations bounded on compact subsets, real prices make truth optimal exactly when swapping
any two types’ allocations never raises their combined value and the allocation’s line integrals
along all absolutely continuous paths exist and depend only on the endpoints. -/
theorem ac_iff (hS : Convex ℝ S) (hb : BoundedOnCompacts S g) :
    Implementable (restricted S dot g) ↔ Pairwise S dot g ∧
      Independent S g (fun y => AbsolutelyContinuousOnInterval y 0 1) :=
  characterization hS hb (fun y hy => (smooth_piecewise y hy).ac) (fun _ h => h)

end
end Vohra.Contour
