module

public import Vohra.Contour.Characterization
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

/-! Regularity needed when the allocation itself can be unbounded. -/

namespace Vohra.Contour
open IC IC.Geometry Set MeasureTheory
open scoped ContDiff
noncomputable section

variable {K : Type} [Fintype K] {S : Set (K → ℝ)}
  {g : (K → ℝ) → K → ℝ} {u p : (K → ℝ) → ℝ} {x : ℝ → K → ℝ} {a b : ℝ}

/-- On an absolutely continuous path with assigned subgradients, the
integrable velocity pairing recovers utility up to every time exactly
when utility along the path is absolutely continuous. -/
theorem formula_iff_ac (h : Subgradients S g u) (hs : MapsTo x (uIcc a b) S)
    (hx : AbsolutelyContinuousOnInterval x a b) :
    (IntervalIntegrable (density g x) volume a b ∧
      ∀ t ∈ uIcc a b, (∫ r in a..t, density g x r) = u (x t) - u (x a)) ↔
      AbsolutelyContinuousOnInterval (u ∘ x) a b := by
  constructor
  · rintro ⟨hi, hf⟩
    have H := hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
    have C : AbsolutelyContinuousOnInterval (fun _ => u (x a)) a b :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    exact (H.fun_add C).congr fun t ht => eq_sub_iff_add_eq.mp (hf _ ht)
  · intro hu
    refine ⟨(formula_of_ac h hs hx hu).1, fun t ht => ?_⟩
    have sub := uIcc_subset_uIcc_left ht
    exact (formula_of_ac h (hs.mono_left sub) (hx.mono sub) (hu.mono sub)).2

/-- For one quasilinear agent with private dot-product values on a convex finite-dimensional type
set, given truthful prices and possibly unbounded allocations, the allocation’s line integrals along
all smooth paths exist and depend only on the endpoints exactly when truthful utility is absolutely
continuous along every smooth path. -/
theorem smooth_independent_iff_utility_ac (hS : Convex ℝ S) (hp : Obeys S dot g p) :
    Independent S g (ContDiff ℝ ∞) ↔
      ∀ x, ContDiff ℝ ∞ x → MapsTo x (Icc (0 : ℝ) 1) S →
        AbsolutelyContinuousOnInterval (rent dot g p ∘ x) 0 1 := by
  have h := subgradients_iff.mpr (supports_iff.mp hp)
  constructor
  · intro hi x hx hs
    apply (formula_iff_ac h (by rwa [uIcc_of_le zero_le_one])
      (smooth_piecewise x hx).ac).mp
    refine ⟨hi.1 x hx hs, fun t ht => ?_⟩
    rw [uIcc_of_le zero_le_one] at ht
    have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
    rw [hi.subinterval hS hx hs h0 ht, hp.envelope hS (dot_affine S) (hs h0) (hs ht)]
  · intro hu
    apply (independent_iff_potential hS (fun _ h => h)).mpr
    exact ⟨rent dot g p, fun y hy hs =>
      formula_of_ac h (by rwa [uIcc_of_le zero_le_one]) (smooth_piecewise y hy).ac (hu y hy hs)⟩

/-- For one quasilinear agent with private dot-product values on a convex finite-dimensional type
set, given truthful prices and possibly unbounded allocations, the allocation’s line integral along
any absolutely continuous path staying in the relative interior exists and equals the change in
truthful utility. -/
theorem interior_envelope (hS : Convex ℝ S) (hp : Obeys S dot g p)
    (hs : MapsTo x (uIcc a b) (intrinsicInterior ℝ S))
    (hx : AbsolutelyContinuousOnInterval x a b) :
    IntervalIntegrable (density g x) volume a b ∧
    (∫ r in a..b, density g x r) = rent dot g p (x b) - rent dot g p (x a) := by
  obtain ⟨hc, h⟩ := (subgradient_iff hS).mp hp
  have hl := hc.locallyLipschitzOn_intrinsicInterior.mono hs.image_subset
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hx.continuousOn)
  exact formula_of_ac h (hs.mono_right intrinsicInterior_subset) hx
    (hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hx)

/-- For one quasilinear agent with private dot-product values on a relatively open convex
finite-dimensional type set, even an unbounded allocation admits truthful real prices exactly when
swapping any two types’ allocations never raises their combined value and its line integrals along
all absolutely continuous paths exist and depend only on the endpoints. -/
theorem relatively_open_iff (hS : Convex ℝ S) (ho : intrinsicInterior ℝ S = S) :
    Implementable (restricted S dot g) ↔ Pairwise S dot g ∧
      Independent S g (fun y => AbsolutelyContinuousOnInterval y 0 1) := by
  have smooth (y : ℝ → K → ℝ) (hy : ContDiff ℝ ∞ y) :
      AbsolutelyContinuousOnInterval y 0 1 :=
    (smooth_piecewise y hy).ac
  constructor
  · intro hi
    obtain ⟨p, hp⟩ := implements_iff.mp hi
    refine ⟨hp.pairwise, (independent_iff_potential hS smooth).mpr ⟨rent dot g p, ?_⟩⟩
    exact fun y hy hs => interior_envelope hS hp (by rwa [ho, uIcc_of_le zero_le_one]) hy
  · exact fun ⟨pairs, h⟩ => implementable_of_smooth hS pairs (h.mono smooth)

end
end Vohra.Contour
