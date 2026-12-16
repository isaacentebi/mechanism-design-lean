module

public import Vohra.Wilson.Envelope
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-! Page 142. Convex utility is locally Lipschitz inside the type set.
Apply Rademacher on a countable cover and discard the null boundary.
At a differentiability point in the interior there is only one support. -/

namespace Vohra.Wilson
open IC.Geometry Set Filter Topology MeasureTheory
noncomputable section

variable {K : Type} [Fintype K] {S : Set (K → ℝ)}
  {g : (K → ℝ) → (K → ℝ)} {u p : (K → ℝ) → ℝ}

/-- For any finite-dimensional convex type set, almost every point under restricted Lebesgue measure is interior and any fixed convex utility is differentiable there. -/
theorem convex_differentiable_ae (h : ConvexOn ℝ S u) :
    ∀ᵐ s ∂volume.restrict S, s ∈ interior S ∧ DifferentiableAt ℝ u s := by
  have neigh (s : interior S) : ∃ U, IsOpen U ∧ s.val ∈ U ∧ ∃ c, LipschitzOnWith c u U := by
    obtain ⟨c,T,hT,hc⟩ := h.locallyLipschitzOn_interior s.property
    rw [nhdsWithin_eq_nhds.mpr (isOpen_interior.mem_nhds s.property)] at hT
    exact ⟨interior T, isOpen_interior, mem_interior_iff_mem_nhds.mpr hT, c,
      hc.mono interior_subset⟩
  choose U hopen hmem hlip using neigh
  obtain ⟨L,hcount,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable U hopen
  have hdiff : ∀ᵐ s ∂volume, ∀ i ∈ L, s ∈ U i → DifferentiableAt ℝ u s := by
    apply (ae_ball_iff hcount).mpr
    intro i _
    obtain ⟨c,hc⟩ := hlip i
    filter_upwards [hc.ae_differentiableWithinAt_of_mem (μ := volume)] with s hs hsi
    exact (hs hsi).differentiableAt ((hopen i).mem_nhds hsi)
  have hb : ∀ᵐ s ∂volume, s ∉ frontier S := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using h.1.addHaar_frontier volume
  rw [ae_restrict_iff'₀ (h.1.nullMeasurableSet volume)]
  filter_upwards [hdiff,hb] with s hd hfront hs
  have hi : s ∈ interior S := by
    by_contra hn
    exact hfront ⟨subset_closure hs, hn⟩
  have hsU : s ∈ ⋃ i ∈ L, U i := by
    rw [hcover]
    exact mem_iUnion.mpr ⟨⟨s,hi⟩, hmem ⟨s,hi⟩⟩
  obtain ⟨i,hiL,hsi⟩ := mem_iUnion₂.mp hsU
  exact ⟨hi, hd i hiL hsi⟩

/-- At an interior differentiability point of utility, a vector supporting it on the whole domain must represent its derivative. -/
theorem support_derivative {s z : K → ℝ} (hs : s ∈ interior S)
    (hd : DifferentiableAt ℝ u s) (h : ∀ t ∈ S, u s + (t - s) ⬝ᵥ z ≤ u t) :
    HasFDerivAt u (differential z) s := by
  have hm : IsLocalMin (u - ⇑(differential z)) s := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hs] with t ht
    simp only [Pi.sub_apply, differential_apply]
    have h' := h t ht
    rw [sub_dotProduct] at h'
    linarith
  have he := sub_eq_zero.mp
    (hm.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub (differential z).hasFDerivAt))
  rw [← he]
  exact hd.hasFDerivAt

/-- At every type in a convex domain where utility has a derivative, that derivative supports utility against every other type. -/
theorem derivative_support (h : ConvexOn ℝ S u) {s : K → ℝ} (hs : s ∈ S)
    {D : (K → ℝ) →L[ℝ] ℝ} (hd : HasFDerivAt u D s) {t : K → ℝ} (ht : t ∈ S) :
    u s + D (t - s) ≤ u t := by
  let l := fun x : ℝ => s + x • (t - s)
  have hl : HasDerivAt l (t - s) 0 := by
    simpa [l] using ((hasDerivAt_id (0 : ℝ)).smul_const (t - s)).const_add s
  have hd' : HasFDerivAt u D (l 0) := by simpa [l]
  have lim := (hd'.comp_hasDerivAt 0 hl).tendsto_slope_zero_right
  have bound : D (t - s) ≤ u t - u s := by
    apply le_of_tendsto lim
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    have hc := h.2 hs ht (sub_nonneg.mpr hx.2) hx.1.le (sub_add_cancel _ _)
    have he : l x = (1 - x) • s + x • t := by
      unfold l
      rw [smul_sub, sub_smul, one_smul]
      abel
    simp only [Function.comp_apply, zero_add, he, show l 0 = s by simp [l], smul_eq_mul]
    rw [inv_mul_le_iff₀ hx.1]
    simp only [smul_eq_mul] at hc
    linarith
  linarith

/-- On a convex finite-dimensional set of private types with payoff equal to the dot product of
type and bundle minus price, honesty for every type against every report implies that for Lebesgue
almost every type the utility gradient equals the assigned bundle and the price equals the type’s
dot product with that gradient minus utility (6.37). -/
theorem gradient_ae (hS : Convex ℝ S) (h : Obeys S dot g p) :
    ∀ᵐ s ∂volume.restrict S, HasFDerivAt (rent dot g p) (differential (g s)) s ∧
      p s = fderiv ℝ (rent dot g p) s s - rent dot g p s := by
  obtain ⟨hc,hs⟩ := (subgradient_iff hS).mp h
  filter_upwards [convex_differentiable_ae hc] with s hd
  have hder := support_derivative hd.1 hd.2 (hs s (interior_subset hd.1))
  refine ⟨hder, ?_⟩
  rw [hder.fderiv, differential_apply, rent, dot, sub_sub_cancel]

end
end Vohra.Wilson
