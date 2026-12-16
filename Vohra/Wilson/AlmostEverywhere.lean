module

public import Vohra.Wilson.Differential

@[expose] public section

/-! Page 142. Ignore one null set of reports and types together.
A continuous representative of utility is specified on the whole domain. -/

namespace Vohra.Wilson
open IC.Geometry Set Filter Topology MeasureTheory
noncomputable section

variable {K : Type} [Fintype K] {S T : Set (K → ℝ)}
  {g : (K → ℝ) → (K → ℝ)} {u p : (K → ℝ) → ℝ}

def HonestAE (S : Set (K → ℝ)) (g : (K → ℝ) → (K → ℝ)) (p : (K → ℝ) → ℝ) :=
  ∃ T ⊆ S, (∀ᵐ s ∂volume.restrict S, s ∈ T) ∧ Obeys T dot g p

private theorem full_dense (hS : Convex ℝ S) (hcl : IsClosed S)
    (hi : (interior S).Nonempty) (hT : T ⊆ S) (hae : ∀ᵐ s ∂volume.restrict S, s ∈ T) :
    closure T = S := by
  apply Subset.antisymm (closure_minimal hT hcl)
  rw [ae_restrict_iff' hcl.measurableSet] at hae
  have hd := Measure.dense_of_ae hae
  have hsub : interior S ⊆ closure T := by
    intro x hx
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨y,hy,hyU,hyS⟩ := hd.inter_nhds_nonempty
      (inter_mem hU (mem_interior_iff_mem_nhds.mp hx))
    exact ⟨y,hyU,hy hyS⟩
  have h := closure_minimal hsub isClosed_closure
  rwa [hS.closure_interior_eq_closure_of_nonempty_interior hi, hcl.closure_eq] at h

private theorem extend_support (hT : closure T = S) (hc : ContinuousOn u S)
    (h : Subgradients T g u) {s : K → ℝ} (hs : s ∈ T) :
    ∀ t ∈ S, u s + (t - s) ⬝ᵥ g s ≤ u t := by
  intro t ht
  have hleft : Continuous (fun x => u s + (x - s) ⬝ᵥ g s) :=
    continuous_const.add ((differential (g s)).continuous.comp (continuous_id.sub continuous_const))
  rw [← hT] at hc ht
  exact le_on_closure (h s hs) hleft.continuousOn hc ht

/-- Supporting planes on dense reports force a continuous utility on a closed convex domain with interior to be convex, even when the assigned vectors have no uniform bound. -/
theorem convex_of_dense_support (hS : Convex ℝ S) (hcl : IsClosed S)
    (hi : (interior S).Nonempty) (hc : ContinuousOn u S) (hT : closure T = S)
    (h : ∀ s ∈ T, ∀ t ∈ S, u s + (t - s) ⬝ᵥ g s ≤ u t) :
    ConvexOn ℝ S u := by
  refine ⟨hS, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ S := hS hx hy ha hb hab
  -- Approximate z by a report s whose reflection across s also lies in S.
  let reflect (s : K → ℝ) := s + s - z
  let U := interior S ∩ reflect ⁻¹' interior S
  have hr : Continuous reflect := (continuous_id.add continuous_id).sub continuous_const
  have hopen : IsOpen U := isOpen_interior.inter (isOpen_interior.preimage hr)
  let mid (t : K → ℝ) := (1/2 : ℝ) • z + (1/2 : ℝ) • t
  have hm : Continuous mid := by unfold mid; fun_prop
  have hmid : MapsTo mid (interior S) U := by
    intro t ht
    refine ⟨hS.combo_closure_interior_mem_interior (subset_closure hz) ht
      (by norm_num) (by norm_num) (by norm_num), ?_⟩
    have he : reflect (mid t) = t := by ext k; simp [reflect,mid]; ring
    exact show reflect (mid t) ∈ interior S by rwa [he]
  have hzU : z ∈ closure U := by
    have he : mid z = z := by ext k; simp [mid]; ring
    have hzi : z ∈ closure (interior S) := by
      rwa [hS.closure_interior_eq_closure_of_nonempty_interior hi, hcl.closure_eq]
    exact he ▸ hmid.closure hm hzi
  have hzD : z ∈ closure (U ∩ T) := by
    have hu : U ⊆ closure (U ∩ T) := fun s hs =>
      hopen.inter_closure ⟨hs, by rw [hT]; exact interior_subset hs.1⟩
    exact closure_minimal hu isClosed_closure hzU
  have hsub : closure (U ∩ T) ⊆ S :=
    closure_minimal (fun _ hs => interior_subset hs.1.1) hcl
  have hmap : MapsTo reflect (closure (U ∩ T)) S := by
    have h0 : MapsTo reflect (U ∩ T) S := fun _ hs => interior_subset hs.1.2
    simpa only [hcl.closure_eq] using h0.closure hr
  have hcont : ContinuousOn (fun s => 2 * u s - u (reflect s)) (closure (U ∩ T)) :=
    ((hc.mono hsub).const_mul 2).sub (hc.comp hr.continuousOn hmap)
  have bound (s : K → ℝ) (hs : s ∈ U ∩ T) :
      2 * u s - u (reflect s) ≤ a * u x + b * u y := by
    have h1 := mul_le_mul_of_nonneg_left (h s hs.2 x hx) ha
    have h2 := mul_le_mul_of_nonneg_left (h s hs.2 y hy) hb
    have h3 := h s hs.2 (reflect s) (interior_subset hs.1.2)
    have he : reflect s - s = s - (a • x + b • y) := by unfold reflect z; abel
    rw [he, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul] at h3
    rw [sub_dotProduct] at h1 h2
    linarith [congrArg (fun c => c * u s) hab, congrArg (fun c => c * (s ⬝ᵥ g s)) hab]
  have hb' := le_on_closure bound hcont continuousOn_const hzD
  have hz' : reflect z = z := by unfold reflect; abel
  rw [hz'] at hb'
  change u z ≤ a * u x + b * u y
  linarith

/-- On a closed convex finite-dimensional type set with nonempty interior, if payoff is the dot
product of private type and bundle minus price and honest utility is continuous throughout,
honesty is optimal after excluding a single Lebesgue null set from both types and reports exactly
when that utility is convex and its gradient equals the assigned bundle almost everywhere. -/
theorem honest_ae_iff (hS : Convex ℝ S) (hcl : IsClosed S) (hi : (interior S).Nonempty)
    (hc : ContinuousOn (rent dot g p) S) :
    HonestAE S g p ↔ ConvexOn ℝ S (rent dot g p) ∧
      ∀ᵐ s ∂volume.restrict S, HasFDerivAt (rent dot g p) (differential (g s)) s := by
  constructor
  · rintro ⟨T,hT,hae,hh⟩
    have hd := full_dense hS hcl hi hT hae
    have hs := subgradients_iff.mpr (supports_iff.mp hh)
    have hall (s : K → ℝ) (hs' : s ∈ T) := extend_support hd hc hs hs'
    have hconv := convex_of_dense_support hS hcl hi hc hd hall
    refine ⟨hconv, ?_⟩
    filter_upwards [convex_differentiable_ae hconv, hae] with s hdiff hs'
    exact support_derivative hdiff.1 hdiff.2 (hall s hs')
  · rintro ⟨hu,hd⟩
    let T := {s ∈ S | HasFDerivAt (rent dot g p) (differential (g s)) s}
    refine ⟨T, fun _ hs => hs.1, ?_, supports_iff.mpr (subgradients_iff.mp ?_)⟩
    · exact (ae_restrict_mem hcl.measurableSet).and hd
    · intro s hs t ht
      exact derivative_support hu hs.1 hs.2 ht.1

end
end Vohra.Wilson
