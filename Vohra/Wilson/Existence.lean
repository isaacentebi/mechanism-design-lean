module

public import Vohra.Wilson.AlmostEverywhere

@[expose] public section

/-! Page 142. If only existence of prices matters, bounded allocations
let us choose a continuous utility representative without assuming one. -/

namespace Vohra.Wilson
open IC.Geometry Set MeasureTheory
open scoped NNReal
noncomputable section

variable {K : Type} [Fintype K] {S : Set (K → ℝ)}
  {g : (K → ℝ) → (K → ℝ)} {u : (K → ℝ) → ℝ}

private theorem extend_utility (h : Subgradients S g u) {M : ℝ}
    (hb : ∀ s ∈ S, ∀ k, |g s k| ≤ M) :
    ∃ U, Continuous U ∧ EqOn u U S := by
  let c : ℝ≥0 := ⟨Fintype.card K * max 0 M, by positivity⟩
  have bound (s : K → ℝ) (hs : s ∈ S) (t : K → ℝ) (ht : t ∈ S) :
      u s - u t ≤ (c : ℝ) * dist s t := by
    refine (h.bound hb hs ht).trans ?_
    calc
      _ ≤ ∑ _k : K, dist s t * max 0 M := by
        apply Finset.sum_le_sum
        intro k _
        have hk : |s k - t k| ≤ dist s t := by
          rw [dist_eq_norm]
          simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (s - t) k
        exact (mul_le_mul_of_nonneg_left (le_max_right 0 M) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hk (le_max_left _ _))
      _ = _ := by
        change _ = (Fintype.card K * max 0 M) * dist s t
        simp
        ring
  have hlip : LipschitzOnWith c u S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨bound s hs t ht, by rw [dist_comm]; exact bound t ht s hs⟩
  obtain ⟨U,hU,he⟩ := hlip.extend_real
  exact ⟨U,hU.continuous,he⟩

private theorem adjusted_rent (g : (K → ℝ) → K → ℝ) (u : (K → ℝ) → ℝ) :
    rent dot g (fun t => t ⬝ᵥ g t - u t) = u := by
  funext t
  exact sub_sub_cancel _ _

/-- On a closed convex finite-dimensional type set with nonempty interior, if payoff is the dot
product of private type and bundle minus price and bundles are uniformly bounded outside a
Lebesgue null set, some real prices make honesty optimal on a common full-measure set of types and
reports exactly when the allocation agrees almost everywhere with the gradient of a continuous
convex utility. -/
theorem prices_exist_iff (hS : Convex ℝ S) (hcl : IsClosed S) (hi : (interior S).Nonempty)
    {M : ℝ} (hb : ∀ᵐ s ∂volume.restrict S, ∀ k, |g s k| ≤ M) :
    (∃ p, HonestAE S g p) ↔
      ∃ U, ContinuousOn U S ∧ ConvexOn ℝ S U ∧
        ∀ᵐ s ∂volume.restrict S, HasFDerivAt U (differential (g s)) s := by
  have reform (U : (K → ℝ) → ℝ) (hc : ContinuousOn U S) :
      HonestAE S g (fun t => t ⬝ᵥ g t - U t) ↔
        ConvexOn ℝ S U ∧ ∀ᵐ s ∂volume.restrict S, HasFDerivAt U (differential (g s)) s := by
    have hc' : ContinuousOn (rent dot g (fun t => t ⬝ᵥ g t - U t)) S := by
      rwa [adjusted_rent]
    simpa only [adjusted_rent] using honest_ae_iff hS hcl hi hc'
  constructor
  · rintro ⟨p,T,hT,hae,hh⟩
    let B := {s ∈ T | ∀ k, |g s k| ≤ M}
    have hs : Subgradients B g (rent dot g p) := fun s h1 t h2 =>
      subgradients_iff.mpr (supports_iff.mp hh) s h1.1 t h2.1
    obtain ⟨U,hU,hEq⟩ := extend_utility hs (M := M) (fun _ hs => hs.2)
    refine ⟨U,hU.continuousOn,(reform U hU.continuousOn).mp
      ⟨B,fun _ hs => hT hs.1,hae.and hb,?_⟩⟩
    apply supports_iff.mpr
    rw [adjusted_rent]
    apply subgradients_iff.mp
    intro s hs' t ht
    rw [← hEq hs', ← hEq ht]
    exact hs s hs' t ht
  · rintro ⟨U,hU,h⟩
    exact ⟨_,(reform U hU).mpr h⟩

end
end Vohra.Wilson
