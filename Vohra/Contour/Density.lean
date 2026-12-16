module

public import Vohra.Contour.Paths
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-! Continuity of the scalar integrand for the Riemann version.
Near a differentiability point of utility along the path, every cluster
point of the bounded allocations still supports that utility. All such
vectors have the same pairing with the current velocity. -/

namespace Vohra.Contour
open IC IC.Geometry Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {K : Type} [Fintype K] {S : Set (K → ℝ)}
    {g : (K → ℝ) → K → ℝ} {u : (K → ℝ) → ℝ} {x : ℝ → K → ℝ} {a b : ℝ}

/-- For a finite-dimensional real path continuously differentiable on each of finitely many
adjoining closed intervals, the derivative is continuous at almost every time in their union. -/
theorem PiecewiseC1.ae_continuous_deriv (h : PiecewiseC1 x a b) :
    ∀ᵐ r : ℝ, r ∈ Icc a b → ContinuousAt (deriv x) r := by
  induction h with
  | @smooth a b hab hc =>
    filter_upwards [volume.ae_ne a, volume.ae_ne b] with r ha hb hr
    have d := hc.contDiffAt
      (Icc_mem_nhds (lt_of_le_of_ne hr.1 ha.symm) (lt_of_le_of_ne hr.2 hb))
    exact (d.derivWithin (m := 0) (by simp)).continuousAt
  | @join a b c _ _ l r =>
    filter_upwards [l, r] with t hl hr ht
    rcases le_total t b with e | e
    · exact hl ⟨ht.1, e⟩
    · exact hr ⟨e, ht.2⟩

private theorem tendsto_dot {v w : ℕ → K → ℝ} {s t : K → ℝ}
    (hv : Tendsto v atTop (𝓝 s)) (hw : Tendsto w atTop (𝓝 t)) :
    Tendsto (fun n => v n ⬝ᵥ w n) atTop (𝓝 (s ⬝ᵥ t)) := by
  have hc : Continuous (fun z : (K → ℝ) × (K → ℝ) => z.1 ⬝ᵥ z.2) :=
    continuous_fst.dotProduct continuous_snd
  exact (hc.tendsto (s, t)).comp (hv.prodMk_nhds hw)

private theorem continuous_density_at (h : Subgradients S g u) {r M : ℝ}
    (hs : ∀ᶠ t in 𝓝 r, x t ∈ S) (hb : ∀ᶠ t in 𝓝 r, ∀ k, |g (x t) k| ≤ M)
    (dx : DifferentiableAt ℝ x r) (du : DifferentiableAt ℝ (u ∘ x) r)
    (cv : ContinuousAt (deriv x) r) : ContinuousAt (density g x) r := by
  apply tendsto_of_subseq_tendsto
  intro times ht
  have bounded : ∀ᶠ n in atTop, g (x (times n)) ∈ Icc (fun _ => -M) (fun _ => M) := by
    filter_upwards [ht.eventually hb] with n hn
    exact ⟨fun i => (abs_le.mp (hn i)).1, fun i => (abs_le.mp (hn i)).2⟩
  obtain ⟨z, _, φ, hφ, hz⟩ := isCompact_Icc.tendsto_subseq' bounded.frequently
  have lim := ht.comp hφ.tendsto_atTop
  have eq : deriv (u ∘ x) r = deriv x r ⬝ᵥ z := by
    apply derivative_of_support dx du
    filter_upwards [hs] with t hts
    apply le_of_tendsto ((du.continuousAt.tendsto.comp lim).add
      (tendsto_dot (tendsto_const_nhds.sub (dx.continuousAt.tendsto.comp lim)) hz))
    filter_upwards [lim.eventually hs] with n hn
    exact h _ hn _ hts
  have eq' : deriv (u ∘ x) r = density g x r := by
    apply derivative_of_support dx du
    exact hs.mono fun t hts => h _ hs.self_of_nhds _ hts
  refine ⟨φ, ?_⟩
  rw [← eq', eq]
  exact tendsto_dot (cv.tendsto.comp lim) hz

/-- On a continuous piecewise C¹ path, bounded assigned subgradients give a
velocity pairing continuous almost everywhere, even when the assignment jumps. -/
theorem density_ae_continuous (h : Subgradients S g u) (hx : PiecewiseC1 x 0 1)
    (hs : MapsTo x (Icc (0 : ℝ) 1) S) {M : ℝ}
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, ∀ k, |g (x r) k| ≤ M) :
    ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) 1 → ContinuousAt (density g x) r := by
  have hu := utility_ac h (by rwa [uIcc_of_le zero_le_one]) hx.ac
    (M := M) (by rwa [uIcc_of_le zero_le_one])
  filter_upwards [volume.ae_ne 0, volume.ae_ne 1, hx.ae_continuous_deriv,
      hx.ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc, hu.ae_differentiableAt]
    with r h0 h1 cv dx du hr
  have nh : ∀ᶠ t in 𝓝 r, t ∈ Icc (0 : ℝ) 1 :=
    Icc_mem_nhds (lt_of_le_of_ne hr.1 h0.symm) (lt_of_le_of_ne hr.2 h1)
  exact continuous_density_at h (nh.mono (fun _ ht => hs ht)) (nh.mono hb)
    (dx (Icc_subset_uIcc hr)) (du (Icc_subset_uIcc hr)) (cv hr)

/-- If a finite-dimensional path is continuously differentiable on finitely many adjoining
closed pieces of [0,1] and the allocation coordinates share an absolute bound along it, the
dot product of velocity with allocation is bounded throughout [0,1], taking undefined
velocity as zero. -/
theorem density_bounded (hx : PiecewiseC1 x 0 1) {M : ℝ}
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, ∀ k, |g (x r) k| ≤ M) :
    ∃ C : ℝ, ∀ r ∈ Icc (0 : ℝ) 1, ‖density g x r‖ ≤ C := by
  obtain ⟨L, hl⟩ := hx.lipschitz
  refine ⟨max (max ‖density g x 0‖ ‖density g x 1‖) (∑ _ : K, (L : ℝ) * |M|), ?_⟩
  intro r hr
  rcases hr.1.eq_or_lt with e | h0
  · rw [← e]
    exact (le_max_left _ _).trans (le_max_left _ _)
  rcases hr.2.eq_or_lt with e | h1
  · rw [e]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have bd := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds h0 h1) hl
  apply le_max_of_le_right
  unfold density dotProduct
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  have bv : ‖g (x r) i‖ ≤ |M| := (hb _ hr i).trans (le_abs_self _)
  exact mul_le_mul ((norm_le_pi_norm _ i).trans bd) bv (norm_nonneg _) L.coe_nonneg

end
end Vohra.Contour
