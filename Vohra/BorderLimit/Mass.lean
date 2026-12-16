module

public import Vohra.BorderLimit.Cells
public import Vohra.Continuous.Border

@[expose] public section

/-! Continuity of the distribution function on the closed interval
suffices to make the maximum probability of a bin tend to zero.
No bound on the density is needed. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Filter Vohra.Continuous.Grid
open Vohra.Continuous (Law)
open scoped Topology
noncomputable section

variable {n : ℕ} (F : Law 0 1)

theorem no_atom (t : ℝ) : ∀ᵐ u ∂F.μ, u ≠ t := by
  have ha : F.μ ≪ volume := (withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous
  exact ha.ae_le (volume.ae_ne t)

theorem cell_ae (k : Bin n) : cell k =ᵐ[F.μ] Ioc (low k) (high k) := by
  filter_upwards [F.ae_mem,no_atom F (low k),no_atom F (high k)] with t ht hl hh
  constructor
  · intro hm
    have hc := contains n ht
    rw [show index n t = k from hm] at hc
    exact ⟨lt_of_le_of_ne hc.1 hl.symm,hc.2⟩
  intro hi
  exact cell_open k ⟨hi.1,lt_of_le_of_ne hi.2 hh⟩

theorem interval_mass {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a ≤ b) :
    F.μ.real (Ioc a b) = F.cdf b - F.cdf a := by
  have hi {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : IntervalIntegrable F.pdf volume 0 u :=
    ((IntervalIntegrable.trans_iff (show u ∈ uIcc (0 : ℝ) 1 by
      rwa [uIcc_of_le zero_le_one])).mp F.integrable).1
  have sub : Ioc a b ⊆ Icc (0 : ℝ) 1 := fun _ h => ⟨ha.1.trans h.1.le,h.2.trans hb.2⟩
  rw [Law.cdf,Law.cdf,intervalIntegral.integral_interval_sub_left (hi hb) (hi ha),
    intervalIntegral.integral_of_le hab]
  simpa using F.setIntegral_eq measurableSet_Ioc sub (fun _ => 1)

/-- On equal bins of the unit interval under any density, each bin's mass equals the difference of the distribution function at its endpoints. -/
theorem mass_cdf (k : Bin n) : mass F n k = F.cdf (high k) - F.cdf (low k) := by
  rw [mass,measureReal_congr (cell_ae F k)]
  exact interval_mass F (low_in _) (high_in _) (low_lt _).le

theorem continuous_cdf : ContinuousOn F.cdf (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using F.cdf_ac.continuousOn

/-- Under any probability density on the unit interval, the largest mass among n+1 equal bins tends to zero as n tends to infinity. -/
theorem largest_tendsto : Tendsto (largest F) atTop (𝓝 0) := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (continuous_cdf F)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,small⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [mesh_tendsto.eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (largest_nonneg F n),largest,Finset.sup'_lt_iff]
  intro k _
  have gap : dist (high k) (low k) < δ := by
    rwa [Real.dist_eq,high,add_sub_cancel_left,abs_of_pos (mesh_pos n)]
  rw [mass_cdf]
  exact (le_abs_self _).trans_lt (by rw [← Real.dist_eq]; exact small _ (high_in _) _ (low_in _) gap)

end
end Vohra.BorderLimit
