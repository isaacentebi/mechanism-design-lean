module

public import Vohra.BorderLimit.Alternating
public import Vohra.BorderLimit.Discontinuity
public import Vohra.Continuous.Approximation

@[expose] public section

/-! The alternating schedules have no convergent subsequence in L¹.
Each fixed schedule can be approximated arbitrarily well by finer
step functions. A converging subsequence would thus contradict the
uniform separation from all steps on the current grid. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Filter Vohra.Continuous.Grid
open Vohra.Continuous (Law)
open scoped Topology
noncomputable section

variable (F : Law 0 1) (m : ℕ) [NeZero m]

omit [NeZero m] in
private theorem alternating_ae (n : ℕ) :
    ∀ᵐ t ∂F.μ, ∀ᶠ r in atTop,
      alternating F m n (low (index r t)) = alternating F m n t := by
  have ha : ∀ᵐ t ∂F.μ, ∀ k : Bin n, t ≠ median F n k :=
    ae_all_iff.mpr fun k => no_atom F _
  filter_upwards [F.ae_mem,interior_ae F,ha] with t ht he hn
  obtain ⟨k,hk⟩ := he n
  have lim := (low_tendsto ht).mono_right nhdsWithin_le_nhds
  have stay := lim.eventually (Ioo_mem_nhds hk.1 hk.2)
  have heq : ∀ᶠ r in atTop, (median F n k < low (index r t)) ↔ median F n k < t := by
    rcases (hn k).lt_or_gt with h|h
    · exact (lim.eventually (gt_mem_nhds h)).mono fun _ hr => iff_of_false hr.not_gt h.not_gt
    exact (lim.eventually (lt_mem_nhds h)).mono fun _ hr => iff_of_true hr h
  filter_upwards [stay,heq] with r hr h
  have l : low (index r t) ∈ cell k := cell_open k hr
  have u : t ∈ cell k := cell_open k hk
  simp only [alternating,embed_on _ l,embed_on _ u,jump,h]

/-- Under any common unit-interval density, for a positive number of bidders each fixed alternating example is itself arbitrarily well approximated in L¹ by sampling on finer grids. -/
theorem alternating_limit (n : ℕ) :
    Tendsto (fun r => rep F (embed (fun k : Bin r => alternating F m n (low k))))
      atTop (𝓝 (rep F (alternating F m n))) := by
  let A := alternating F m n
  let B (r : ℕ) := embed (fun k : Bin r => A (low k))
  have hi (r : ℕ) : Integrable (B r) F.μ := integrable_embed F _
  have ha : Integrable A F.μ := alternating_integrable F m n
  rw [tendsto_iff_dist_tendsto_zero]
  change Tendsto (fun r => dist (rep F (B r)) (rep F A)) _ _
  have eq (r : ℕ) := dist_rep F (hi r) ha
  simp_rw [eq]
  have h : Tendsto (fun r => ∫ t, |B r t - A t| ∂F.μ) atTop
      (𝓝 (∫ _t, (0 : ℝ) ∂F.μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun r => ((hi r).sub ha).abs.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro r
      refine Eventually.of_forall fun t => ?_
      have hA : A t ∈ Icc (0 : ℝ) 1 := alternating_bounds F m n _
      have hB : B r t ∈ Icc (0 : ℝ) 1 := alternating_bounds F m n _
      rw [Real.norm_eq_abs,abs_abs,abs_le]
      exact ⟨by linarith [hA.2,hB.1],by linarith [hA.1,hB.2]⟩
    filter_upwards [alternating_ae F m n] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht] with r hr
    change 0 = |alternating F m n (low (index r t)) - alternating F m n t|
    rw [hr,sub_self,abs_zero]
  rwa [integral_zero] at h

/-- With any positive number of independent bidders sharing a unit-interval density, dropping monotonicity makes the region defined by the Border tests and probability bounds noncompact in L¹. -/
theorem unrestricted_not_compact : ¬ IsCompact (unrestricted F m) := by
  intro hc
  let x (n : ℕ) := rep F (alternating F m n)
  obtain ⟨y,_,φ,hφ,h⟩ := hc.tendsto_subseq (x := x) (alternating_mem F m)
  let ε := quota m (1/2)
  have pos : 0 < ε := half_quota_pos m
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp h _ pos).exists
  have close : dist y (x (φ j)) < ε := by rwa [dist_comm]
  have lim := h.dist ((alternating_limit F m (φ j)).comp hφ.tendsto_atTop)
  obtain ⟨u,hu⟩ := (lim.eventually (gt_mem_nhds close)).exists
  exact (alternating_dist F m (φ u) (fun k => alternating F m (φ j) (low k))).not_gt hu

end
end Vohra.BorderLimit
