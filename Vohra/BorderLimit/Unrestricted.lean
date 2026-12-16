module

public import Vohra.BorderLimit.Noncompact
public import Vohra.BorderLimit.Projection

@[expose] public section

/-! Even without monotonicity both directions of feasibility continue
to hold, but the Hausdorff distances now stay bounded away from zero. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Filter Vohra.Continuous.Grid
open Vohra.Continuous (Law)
open scoped Topology
noncomputable section

variable (F : Law 0 1) (m : ℕ)

theorem unrestricted_bounded : Bornology.IsBounded (unrestricted F m) := by
  apply (Metric.isBounded_iff_subset_closedBall (rep F (fun _ => 0))).mpr
  refine ⟨1,?_⟩
  rintro _ ⟨A,⟨ha,hb,_⟩,rfl⟩
  have hi := bounded_integrable F ha hb
  rw [Metric.mem_closedBall,dist_rep F hi (integrable_const _)]
  have he : (∫ _t, (1 : ℝ) ∂F.μ) = 1 := by simp
  refine le_trans ?_ he.le
  refine integral_mono (hi.sub (integrable_const _)).abs (integrable_const _) fun t => ?_
  simp only [sub_zero,abs_of_nonneg (hb t).1]
  exact (hb t).2

variable [NeZero m] (hf : F.Positive)
include hf

/-- For at least one bidder and a common unit-interval density positive almost everywhere, feasible finite probabilities still embed in the continuous Border region when monotonicity is omitted in both models. -/
theorem unrestrictedGrid_subset (n : ℕ) :
    unrestrictedGrid F m n ⊆ unrestricted F m := by
  rintro _ ⟨a,⟨ha,hc⟩,rfl⟩
  obtain ⟨x,hx,_,e⟩ := common_tests_anonymous F m hf (fun k => (ha k).1) hc
  have he (i : Fin m) :
      EqOn (Continuous.interim (fun _ => F) (lift x) i) (embed a) (Icc 0 1) := by
    intro t _
    rw [lift_interim (fun _ => F) (fun _ => hf),e]
    rfl
  refine ⟨embed a,⟨measurable_embed a,fun t => ha (index n t),fun S hS hs => ?_⟩,rfl⟩
  simpa only [Fintype.card_fin] using Continuous.border_iid F (lift_feasible hx) he hS hs

/-- For a positive bidder count and a common unit-interval density positive almost everywhere, averaging on bins still maps the continuous Border region onto the embedded finite one when both omit monotonicity. -/
theorem project_unrestricted (n : ℕ) :
    project F n '' unrestricted F m = unrestrictedGrid F m n := by
  ext x
  constructor
  · rintro ⟨_,⟨A,⟨ha,hb,hc⟩,rfl⟩,rfl⟩
    have hi := bounded_integrable F ha hb
    refine ⟨average F n A,⟨fun k => ?_,fun s => ?_⟩,(project_rep F n hi).symm⟩
    · have hp := mass_positive F hf k
      have up : (∫ t in cell k, A t ∂F.μ) ≤ ∫ _t in cell k, (1 : ℝ) ∂F.μ :=
        integral_mono hi.integrableOn (integrable_const _) fun t => (hb t).2
      rw [setIntegral_const,smul_eq_mul,mul_one] at up
      exact ⟨div_nonneg (integral_nonneg fun t => (hb t).1) hp.le,(div_le_one hp).mpr up⟩
    rw [mass_average F hf hi,outside_cells]
    exact (Continuous.Cuts.measure_iff F m A).mp hc (cells s) (cells_measurable s)
  intro hx
  refine ⟨x,unrestrictedGrid_subset F m hf n hx,?_⟩
  obtain ⟨a,_,rfl⟩ := hx
  exact congrArg (step F n) (compress_step F n hf a)

/-- For m positive and a common density positive almost everywhere on the unit interval, the L¹ Hausdorff distance between the Border regions without monotonicity is at least (1 − 2⁻ᵐ)/m on every grid. -/
theorem unrestricted_hausdorff_lower (n : ℕ) :
    quota m (1/2) ≤ Metric.hausdorffDist (unrestricted F m) (unrestrictedGrid F m n) := by
  have hm := alternating_mem F m n
  have hs : (unrestricted F m).Nonempty := ⟨_,hm⟩
  have ht : (unrestrictedGrid F m n).Nonempty := by
    rw [← project_unrestricted F m hf n]
    exact hs.image _
  have hb := unrestricted_bounded F m
  have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hs ht hb
    (hb.subset (unrestrictedGrid_subset F m hf n))
  refine le_trans ?_ (Metric.infDist_le_hausdorffDist_of_mem hm fin)
  apply (Metric.le_infDist ht).mpr
  rintro _ ⟨a,_,rfl⟩
  exact alternating_dist F m n a

/-- Under a common unit-interval density positive almost everywhere and a positive bidder count, probability bounds and Border tests alone do not give L¹ Hausdorff convergence of the grid regions. -/
theorem unrestricted_no_limit :
    ¬ Tendsto (fun n => Metric.hausdorffDist (unrestricted F m) (unrestrictedGrid F m n))
      atTop (𝓝 0) := by
  intro h
  have pos := half_quota_pos m
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds pos)).exists
  exact (unrestricted_hausdorff_lower F m hf n).not_gt hn

end
end Vohra.BorderLimit
