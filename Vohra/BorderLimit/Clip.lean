module

public import Vohra.BorderLimit.Quota

@[expose] public section

/-! A sharper approximation for the symmetric problem. Truncate
the schedule at an upper tail of mass half the largest bin mass.
The error bound for averaging the truncated schedule pays for the
constant part on this tail. The total cost is therefore at most
the original integral on the tail, bounded by the Border test. -/

namespace Vohra.BorderLimit
open MeasureTheory Set
open Vohra.Continuous (Law)
noncomputable section

variable {A : ℝ → ℝ} {z : ℝ} (F : Law 0 1)

def clip (A : ℝ → ℝ) (z t : ℝ) := min (A t) (A z)

theorem clip_shape (ha : Shape A) (hz : z ∈ Icc (0 : ℝ) 1) : Shape (clip A z) := by
  constructor
  · intro s hs t ht hst
    exact min_le_min (ha.mono hs ht hst) le_rfl
  intro t ht
  exact ⟨le_min (ha.bounds t ht).1 (ha.bounds z hz).1,
    (min_le_left _ _).trans (ha.bounds t ht).2⟩

theorem clip_feasible {m : ℕ} [NeZero m] (hA : A ∈ common F m)
    (hz : z ∈ Icc (0 : ℝ) 1) : clip A z ∈ common F m := by
  rw [common_measure] at hA ⊢
  have hc := clip_shape hA.1 hz
  refine ⟨hc,fun S hS => le_trans ?_ (hA.2 S hS)⟩
  exact integral_mono (hc.integrable F).integrableOn (hA.1.integrable F).integrableOn
    (fun _ => min_le_left _ _)

theorem tail_exists {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ∃ z ∈ Icc (0 : ℝ) 1, F.μ.real (Ioc z 1) = p := by
  have target : 1 - p ∈ Icc (F.cdf 0) (F.cdf 1) := by
    rw [Law.cdf,Law.cdf,intervalIntegral.integral_same,F.total]
    exact ⟨sub_nonneg.mpr hp.2,sub_le_self 1 hp.1⟩
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc zero_le_one (continuous_cdf F) target
  exact ⟨z,hz,sub_right_injective ((Continuous.Cuts.tail_miss F hz).trans e)⟩

theorem dist_clip (ha : Shape A) (hz : z ∈ Icc (0 : ℝ) 1) :
    dist (rep F A) (rep F (clip A z)) =
      (∫ t in Ioc z 1, A t ∂F.μ) - F.μ.real (Ioc z 1) * A z := by
  rw [dist_rep F (ha.integrable F) ((clip_shape ha hz).integrable F)]
  calc
    _ = ∫ t, (Ioc z 1).indicator (fun u => A u - A z) t ∂F.μ := by
      apply integral_congr_ae
      filter_upwards [F.ae_mem] with t ht
      rcases le_or_gt t z with h|h
      · simp [clip,min_eq_left (ha.mono ht hz h),not_lt.mpr h]
      have h' := ha.mono hz ht h.le
      simp [clip,min_eq_right h',h,ht.2,abs_of_nonneg (sub_nonneg.mpr h')]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioc,
        integral_sub (ha.integrable F).integrableOn (integrable_const _),
        setIntegral_const,smul_eq_mul]

/-- For nondecreasing interim probabilities under a positive unit-interval density, averaging after truncation at a tail of mass half the largest bin mass incurs L¹ error at most the original winning mass in that tail. -/
theorem clipped_error (hf : F.Positive) (ha : Shape A) (hz : z ∈ Icc (0 : ℝ) 1)
    {n : ℕ} (hm : F.μ.real (Ioc z 1) = largest F n / 2) :
    dist (rep F A) (rep F (embed (average F n (clip A z)))) ≤
      ∫ t in Ioc z 1, A t ∂F.μ := by
  have hc := clip_shape ha hz
  have h : clip A z 1 - clip A z 0 ≤ A z :=
    (sub_le_self _ (hc.bounds 0 (left_mem_Icc.mpr zero_le_one)).1).trans (min_le_right _ _)
  refine (dist_triangle _ (rep F (clip A z)) _).trans ?_
  rw [dist_clip F ha hz,hm,dist_rep F (hc.integrable F) (integrable_embed F _)]
  have he := (average_error_variation F hf hc n).trans (mul_le_mul_of_nonneg_left h
    (div_nonneg (largest_nonneg F n) zero_le_two))
  exact (add_le_add_right he _).trans_eq (sub_add_cancel _ _)

variable (m : ℕ) [NeZero m]

/-- For m positive and a common density positive almost everywhere on the unit interval, each feasible monotone schedule is within the Border quota for half the largest bin mass of some feasible grid schedule in L¹. -/
theorem Q_approx_quota (hf : F.Positive) (n : ℕ) (x : Point F) (hx : x ∈ Q F m) :
    ∃ y ∈ Qgrid F m n, dist x y ≤ quota m (largest F n / 2) := by
  obtain ⟨A,hA,rfl⟩ := hx
  obtain ⟨z,hz,e⟩ := tail_exists F (p := largest F n / 2)
    ⟨div_nonneg (largest_nonneg F n) zero_le_two,by linarith [largest_le_one F n]⟩
  have hc := clip_feasible F hA hz
  refine ⟨_,⟨_,common_average F m hf hc n,rfl⟩,(clipped_error F hf hA.1 hz e).trans ?_⟩
  rw [← e]
  exact ((common_measure m F).mp hA).2 _ measurableSet_Ioc

/-- With m positive and a common density positive almost everywhere on the unit interval, the L¹ Hausdorff distance between monotone Border regions is bounded by the per-bidder Border quota for half the largest bin mass. -/
theorem hausdorff_quota_le (hf : F.Positive) (n : ℕ) :
    Metric.hausdorffDist (Q F m) (Qgrid F m n) ≤ quota m (largest F n / 2) := by
  have hn := (quota_pos m (half_pos (largest_pos F hf n))
    (by linarith [largest_le_one F n])).le
  exact Metric.hausdorffDist_le_of_mem_dist hn (Q_approx_quota F m hf n)
    (fun x hx => ⟨x,Qgrid_subset F m hf n hx,(dist_self x).trans_le hn⟩)

end
end Vohra.BorderLimit
