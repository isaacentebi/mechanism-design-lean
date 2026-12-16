module

public import Vohra.BorderLimit.Clip
public import Vohra.BorderLimit.Compact

@[expose] public section

/-! The finite inclusions are strict. If a highest-mass bin is the
top bin, a jump midway through its probability mass attains the
improved upper bound. With just one bidder any heaviest bin works. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Vohra.Continuous.Grid
open Vohra.Continuous (Law)
noncomputable section

theorem lower_of_point {X : Type} [MetricSpace X] {s t : Set X} {r : ℝ} {x : X}
    (hs : IsCompact s) (ht : t.Nonempty) (hst : t ⊆ s) (hx : x ∈ s)
    (h : ∀ y ∈ t, r ≤ dist x y) : r ≤ Metric.hausdorffDist s t := by
  have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    ⟨x,hx⟩ ht hs.isBounded (hs.isBounded.subset hst)
  exact ((Metric.le_infDist ht).mpr (fun y hy => h y hy)).trans
    (Metric.infDist_le_hausdorffDist_of_mem hx fin)

variable (F : Law 0 1) (m : ℕ) [NeZero m] (hf : F.Positive) (n : ℕ)

theorem Q_nonempty : (Q F m).Nonempty :=
  ⟨_,_,small_jump m F 0,rfl⟩

include hf

theorem Qgrid_nonempty : (Qgrid F m n).Nonempty :=
  ⟨_,_,common_average F m hf (small_jump m F 0) n,rfl⟩

/-- With m positive and a common unit-interval density positive almost everywhere, the L¹ Hausdorff distance of the monotone grid region from the continuous one is at least the largest bin mass divided by 2m. -/
theorem hausdorff_lower :
    largest F n / (2 * m) ≤ Metric.hausdorffDist (Q F m) (Qgrid F m n) := by
  obtain ⟨k,e⟩ := largest_attained F n
  obtain ⟨z,hz⟩ := bisect F k
  have hj := small_jump m F z
  refine lower_of_point (Q_compact F m) (Qgrid_nonempty F m hf n) (Qgrid_subset F m hf n)
    ⟨_,hj,rfl⟩ ?_
  rintro _ ⟨a,_,rfl⟩
  calc
    _ = mass F n k / 2 * (1 / (m : ℝ)) := by rw [← e]; ring
    _ ≤ _ := hz.dist_le F (one_div_bounds m) a

/-- For at least one bidder and a common unit-interval density positive almost everywhere, every finite embedded monotone Border polytope is a proper subset of the continuous L¹ region. -/
theorem Qgrid_strict : Qgrid F m n ⊂ Q F m := by
  refine ssubset_iff_subset_ne.mpr ⟨Qgrid_subset F m hf n,fun e => ?_⟩
  have h := hausdorff_lower F m hf n
  rw [e,Metric.hausdorffDist_self_zero] at h
  exact (div_pos (largest_pos F hf n) (mul_pos zero_lt_two (count_pos m))).not_ge h

/-- For one unit-interval bidder with density positive almost everywhere, the exact L¹ Hausdorff distance between monotone Border regions is half the largest bin mass. -/
theorem hausdorff_one :
    Metric.hausdorffDist (Q F 1) (Qgrid F 1 n) = largest F n / 2 := by
  refine le_antisymm (hausdorff_le F 1 hf n) ?_
  simpa only [Nat.cast_one,mul_one] using hausdorff_lower F 1 hf n

/-- For at least one bidder and a common unit-interval density positive almost everywhere, the per-bidder Border quota for half the top bin's mass is a lower bound on the L¹ Hausdorff distance. -/
theorem hausdorff_last_lower :
    quota m (mass F n (Fin.last n) / 2) ≤ Metric.hausdorffDist (Q F m) (Qgrid F m n) := by
  let k := Fin.last n
  let p := mass F n k / 2
  have hp : 0 < p := half_pos (mass_positive F hf k)
  have hp' : p ≤ 1 := by
    have le : mass F n k ≤ 1 := measureReal_le_one
    exact (half_lt_self (mass_positive F hf k)).le.trans le
  let d := quota m p / p
  have hd : d ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos (quota_pos m hp hp') hp).le,(div_le_one hp).mpr (quota_upper m hp')⟩
  have eq : p * d = quota m p := mul_div_cancel₀ _ hp.ne'
  obtain ⟨z,hz⟩ := bisect F k
  have he : F.μ.real (Ioi z) = p := by
    have top : high k = 1 := by
      rw [high_eq]
      exact div_self (by positivity : (n : ℝ) + 1 ≠ 0)
    rw [upper_mass]
    simpa only [top] using hz.right
  have hj : jump d z ∈ common F m := by
    rw [jump_iff m F hd,he,eq]
  refine lower_of_point (Q_compact F m) (Qgrid_nonempty F m hf n) (Qgrid_subset F m hf n)
    ⟨_,hj,rfl⟩ ?_
  rintro _ ⟨a,_,rfl⟩
  exact eq.symm.trans_le (hz.dist_le F hd a)

/-- With m positive and a common density positive almost everywhere on the unit interval, if the top bin has largest mass, the exact L¹ Hausdorff distance is the per-bidder Border quota for half that mass. -/
theorem hausdorff_last (top : mass F n (Fin.last n) = largest F n) :
    Metric.hausdorffDist (Q F m) (Qgrid F m n) = quota m (largest F n / 2) := by
  refine le_antisymm (hausdorff_quota_le F m hf n) ?_
  rw [← top]
  exact hausdorff_last_lower F m hf n

end
end Vohra.BorderLimit
