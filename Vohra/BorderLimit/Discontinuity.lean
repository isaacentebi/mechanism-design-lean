module

public import Vohra.BorderLimit.Quota

@[expose] public section

/-! No change in representatives at null sets makes the analogous
uniform assertion true. A single jump suffices for all grids when
the cutoff avoids the countable set of bin boundaries. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Filter Vohra.Continuous.Grid
open Vohra.Continuous (Law)
noncomputable section

variable (F : Law 0 1)

/-- For a cutoff drawn from any unit-interval density, almost surely the cutoff is interior to a bin on every equal grid. -/
theorem interior_ae :
    ∀ᵐ z ∂F.μ, ∀ n : ℕ, ∃ k : Bin n, z ∈ Ioo (low k) (high k) := by
  apply ae_all_iff.mpr
  intro n
  have he : ∀ᵐ z ∂F.μ, ∀ k : Bin n, z ≠ low k ∧ z ≠ high k :=
    ae_all_iff.mpr fun k => (no_atom F _).and (no_atom F _)
  filter_upwards [F.ae_mem,he] with z hz h
  have e := contains n hz
  exact ⟨index n z,lt_of_le_of_ne e.1 (h _).1.symm,lt_of_le_of_ne e.2 (h _).2⟩

private theorem interval_nonzero (hf : F.Positive) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (huv : u < v) : F.μ (Ioo u v) ≠ 0 := by
  have ac : volume.restrict (Ioc (0 : ℝ) 1) ≪ F.μ := by
    refine withDensity_absolutelyContinuous'
      F.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hf] with t ht ht'
    exact (ENNReal.ofReal_pos.mpr (ht (Ioc_subset_Icc_self ht'))).ne'
  intro h
  have he := ac h
  have sub : Ioo u v ⊆ Ioc (0 : ℝ) 1 := fun _ h => ⟨hu.trans_lt h.1,h.2.le.trans hv⟩
  rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr sub,Real.volume_Ioo] at he
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne' he

/-- A jump of height d strictly inside one bin forces absolute error at least d/2 on a nonempty open subinterval for every step schedule on that grid. -/
theorem jump_interval {n : ℕ} {k : Bin n} {z : ℝ} (hz : z ∈ Ioo (low k) (high k))
    (d : ℝ) (a : Bin n → ℝ) :
    ∃ u v, 0 ≤ u ∧ v ≤ 1 ∧ u < v ∧
      ∀ t ∈ Ioo u v, d / 2 ≤ |jump d z t - embed a t| := by
  by_cases h : d / 2 ≤ |a k|
  · refine ⟨low k,z,low_nonneg k,hz.2.le.trans (high_le k),hz.1,fun t ht => ?_⟩
    have hc : t ∈ cell k := cell_open k ⟨ht.1,ht.2.trans hz.2⟩
    simpa only [embed_on a hc,jump,ite_eq_right (not_lt.mpr ht.2.le),zero_sub,abs_neg] using h
  refine ⟨z,high k,(low_nonneg k).trans hz.1.le,high_le k,hz.2,fun t ht => ?_⟩
  have hc : t ∈ cell k := cell_open k ⟨hz.1.trans ht.1,ht.2⟩
  rw [embed_on a hc,jump,ite_eq_left ht.1]
  linarith [le_abs_self (a k),le_abs_self (d - a k)]

variable (m : ℕ) [NeZero m]

/-- With m positive and any common unit-interval density, almost every threshold gives a feasible monotone schedule that no sequence of grid schedules can approximate uniformly on [0,1]. -/
theorem no_uniform_approximation :
    ∀ᵐ z ∂F.μ, jump (1 / (m : ℝ)) z ∈ common F m ∧
      ∀ a : (n : ℕ) → Bin n → ℝ, ¬ TendstoUniformlyOn (fun n => embed (a n))
        (jump (1 / (m : ℝ)) z) atTop (Icc 0 1) := by
  filter_upwards [interior_ae F] with z hz
  refine ⟨small_jump m F z,fun a ha => ?_⟩
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp ha _
    (half_pos (one_div_pos.mpr (count_pos m)))).exists
  obtain ⟨k,hk⟩ := hz n
  obtain ⟨u,v,hu,hv,huv,e⟩ := jump_interval hk (1 / (m : ℝ)) (a n)
  obtain ⟨t,ht,ht'⟩ := exists_between huv
  have bound := hn t ⟨hu.trans ht.le,ht'.le.trans hv⟩
  rw [Real.dist_eq] at bound
  exact (e t ⟨ht,ht'⟩).not_gt bound

/-- With m positive and a common unit-interval density positive almost everywhere, a single feasible monotone L¹ schedule has essential uniform error at least 1/(2m) against every embedded grid schedule, on every grid. -/
theorem no_essential_uniform_approximation (hf : F.Positive) :
    ∃ x ∈ Q F m, ∀ n, ∀ y ∈ Qgrid F m n, ¬ ∀ᵐ t ∂F.μ, |x t - y t| < 1 / (2 * m : ℝ) := by
  obtain ⟨z,hz⟩ := (interior_ae F).exists
  have hj := small_jump m F z
  refine ⟨_,⟨_,hj,rfl⟩,fun n => ?_⟩
  rintro _ ⟨a,_,rfl⟩ he
  obtain ⟨k,hk⟩ := hz n
  obtain ⟨u,v,hu,hv,huv,e⟩ := jump_interval hk (1 / (m : ℝ)) a
  obtain ⟨t,ht,ht',hx,hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (interval_nonzero F hf hu hv huv)
    (ae_restrict_of_ae (he.and ((rep_ae F (hj.1.integrable F)).and (rep_ae F (integrable_embed F a)))))
  change |rep F (jump (1 / (m : ℝ)) z) t - rep F (embed a) t| < _ at ht'
  rw [hx,hy,show 1 / (2 * m : ℝ) = 1 / (m : ℝ) / 2 by ring] at ht'
  exact (e t ht).not_gt ht'

end
end Vohra.BorderLimit
