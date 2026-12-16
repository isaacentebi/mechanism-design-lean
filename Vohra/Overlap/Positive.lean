module

public import Vohra.Overlap.Basic

@[expose] public section

/-! Chapter 1, p. 3.  Two separated intervals of possible prices suffice
for a strictly positive expected gap, even if the laws have atoms. -/

namespace Vohra.Bargain
open MeasureTheory Set Vohra.Continuous
noncomputable section

variable {a b c d : ℝ} (B : Law a b) (S : Law c d)

private theorem gap_integrable_of_finite (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Integrable (gap a d) μ := by
  have hc : Continuous (gap a d) :=
    continuous_const.max ((continuous_const.min continuous_fst).sub
      (continuous_const.max continuous_snd))
  refine .of_bound hc.measurable.aestronglyMeasurable (max 0 (d - a)) ?_
  filter_upwards with r
  rw [Real.norm_eq_abs, gap, abs_of_nonneg (le_max_left _ _)]
  exact max_le_max le_rfl (sub_le_sub (min_le_left _ _) (le_max_left _ _))

/-- For independent buyer and seller types with densities on compact intervals, the length of the profitable price interval clipped to the two endpoints is integrable. -/
theorem gap_integrable : Integrable (gap a d) (B.μ.prod S.μ) :=
  gap_integrable_of_finite _

/-- For finite product measures and cutoffs x ≥ a and y ≤ d, the integral of the gap is at least y − x times the product of buyer mass above y and seller mass below x. -/
theorem gap_lower_bound (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {x y : ℝ} (ha : a ≤ x) (hd : y ≤ d) :
    μ.real (Ioi y) * ν.real (Iio x) * (y - x) ≤ ∫ r, gap a d r ∂(μ.prod ν) := by
  have hm : MeasurableSet (Ioi y ×ˢ Iio x) := measurableSet_Ioi.prod measurableSet_Iio
  rw [← measureReal_prod_prod, ← smul_eq_mul, ← integral_indicator_const _ hm]
  apply integral_mono ((integrable_const _).indicator hm) (gap_integrable_of_finite _)
  intro r
  by_cases hr : r ∈ Ioi y ×ˢ Iio x
  · rw [indicator_of_mem hr]
    exact le_max_of_le_right (sub_le_sub (le_min hd (le_of_lt hr.1))
      (max_le ha (le_of_lt hr.2)))
  rw [indicator_of_notMem hr]
  exact le_max_left _ _

private theorem subinterval_mass (hb : B.Positive) {x y : ℝ} (ha : a ≤ x)
    (hxy : x < y) (hu : y ≤ b) : 0 < B.μ.real (Ioo x y) := by
  have hac : volume.restrict (Ioc a b) ≪ B.μ := by
    refine withDensity_absolutelyContinuous'
      B.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hb] with t ht ht'
    exact (ENNReal.ofReal_pos.mpr (ht (Ioc_subset_Icc_self ht'))).ne'
  apply lt_of_le_of_ne measureReal_nonneg
  intro h
  have he := hac ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h.symm)
  have hsub : Ioo x y ⊆ Ioc a b := fun _ ht => ⟨ha.trans_lt ht.1, ht.2.le.trans hu⟩
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo] at he
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne' he

/-- Independent densities positive almost everywhere on compact intervals whose interiors overlap give a strictly positive expected gap. -/
theorem gap_pos (hb : B.Positive) (hs : S.Positive) (hover : max a c < min b d) :
    0 < ∫ r, gap a d r ∂(B.μ.prod S.μ) := by
  obtain ⟨x, hl, hx⟩ := exists_between hover
  obtain ⟨y, hxy, hu⟩ := exists_between hx
  have ha := (le_max_left a c).trans hl.le
  have hd := hu.le.trans (min_le_right b d)
  have hB : 0 < B.μ.real (Ioi y) :=
    (subinterval_mass B hb (ha.trans hxy.le) hu (min_le_left _ _)).trans_le
      (measureReal_mono fun _ hr => hr.1)
  have hS : 0 < S.μ.real (Iio x) :=
    (subinterval_mass S hs (le_max_right _ _) hl (hxy.le.trans hd)).trans_le
      (measureReal_mono fun _ hr => hr.2)
  exact (mul_pos (mul_pos hB hS) (sub_pos.mpr hxy)).trans_le (gap_lower_bound _ _ ha hd)

/-- For independent densities on compact intervals with disjoint interiors, including intervals touching at one point, the expected gap is zero. -/
theorem gap_zero (h : min b d ≤ max a c) :
    (∫ r, gap a d r ∂(B.μ.prod S.μ)) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae B.ae_mem,
    Measure.quasiMeasurePreserving_snd.ae S.ae_mem] with r hr hs
  have ht : min d r.1 ≤ min b d :=
    le_min ((min_le_right _ _).trans hr.2) (min_le_left _ _)
  exact max_eq_left (sub_nonpos.mpr (ht.trans (h.trans (max_le_max le_rfl hs.1))))

/-- With independent densities positive almost everywhere on their compact intervals, the expected gap is positive exactly when the interiors overlap. -/
theorem gap_pos_iff (hb : B.Positive) (hs : S.Positive) :
    0 < (∫ r, gap a d r ∂(B.μ.prod S.μ)) ↔ max a c < min b d := by
  refine ⟨fun h => lt_of_not_ge fun he => ?_, gap_pos B S hb hs⟩
  exact h.ne' (gap_zero B S he)

end
end Vohra.Bargain
