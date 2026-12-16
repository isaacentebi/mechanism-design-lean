module

public import Vohra.Overlap.Positive

@[expose] public section

/-! Chapter 1, p. 3.  The strict gap test can be stated in terms of just
two tails of the type laws, without a density or support assumption. -/

namespace Vohra.Bargain
open MeasureTheory Set
noncomputable section

private theorem ae_positive_cells (μ : Measure ℝ) [IsFiniteMeasure μ] (A : ℚ → Set ℝ) :
    ∀ᵐ t ∂μ, ∀ q : ℚ, t ∈ A q → 0 < μ.real (A q) := by
  refine ae_all_iff.mpr fun q => ?_
  by_cases h : μ.real (A q) = 0
  · have hn := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with t ht
    exact fun hh => (ht hh).elim
  exact Filter.Eventually.of_forall fun _ _ => lt_of_le_of_ne measureReal_nonneg (Ne.symm h)

/-- For finite product measures, the integral of the gap is positive exactly when two prices strictly inside the clipping interval have positive seller mass below the lower price and positive buyer mass above the higher price. -/
theorem gap_pos_iff_masses (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a d : ℝ} :
    0 < (∫ r, gap a d r ∂(μ.prod ν)) ↔
      ∃ x y : ℝ, a < x ∧ x < y ∧ y < d ∧ 0 < μ.real (Ioi y) ∧ 0 < ν.real (Iio x) := by
  constructor
  · intro h
    by_contra hn
    apply h.ne'
    apply integral_eq_zero_of_ae
    have hb := ae_positive_cells μ (fun q => Ioi (q : ℝ))
    have hs := ae_positive_cells ν (fun q => Iio (q : ℝ))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
      Measure.quasiMeasurePreserving_snd.ae hs] with r hr ht
    apply max_eq_left
    apply sub_nonpos.mpr
    by_contra! hgap
    obtain ⟨x, hl, hx⟩ := exists_rat_btwn hgap
    obtain ⟨y, hxy, hu⟩ := exists_rat_btwn hx
    exact hn ⟨x, y, (max_lt_iff.mp hl).1, hxy, (lt_min_iff.mp hu).1,
      hr y (lt_min_iff.mp hu).2, ht x (max_lt_iff.mp hl).2⟩
  rintro ⟨x, y, ha, hxy, hd, hb, hs⟩
  exact (mul_pos (mul_pos hb hs) (sub_pos.mpr hxy)).trans_le
    (gap_lower_bound μ ν ha.le hd.le)

end
end Vohra.Bargain
