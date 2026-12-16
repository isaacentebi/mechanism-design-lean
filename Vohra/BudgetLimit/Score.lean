module

public import Vohra.BudgetLimit.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! The budget multiplier is chosen so that the mean excess score
above the pooling cutoff pays exactly for the top charge. -/

namespace Vohra.BudgetLimit
open MeasureTheory Set
noncomputable section

variable {F : Law} {c : ℝ}

theorem restrict_int {g : ℝ → ℝ} (h : IntervalIntegrable g volume 0 1)
    {x y : ℝ} (hx : x ∈ unit) (hy : y ∈ unit) : IntervalIntegrable g volume x y :=
  h.mono_set (by rw [uIcc_of_le zero_le_one]
                 exact uIcc_subset_Icc hx hy)

theorem cdf_one (F : Law) : F.cdf 1 = 1 := F.total

theorem cdf_cont (F : Law) : ContinuousOn F.cdf unit := by
  simpa only [uIcc_of_le zero_le_one] using F.cdf_ac.continuousOn

theorem upper_mass (F : Law) (hc : c ∈ unit) :
    (∫ t in c..1, F.pdf t) = 1 - F.cdf c := by
  have add := intervalIntegral.integral_add_adjacent_intervals
    (restrict_int F.integrable (left_mem_Icc.mpr zero_le_one) hc)
    (restrict_int F.integrable hc (right_mem_Icc.mpr zero_le_one))
  unfold Vohra.Continuous.Law.cdf
  linarith [F.total]

theorem cdf_bounds (F : Law) (hc : c ∈ unit) : F.cdf c ∈ unit := by
  have h := intervalIntegral.integral_nonneg (μ := volume) hc.2
    (fun t ht => F.nonneg t ⟨hc.1.trans ht.1,ht.2⟩)
  rw [upper_mass F hc] at h
  exact ⟨intervalIntegral.integral_nonneg hc.1
    (fun t ht => F.nonneg t ⟨ht.1,ht.2.trans hc.2⟩), sub_nonneg.mp h⟩

/-- Every density on [0,1] has a nondecreasing distribution function there. -/
theorem PoolFeasible.cdf_mono (F : Law) : MonotoneOn F.cdf unit := by
  intro s hs t ht hst
  have hi {x : ℝ} (hx : x ∈ unit) := restrict_int F.integrable (left_mem_Icc.mpr F.le) hx
  rw [← sub_nonneg, Continuous.Law.cdf, Continuous.Law.cdf,
    intervalIntegral.integral_interval_sub_left (hi ht) (hi hs)]
  exact intervalIntegral.integral_nonneg hst fun x hx =>
    F.nonneg x (Icc_subset_Icc hs.1 ht.2 hx)

namespace Regular

theorem denom (h : Regular F) (hc : c ∈ unit) :
    0 < c * F.pdf c + (1 - F.cdf c) := by
  rcases hc.1.eq_or_lt with he|hl
  · subst c
    simp [Vohra.Continuous.Law.cdf]
  exact add_pos_of_pos_of_nonneg (mul_pos hl (h.pos _ hc))
    (sub_nonneg.mpr (cdf_bounds F hc).2)

/-- With a positive continuous density on the unit
interval and increasing virtual values, the proposed multiplier lies
between zero and one for every pooling cutoff. -/
theorem multiplier (h : Regular F) (hc : c ∈ unit) : eta F c ∈ unit := by
  have hd := h.denom hc
  obtain ⟨hl,hu⟩ := cdf_bounds F hc
  refine ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_iff₀ hd).mpr ?_⟩
  nlinarith [mul_nonneg hc.1 (h.pos c hc).le]

/-- For a positive density the multiplier never exceeds the probability
of reaching the upper pool. -/
theorem eta_le_survival (hpos : ∀ t ∈ unit, 0 < F.pdf t) (hc : c ∈ unit) :
    eta F c ≤ 1 - F.cdf c := by
  have hs := sub_nonneg.mpr (cdf_bounds F hc).2
  have hp := mul_nonneg hc.1 (hpos _ hc).le
  have hd : 0 < c * F.pdf c + (1 - F.cdf c) := by
    rcases hc.1.eq_or_lt with he|hl
    · subst c
      simp [Vohra.Continuous.Law.cdf]
    exact add_pos_of_pos_of_nonneg (mul_pos hl (hpos _ hc)) hs
  rw [eta, div_le_iff₀ hd]
  nlinarith only [mul_nonneg hs hp]

/-- If virtual values strictly increase and the density is positive and
continuous, the adjusted score strictly increases in any comparison
whose lower type is at or below the pooling cutoff. -/
theorem score_lt {x y : ℝ} (hreg : Regular F)
    (hc : c ∈ unit) (hx : x ∈ unit) (hy : y ∈ unit) (hxc : x ≤ c) (hxy : x < y) :
    score F c x < score F c y := by
  rcases le_total (F.pdf y) (F.pdf x) with h|h
  · have hh := (hreg.multiplier hc).1
    exact add_lt_add_of_lt_of_le (hreg.regular hx hy hxy)
      (div_le_div_of_nonneg_left hh (hreg.pos _ hy) h)
  · have he := (eta_le_survival hreg.pos hc).trans
      (sub_le_sub_left (PoolFeasible.cdf_mono F hx hc hxc) 1)
    have hq : (1 - F.cdf y - eta F c) / F.pdf y ≤ (1 - F.cdf x - eta F c) / F.pdf x :=
      (div_le_div_of_nonneg_right
        (sub_le_sub (sub_le_sub_left (PoolFeasible.cdf_mono F hx hy hxy.le) 1) le_rfl) (hreg.pos _ hy).le).trans
        (div_le_div_of_nonneg_left (sub_nonneg.mpr he) (hreg.pos _ hx) h)
    unfold score Vohra.Continuous.Law.virtual
    simp only [sub_div] at hq ⊢
    linarith only [hxy, hq]

theorem virt_cont (h : Regular F) : ContinuousOn F.virtual unit :=
  continuousOn_id.sub ((continuousOn_const.sub (cdf_cont F)).div h.cont
    (fun _ hx => (h.pos _ hx).ne'))

theorem score_cont (h : Regular F) (c : ℝ) : ContinuousOn (score F c) unit :=
  h.virt_cont.add (continuousOn_const.div h.cont (fun _ hx => (h.pos _ hx).ne'))

theorem cdf_deriv (h : Regular F) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt F.cdf (F.pdf t) t := by
  apply intervalIntegral.integral_hasDerivAt_right
    (restrict_int F.integrable (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht))
  · exact (h.cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  · exact h.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)

/-- For a unit-interval law with positive continuous density
and strictly increasing virtual values, the virtual value integrated over
an upper tail equals its cutoff times its probability. -/
theorem tail_revenue (h : Regular F) (hc : c ∈ unit) :
    (∫ t in c..1, F.virtual t * F.pdf t) = c * (1 - F.cdf c) := by
  have cont : ContinuousOn (fun t => t * (F.cdf t - 1)) (Icc c 1) :=
    (continuousOn_id.mul ((cdf_cont F).sub continuousOn_const)).mono (Icc_subset_Icc hc.1 le_rfl)
  have int : IntervalIntegrable (fun t => F.virtual t * F.pdf t) volume c 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hc.2]
    exact (h.virt_cont.mul h.cont).mono (Icc_subset_Icc hc.1 le_rfl)
  have hd : ∀ t ∈ Ioo c 1, HasDerivAt (fun x => x * (F.cdf x - 1))
      (F.virtual t * F.pdf t) t := by
    intro t ht
    have mem : t ∈ Ioo (0:ℝ) 1 := ⟨hc.1.trans_lt ht.1,ht.2⟩
    have hp := (h.pos t (Ioo_subset_Icc_self mem)).ne'
    convert (hasDerivAt_id' t).mul ((h.cdf_deriv mem).sub_const 1) using 1
    unfold Vohra.Continuous.Law.virtual
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.2 cont hd int, cdf_one]
  ring

theorem score_density (h : Regular F) (c : ℝ) {t : ℝ} (ht : t ∈ unit) :
    score F c t * F.pdf t = F.virtual t * F.pdf t + eta F c := by
  rw [score, add_mul, div_mul_cancel₀ _ (h.pos _ ht).ne']

theorem tail_scores (h : Regular F) (hc : c ∈ unit) :
    (∫ t in c..1, score F c t * F.pdf t) =
      c * (1 - F.cdf c) + (1 - c) * eta F c := by
  have int : IntervalIntegrable (fun t => F.virtual t * F.pdf t) volume c 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hc.2]
    exact (h.virt_cont.mul h.cont).mono (Icc_subset_Icc hc.1 le_rfl)
  have eq : (∫ t in c..1, score F c t * F.pdf t) =
      ∫ t in c..1, F.virtual t * F.pdf t + eta F c := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hc.2]
    exact fun _ ht => h.score_density c (Icc_subset_Icc hc.1 le_rfl ht)
  rw [eq, intervalIntegral.integral_add int intervalIntegrable_const, h.tail_revenue hc,
    intervalIntegral.integral_const, smul_eq_mul]

/-- At every cutoff for a positive continuous unit-interval
density with strictly increasing virtual values, the unconditioned
expected excess of the adjusted score above its cutoff score on the
upper tail equals the proposed budget multiplier. -/
theorem excess (h : Regular F) (hc : c ∈ unit) :
    (∫ t in c..1, (score F c t - score F c c) * F.pdf t) = eta F c := by
  have ip := restrict_int F.integrable hc (right_mem_Icc.mpr zero_le_one)
  have isc : IntervalIntegrable (fun t => score F c t * F.pdf t) volume c 1 :=
    ip.continuousOn_mul (by
      rw [uIcc_of_le hc.2]
      exact (h.score_cont c).mono (Icc_subset_Icc hc.1 le_rfl))
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub isc (ip.const_mul _), h.tail_scores hc,
    intervalIntegral.integral_const_mul, upper_mass F hc]
  have den := (h.denom hc).ne'
  have pdf := (h.pos c hc).ne'
  unfold score Vohra.Continuous.Law.virtual eta
  field_simp
  ring

end Regular
end
end Vohra.BudgetLimit
