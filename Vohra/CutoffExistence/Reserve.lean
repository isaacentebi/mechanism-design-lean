module

public import Vohra.BudgetLimit.Basic

@[expose] public section

/-! Section 6.3.1. For a fixed start of pooling, the adjusted score
determines the lower cutoff, including at the endpoints. -/

namespace Vohra.BudgetLimit.CutoffExistence
open MeasureTheory Set intervalIntegral
noncomputable section

variable {F : Law} {c : ℝ}

theorem cdf_continuous (F : Law) : ContinuousOn F.cdf unit := by
  rw [unit, ← uIcc_of_le F.le]
  exact F.cdf_ac.continuousOn

private theorem cdf_mem (F : Law) (hc : c ∈ unit) : F.cdf c ∈ unit := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] F.pdf := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact F.nonneg t (Ioc_subset_Icc_self ht)
  exact ⟨integral_nonneg hc.1 fun t ht => F.nonneg t ⟨ht.1, ht.2.trans hc.2⟩,
    (integral_mono_interval le_rfl hc.1 hc.2 hn F.integrable).trans_eq F.total⟩

theorem denom_pos (h : Regular F) (hc : c ∈ unit) :
    0 < c * F.pdf c + (1 - F.cdf c) := by
  rcases hc.1.eq_or_lt with rfl | hp
  · simp [Vohra.Continuous.Law.cdf]
  exact add_pos_of_pos_of_nonneg (mul_pos hp (h.pos c hc)) (sub_nonneg.mpr (cdf_mem F hc).2)

/-- For a regular law and any pooling cutoff in the unit interval, the budget multiplier lies between zero and one. -/
theorem eta_mem (h : Regular F) (hc : c ∈ unit) : eta F c ∈ unit := by
  have hf := cdf_mem F hc
  have hd := denom_pos h hc
  refine ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_iff₀ hd).mpr ?_⟩
  rw [one_mul]
  exact (pow_le_of_le_one (sub_nonneg.mpr hf.2) (sub_le_self _ hf.1) (by decide : 2 ≠ 0)).trans
    (le_add_of_nonneg_left (mul_nonneg hc.1 (F.nonneg _ hc)))

theorem eta_zero (F : Law) : eta F 0 = 1 := by
  simp [eta, Vohra.Continuous.Law.cdf]

theorem eta_one (F : Law) : eta F 1 = 0 := by
  simp [eta, Vohra.Continuous.Law.cdf, F.total]

/-- For a regular law, the budget multiplier is continuous throughout the unit interval. -/
theorem eta_continuous (h : Regular F) : ContinuousOn (eta F) unit := by
  have ht : ContinuousOn (fun c => 1 - F.cdf c) unit := continuousOn_const.sub (cdf_continuous F)
  exact (ht.pow 2).div ((continuousOn_id.mul h.cont).add ht) fun _ hc => (denom_pos h hc).ne'

/-- For a regular law, the adjusted score is jointly continuous in the pooling cutoff and the type on the unit square. -/
theorem score_continuous (h : Regular F) :
    Continuous (fun p : unit × unit => score F p.1 p.2) := by
  have hv : ContinuousOn F.virtual unit := continuousOn_id.sub
    ((continuousOn_const.sub (cdf_continuous F)).div h.cont fun t ht => (h.pos t ht).ne')
  exact (hv.domRestrict.comp continuous_snd).add
    (((eta_continuous h).domRestrict.comp continuous_fst).div
      (h.cont.domRestrict.comp continuous_snd) fun p => (h.pos _ p.2.property).ne')

/-- For a regular law and a fixed pooling cutoff in the unit interval, the adjusted score increases strictly with type. -/
theorem score_strict (h : Regular F) (hc : c ∈ unit) : StrictMonoOn (score F c) unit := by
  intro s hs t ht hst
  exact add_lt_add_of_lt_of_le (h.regular hs ht hst)
    (div_le_div_of_nonneg_left (eta_mem h hc).1 (h.pos t ht) (h.decreasing hs ht hst.le))

theorem score_zero (h : Regular F) (hc : c ∈ unit) : score F c 0 ≤ 0 := by
  simp only [score, Vohra.Continuous.Law.virtual, Vohra.Continuous.Law.cdf,
    integral_same, sub_zero, zero_sub, neg_add_le_iff_le_add, add_zero]
  exact div_le_div_of_nonneg_right (eta_mem h hc).2 (F.nonneg 0 (left_mem_Icc.mpr F.le))

/-- For a regular law, the adjusted score at the pooling cutoff is the cutoff squared times the density divided by the multiplier's positive denominator. -/
theorem score_self (h : Regular F) (hc : c ∈ unit) :
    score F c c = c^2 * F.pdf c / (c * F.pdf c + (1 - F.cdf c)) := by
  have hp := (h.pos _ hc).ne'
  have hd := (denom_pos h hc).ne'
  unfold score Vohra.Continuous.Law.virtual eta
  field_simp
  ring

/-- For a regular law, the adjusted score has a zero between type zero and any chosen pooling cutoff in the unit interval. -/
theorem exists_reserve (h : Regular F) (c : unit) :
    ∃ r : unit, (r : ℝ) ≤ c ∧ score F c r = 0 := by
  have hs : ContinuousOn (score F c) unit :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((score_continuous h).comp (continuous_const.prodMk continuous_id))
  have hi : 0 ≤ score F c c := by
    rw [score_self h c.property]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (F.nonneg _ c.property)) (denom_pos h c.property).le
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc c.property.1
    (hs.mono (Icc_subset_Icc le_rfl c.property.2)) ⟨score_zero h c.property, hi⟩
  exact ⟨⟨r, hr.1, hr.2.trans c.property.2⟩, hr.2, hz⟩

def reserve (h : Regular F) (c : unit) : unit := (exists_reserve h c).choose

theorem reserve_le (h : Regular F) (c : unit) : (reserve h c : ℝ) ≤ c :=
  (exists_reserve h c).choose_spec.1

theorem score_reserve (h : Regular F) (c : unit) : score F c (reserve h c) = 0 :=
  (exists_reserve h c).choose_spec.2

/-- For a regular law and a pooling cutoff in the unit interval, the reserve is the only type in that interval with zero adjusted score. -/
theorem reserve_eq_iff (h : Regular F) (c r : unit) : reserve h c = r ↔ score F c r = 0 := by
  refine ⟨fun e => e ▸ score_reserve h c, fun hr => Subtype.ext ?_⟩
  exact (score_strict h c.property).injOn (reserve h c).property r.property
    ((score_reserve h c).trans hr.symm)

/-- For a regular law, the unique reserve varies continuously with the pooling cutoff on the full unit interval. -/
theorem reserve_continuous (h : Regular F) : Continuous (reserve h) := by
  apply continuous_of_isClosed_graph
  have hg : Function.graph (reserve h) = {p : unit × unit | score F p.1 p.2 = 0} := by
    ext ⟨c, r⟩
    exact reserve_eq_iff h c r
  rw [hg]
  exact isClosed_eq (score_continuous h) continuous_const

end
end Vohra.BudgetLimit.CutoffExistence
