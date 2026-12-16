module

public import Vohra.TradeCutoff.Strong

@[expose] public section

/-! Equality in the welfare bound under dominant strategies. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set
noncomputable section

variable {x p z : Rule}

private theorem strict_mul {a b : ℝ} (hb : 0 < b) (ha : a < 0) (c : ℝ) :
    a * b < max 0 a * c := by
  rw [max_eq_left ha.le, zero_mul]
  exact mul_neg_of_neg_of_pos ha hb

private theorem bound_mul {a b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) :
    a * b ≤ max 0 a * c :=
  (mul_le_mul_of_nonneg_right (le_max_right _ _) hb).trans
    (mul_le_mul_of_nonneg_left hbc (le_max_left _ _))

private theorem support (h : Statewise x p z) (r : ℝ × ℝ) (hr : Box 0 1 0 1 r)
    (he : (r.1 - r.2) * x r = upper x r) (ht : 0 < x r) :
    r.2 ≤ 1 / 2 ∧ 1 / 2 ≤ r.1 := by
  have hb : x r ≤ whenHighest x r.2 :=
    (h.buyer r.2 hr.2).monotone hr.1 (right_mem_Icc.mpr U.le) hr.1.2
  have hs : x r ≤ whenFree x r.1 :=
    neg_le_neg_iff.mp ((h.seller r.1 hr.1).monotone (left_mem_Icc.mpr U.le) hr.2 hr.2.1)
  unfold upper highValue lowCost at he
  rw [mul_comm (whenFree x _)] at he
  constructor
  · by_contra! hhigh
    linarith only [he,strict_mul ht (sub_neg.mpr hhigh) (whenFree x r.1),
      bound_mul (a := r.1-1/2) ht.le hb]
  by_contra! hlow
  linarith only [he,strict_mul ht (sub_neg.mpr hlow) (whenHighest x r.2),
    bound_mul (a := 1/2-r.2) ht.le hs]

/-- With independent unit-uniform private costs and values, dominant
truthfulness, voluntary participation and no outside money at every report,
any measurable lottery attaining 1/8 expected gain agrees almost surely
with trade at the posted price one half. -/
theorem Statewise.unique (h : Statewise x p z) (hw : surplus U U x = 1 / 8) :
    x =ᵐ[joint] postedTrade (1/2) := by
  have int := h.toFeasible.gains U U
  have hle : (fun r => (r.1 - r.2) * x r) ≤ᵐ[joint] upper x :=
    (ae_box U U).mono h.bounds
  have eq := (integral_eq_iff_of_ae_le int h.majorant.1 hle).mp
    (le_antisymm (integral_mono_ae int h.majorant.1 hle) (h.majorant.2.trans hw.ge))
  have sub : (fun r => (r.1 - r.2) * x r) ≤ᵐ[joint]
      fun r => (r.1 - r.2) * postedTrade (1/2) r := by
    filter_upwards [eq,ae_box U U] with r he hr
    by_cases htr : r.2 ≤ 1/2 ∧ 1/2 ≤ r.1
    · rw [postedTrade,ite_eq_left htr]
      exact mul_le_mul_of_nonneg_left (h.prob r hr).2 (sub_nonneg.mpr (htr.1.trans htr.2))
    have hz : x r = 0 := le_antisymm (le_of_not_gt fun t => htr (support h r hr he t)) (h.prob r hr).1
    rw [postedTrade,ite_eq_right htr,hz]
  have hm := (integral_eq_iff_of_ae_le int ((posted_feasible (1/2)).gains U U) sub).mp
    (hw.trans posted_optimal.2.symm)
  have : NullSingletonClass U.μ := by
    unfold Vohra.Continuous.Law.μ
    infer_instance
  have hn : ∀ᵐ r ∂joint, r.2 ≠ r.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_fst).compl).2
    exact Filter.Eventually.of_forall fun v => U.μ.ae_ne v
  filter_upwards [hm,hn] with r he hne
  exact mul_left_cancel₀ (sub_ne_zero.mpr hne.symm) he

end
end Vohra.Bargain.UnitMarket
