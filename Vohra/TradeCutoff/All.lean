module

public import Vohra.TradeCutoff.Unique
public import Vohra.TradeImplication.All

@[expose] public section

/-! Chapters 1 and 6. Sharp loss from requiring incentives and funding
to hold at every pair of reports, including pairs of probability zero. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set
noncomputable section

variable {x p z : Rule}

/-- For independent unit-uniform private costs and values, dominant
truthfulness, voluntary participation and no outside money at every report
force any measurable lottery to miss a strict gain on at least 1/4 of
all draws, with equality only at the half-price allocation almost surely. -/
theorem Statewise.missed (h : Statewise x p z) :
    1 / 4 ≤ (∫ r, miss x r ∂joint) ∧
    ((∫ r, miss x r ∂joint) = 1 / 4 → x =ᵐ[joint] postedTrade (1/2)) := by
  obtain ⟨ht,hb⟩ := h.interim
  have hc := cash_bound h.toFeasible ht
  have hl := miss_lower h.toFeasible
  have hw := h.bound
  constructor
  · linarith
  intro he
  exact h.unique (by linarith)

/-- A posted price of one half misses a strict gain on exactly 1/4 of
all pairs of independent unit-uniform buyer values and seller costs. -/
theorem posted_missed : (∫ r, miss (postedTrade (1/2)) r ∂joint) = 1 / 4 := by
  have ht : Feasible 0 1 0 1 strictTrade := strict_efficient.feasible
  have : NullSingletonClass U.μ := by
    unfold Vohra.Continuous.Law.μ
    infer_instance
  have hn : ∀ᵐ r ∂joint, r.2 ≠ r.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_fst).compl).2
    exact Filter.Eventually.of_forall fun v => U.μ.ae_ne v
  have he : miss (postedTrade (1/2)) =ᵐ[joint] fun r => strictTrade r - postedTrade (1/2) r := by
    filter_upwards [hn] with r hr
    rcases hr.lt_or_gt with h|h
    · simp [miss,strictTrade,h]
    have hn' : ¬ (r.2 ≤ 1/2 ∧ 1/2 ≤ r.1) := fun hc => h.not_ge (hc.1.trans hc.2)
    simp only [miss,strictTrade,ite_eq_right h.not_gt,postedTrade,ite_eq_right hn',sub_zero]
  rw [integral_congr_ae he,integral_sub (ht.means U U).left
    ((posted_feasible _).means U U).left, strict_area,
    posted_probability (by constructor <;> norm_num)]
  norm_num

end
end Vohra.Bargain.UnitMarket
