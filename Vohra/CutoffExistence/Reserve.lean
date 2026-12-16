module

public import Vohra.BudgetLimit.Score

@[expose] public section

/-! Section 6.3.1. For a fixed start of pooling, the adjusted score
determines the lower cutoff, including at the endpoints. -/

namespace Vohra.BudgetLimit.CutoffExistence
open MeasureTheory Set intervalIntegral
noncomputable section

variable {F : Law} {c : ℝ}

/-- For any density on [0,1], the budget multiplier is one when pooling starts at zero. -/
theorem eta_zero (F : Law) : eta F 0 = 1 := by
  simp [eta, Vohra.Continuous.Law.cdf]

/-- For any density on [0,1], the budget multiplier at pooling cutoff one is zero, using
Lean’s convention that zero divided by zero is zero if the density vanishes there. -/
theorem eta_one (F : Law) : eta F 1 = 0 := by
  simp [eta, Vohra.Continuous.Law.cdf, F.total]

/-- For a regular law, the budget multiplier is continuous throughout the unit interval. -/
theorem eta_continuous (h : Regular F) : ContinuousOn (eta F) unit := by
  have ht : ContinuousOn (fun c => 1 - F.cdf c) unit := continuousOn_const.sub (cdf_cont F)
  exact (ht.pow 2).div ((continuousOn_id.mul h.cont).add ht) fun _ hc => (h.denom hc).ne'

/-- For a regular law, the adjusted score is jointly continuous in the pooling cutoff and the type on the unit square. -/
theorem score_continuous (h : Regular F) :
    Continuous (fun p : unit × unit => score F p.1 p.2) := by
  have hv := h.virt_cont
  exact (hv.domRestrict.comp continuous_snd).add
    (((eta_continuous h).domRestrict.comp continuous_fst).div
      (h.cont.domRestrict.comp continuous_snd) fun p => (h.pos _ p.2.property).ne')

/-- For a positive continuous density on [0,1] with strictly increasing virtual values, every
pooling cutoff in [0,1] gives type zero a nonpositive adjusted score. -/
theorem score_zero (h : Regular F) (hc : c ∈ unit) : score F c 0 ≤ 0 := by
  simp only [score, Vohra.Continuous.Law.virtual, Vohra.Continuous.Law.cdf,
    integral_same, sub_zero, zero_sub, neg_add_le_iff_le_add, add_zero]
  exact div_le_div_of_nonneg_right (h.multiplier hc).2 (F.nonneg 0 (left_mem_Icc.mpr F.le))

/-- For a regular law, the adjusted score at the pooling cutoff is the cutoff squared times the density divided by the multiplier's positive denominator. -/
theorem score_self (h : Regular F) (hc : c ∈ unit) :
    score F c c = c^2 * F.pdf c / (c * F.pdf c + (1 - F.cdf c)) := by
  have hp := (h.pos _ hc).ne'
  have hd := (h.denom hc).ne'
  unfold score Vohra.Continuous.Law.virtual eta
  field_simp
  ring

/-- If a continuous strictly positive density f on [0,1] has distribution function F and strictly
increasing virtual values, every pooling cutoff c in [0,1] admits a reserve between zero and c where
virtual value plus η divided by the density is zero for η = (1 − F(c))² / (c f(c) + 1 − F(c)). -/
theorem exists_reserve (h : Regular F) (c : unit) :
    ∃ r : unit, (r : ℝ) ≤ c ∧ score F c r = 0 := by
  have hs : ContinuousOn (score F c) unit :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((score_continuous h).comp (continuous_const.prodMk continuous_id))
  have hi : 0 ≤ score F c c := by
    rw [score_self h c.property]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (F.nonneg _ c.property)) (h.denom c.property).le
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc c.property.1
    (hs.mono (Icc_subset_Icc le_rfl c.property.2)) ⟨score_zero h c.property, hi⟩
  exact ⟨⟨r, hr.1, hr.2.trans c.property.2⟩, hr.2, hz⟩

def reserve (h : Regular F) (c : unit) : unit := (exists_reserve h c).choose

/-- For a positive continuous density on [0,1] with strictly increasing virtual values, the
chosen reserve never exceeds its pooling cutoff in [0,1]. -/
theorem reserve_le (h : Regular F) (c : unit) : (reserve h c : ℝ) ≤ c :=
  (exists_reserve h c).choose_spec.1

/-- For a positive continuous density on [0,1] with strictly increasing virtual values, each
pooling cutoff in [0,1] gives an adjusted score of zero at its chosen reserve. -/
theorem score_reserve (h : Regular F) (c : unit) : score F c (reserve h c) = 0 :=
  (exists_reserve h c).choose_spec.2

/-- For a continuous strictly positive density on [0,1] with strictly increasing virtual values and
any pooling cutoff in [0,1], the reserve is the only type in [0,1] where virtual value plus the
cutoff’s budget multiplier divided by the type’s density is zero. -/
theorem reserve_eq_iff (h : Regular F) (c r : unit) : reserve h c = r ↔ score F c r = 0 := by
  refine ⟨fun e => e ▸ score_reserve h c, fun hr => Subtype.ext ?_⟩
  have he := (score_reserve h c).trans hr.symm
  rcases lt_trichotomy (reserve h c : ℝ) (r : ℝ) with lt|eq|gt
  · exact False.elim ((h.score_lt c.property (reserve h c).property r.property
      (reserve_le h c) lt).ne he)
  · exact eq
  · exact False.elim ((h.score_lt c.property r.property (reserve h c).property
      (gt.le.trans (reserve_le h c)) gt).ne he.symm)

/-- With a continuous strictly positive density on [0,1] and strictly increasing virtual values, the
unique reserve where the adjusted score vanishes varies continuously as the pooling cutoff ranges
from zero to one. -/
theorem reserve_continuous (h : Regular F) : Continuous (reserve h) := by
  apply continuous_of_isClosed_graph
  have hg : Function.graph (reserve h) = {p : unit × unit | score F p.1 p.2 = 0} := by
    ext ⟨c, r⟩
    exact reserve_eq_iff h c r
  rw [hg]
  exact isClosed_eq (score_continuous h) continuous_const

end
end Vohra.BudgetLimit.CutoffExistence
