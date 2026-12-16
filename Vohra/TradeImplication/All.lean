module

public import Vohra.TradeCutoff.Strong
public import Vohra.Continuous.Payments

@[expose] public section

/-! Page 3 and §6.4.1. Dominant strategies and pointwise participation
and financing determine both payments from the trade probabilities.
No condition on transfers outside the allowed reports is needed. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set
noncomputable section

namespace Statewise
variable {x p z : Rule}

private theorem caps (h : Statewise x p z) (r : ℝ × ℝ) (hr : Box 0 1 0 1 r) :
    0 ≤ z r ∧ p r ≤ x r := by
  obtain ⟨a, _, b⟩ := h.gains r hr
  have hn := (h.prob r hr).1
  exact ⟨(mul_nonneg hr.2.1 hn).trans a, b.trans (mul_le_of_le_one_left hn hr.1.2)⟩

/-- With quasilinear payoffs, measurable trade probabilities, dominant truth and voluntary
participation without subsidy at every report pair in [0,1]², a zero-value buyer pays zero
and a unit-cost seller receives exactly the probability of trade. -/
theorem endpoints (h : Statewise x p z) {v s : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : p (0,s) = 0 ∧ z (v,1) = x (v,1) := by
  have l : Box 0 1 0 1 (0,s) := ⟨left_mem_Icc.mpr U.le, hs⟩
  have r : Box 0 1 0 1 (v,1) := ⟨hv, right_mem_Icc.mpr U.le⟩
  obtain ⟨_, a, b⟩ := h.gains _ l
  obtain ⟨c, d, _⟩ := h.gains _ r
  exact ⟨le_antisymm (by simpa using b) ((h.caps _ l).1.trans a),
    le_antisymm (d.trans (h.caps _ r).2) (by simpa using c)⟩

/-- For a measurable trade lottery with dominant truth, voluntary participation and
no subsidy at every report pair in [0,1]², the quasilinear buyer’s gain equals the integral
of trade probabilities from zero to value and the seller’s gain equals the integral from
cost to one, each holding the other report fixed. -/
theorem envelopes (h : Statewise x p z) {v s : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    p (v,s) = v * x (v,s) - (∫ t in (0 : ℝ)..v, x (t,s)) ∧
    z (v,s) = s * x (v,s) + (∫ t in s..(1 : ℝ), x (v,t)) := by
  obtain ⟨hp,hz⟩ := h.endpoints hv hs
  have hb := ((IC.payment_formula ordConnected_Icc (left_mem_Icc.mpr U.le)).mp
    (h.buyer s hs)).2 v hv
  have ht := ((IC.payment_formula ordConnected_Icc (right_mem_Icc.mpr U.le)).mp
    (h.seller v hv)).2 s hs
  constructor
  · simpa only [hp, zero_mul, sub_zero] using hb
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm] at ht
  simp only [hz, one_mul, mul_neg] at ht
  linarith

/-- With quasilinear payoffs, measurable trade probabilities, dominant truth and voluntary
participation without subsidy at every report pair in [0,1]², both transfers agree throughout
the square with measurable functions bounded between zero and one there. -/
theorem measurable_prices (h : Statewise x p z) :
    ∃ P Z : Rule, Measurable P ∧ Measurable Z ∧ ∀ r, Box 0 1 0 1 r →
      P r = p r ∧ Z r = z r ∧ P r ∈ Icc (0 : ℝ) 1 ∧ Z r ∈ Icc (0 : ℝ) 1 := by
  let P : Rule := fun r => r.1 * x r - ∫ t in (0 : ℝ)..r.1, x (t,r.2)
  let Z : Rule := fun r => r.2 * x r + ∫ t in r.2..(1 : ℝ), x (r.1,t)
  refine ⟨P, Z, ?_, ?_, ?_⟩
  · exact (measurable_fst.fun_mul h.measurable).fun_sub
      (Vohra.Continuous.measurable_interval (g := fun r t => x (t,r.2))
        measurable_const measurable_fst
        (h.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  · exact (measurable_snd.fun_mul h.measurable).fun_add
      (Vohra.Continuous.measurable_interval (g := fun r t => x (r.1,t))
        measurable_snd measurable_const
        (h.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  intro r hr
  obtain ⟨hb,hs⟩ := h.envelopes hr.1 hr.2
  obtain ⟨hz,hp⟩ := h.caps r hr
  have he := (h.gains r hr).2.1
  have up := hp.trans (h.prob r hr).2
  refine ⟨hb.symm, hs.symm, ?_, ?_⟩
  · rw [show P r = p r from hb.symm]
    exact ⟨hz.trans he, up⟩
  rw [show Z r = z r from hs.symm]
  exact ⟨hz,he.trans up⟩

/-- For independent uniform value and cost on [0,1], a measurable trade lottery with
quasilinear payoffs, dominant truth and voluntary participation without subsidy at every
report pair has integrable transfers jointly and at every own report. -/
theorem transfers (h : Statewise x p z) : Transfers U U p z := by
  obtain ⟨P,Z,mp,mz,e⟩ := h.measurable_prices
  have cap {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : ‖v‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hv.1]
    exact hv.2
  have hi := bounded_transfers U U mp mz 1 1 (fun r hr => cap (e r hr).2.2.1)
    (fun r hr => cap (e r hr).2.2.2)
  refine ⟨hi.left.congr ((ae_box U U).mono fun r hr => (e r hr).1),
    hi.right.congr ((ae_box U U).mono fun r hr => (e r hr).2.1), ?_, ?_⟩
  · intro v hv
    exact (hi.atBuy v hv).congr (U.ae_mem.mono fun s hs => (e (v,s) ⟨hv,hs⟩).1)
  intro s hs
  exact (hi.atSell s hs).congr (U.ae_mem.mono fun v hv => (e (v,s) ⟨hv,hs⟩).2.1)

/-- With independent uniform value and cost on [0,1] and quasilinear payoffs, any
measurable trade lottery with dominant truth, voluntary participation and no subsidy at
every report pair is Bayesian truthful with interim participation, integrable transfers
and no expected deficit. -/
theorem interim {x p z : Rule} (h : Statewise x p z) :
    Voluntary U U x p z ∧ deficit U U p z ≤ 0 := by
  have hi := h.transfers
  have hx := h.toFeasible.means U U
  refine ⟨⟨hi, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv r hr
    simp only [buy, ← integral_const_mul]
    rw [← integral_sub ((hx.atBuy r hr).const_mul v) (hi.atBuy r hr),
      ← integral_sub ((hx.atBuy v hv).const_mul v) (hi.atBuy v hv)]
    exact integral_mono_ae (((hx.atBuy r hr).const_mul v).sub (hi.atBuy r hr))
      (((hx.atBuy v hv).const_mul v).sub (hi.atBuy v hv))
      (U.ae_mem.mono fun s hs => h.buyer s hs v hv r hr)
  · intro s hs t ht
    simp only [mul_neg, sub_neg_eq_add, neg_add_eq_sub, sell, ← integral_const_mul]
    rw [← integral_sub (hi.atSell t ht) ((hx.atSell t ht).const_mul s),
      ← integral_sub (hi.atSell s hs) ((hx.atSell s hs).const_mul s)]
    refine integral_mono_ae ((hi.atSell t ht).sub ((hx.atSell t ht).const_mul s))
      ((hi.atSell s hs).sub ((hx.atSell s hs).const_mul s)) ?_
    filter_upwards [U.ae_mem] with v hv
    simpa only [Pi.sub_apply, mul_neg, sub_neg_eq_add, neg_add_eq_sub]
      using h.seller v hv s hs t ht
  · intro v hv
    rw [buy, buy, ← integral_const_mul]
    exact integral_mono_ae (hi.atBuy v hv) ((hx.atBuy v hv).const_mul v)
      (U.ae_mem.mono fun s hs => (h.gains (v,s) ⟨hv,hs⟩).2.2)
  · intro s hs
    rw [sell, sell, ← integral_const_mul]
    exact integral_mono_ae ((hx.atSell s hs).const_mul s) (hi.atSell s hs)
      (U.ae_mem.mono fun v hv => (h.gains (v,s) ⟨hv,hs⟩).1)
  exact integral_nonpos_of_ae ((ae_box U U).mono fun r hr => sub_nonpos.mpr (h.gains r hr).2.1)

end Statewise
end
end Vohra.Bargain.UnitMarket
