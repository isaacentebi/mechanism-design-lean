module

public import Vohra.Bargain.Threshold

@[expose] public section

/-! Average over the other party's private information, keeping all
allowed reports including null events in the player's own interval. -/

namespace Vohra.Bargain
open MeasureTheory Set Vohra.Continuous
noncomputable section

variable {a b c d : ℝ} (B : Law a b) (S : Law c d) {x p z : Rule}

/-- For independent types with densities on bounded intervals, measurable buyer charges and
seller receipts bounded on the report rectangle are integrable jointly and over the other
type at every admissible report by the paying or receiving party. -/
theorem bounded_transfers (mp : Measurable p) (mz : Measurable z)
    (P Z : ℝ) (hp : ∀ r, Box a b c d r → ‖p r‖ ≤ P)
    (hz : ∀ r, Box a b c d r → ‖z r‖ ≤ Z) :
    Transfers B S p z := by
  refine ⟨.of_bound mp.aestronglyMeasurable P ((ae_box B S).mono hp),
    .of_bound mz.aestronglyMeasurable Z ((ae_box B S).mono hz), ?_, ?_⟩
  · intro v hv
    exact .of_bound (mp.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable P
      (S.ae_mem.mono fun s hs => hp (v,s) ⟨hv,hs⟩)
  intro s hs
  exact .of_bound (mz.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable Z
    (B.ae_mem.mono fun v hv => hz (v,s) ⟨hv,hs⟩)

/-- The efficient rule's two threshold transfers have finite expectations
jointly and at every own report under independent interval laws. -/
theorem Efficient.transfers (hx : Efficient a b c d x) :
    Transfers B S (payment a x) (receipt d x) := by
  apply bounded_transfers B S ((measurable_const.max measurable_snd).mul hx.measurable)
    ((measurable_const.min measurable_fst).mul hx.measurable)
    (max |a| |max a d|) (max |min d a| |d|)
  · intro r hr
    have hh := hx.prob r hr
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg hh.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hh.2).trans
      (abs_le_max_abs_abs (le_max_left a r.2) (max_le_max le_rfl hr.2.2))
  intro r hr
  have hh := hx.prob r hr
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg hh.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hh.2).trans
    (abs_le_max_abs_abs (min_le_min le_rfl hr.1.1) (min_le_left d r.1))

variable {v s t : ℝ}

/-- With independent interval densities, measurable efficient trade and transfers
integrable jointly and at each party’s own reports, the expected payoff for any buyer value
and admissible report equals that value times the mean trade probability less the mean
charge. -/
theorem Efficient.payoff_buy (hx : Efficient a b c d x) (h : Transfers B S p z)
    (v : ℝ) (ht : t ∈ Icc a b) :
    v * buy S x t - buy S p t = ∫ s, v * x (t,s) - p (t,s) ∂S.μ := by
  rw [integral_sub ((hx.atBuy S ht).const_mul v) (h.atBuy t ht), integral_const_mul]
  rfl

/-- With independent interval densities, measurable efficient trade and transfers
integrable jointly and at each party’s own reports, the expected payoff for any seller cost
and admissible report equals the mean receipt less that cost times the mean trade
probability. -/
theorem Efficient.payoff_sell (hx : Efficient a b c d x) (h : Transfers B S p z)
    (s : ℝ) (ht : t ∈ Icc c d) :
    sell B z t - s * sell B x t = ∫ v, z (v,t) - s * x (v,t) ∂B.μ := by
  rw [integral_sub (h.atSell t ht) ((hx.atSell B ht).const_mul s), integral_const_mul]
  rfl

/-- For any efficient measurable trade lottery on independent compact
intervals, risk-neutral quasilinear parties facing the two threshold
transfers are truthful and willing to participate at every own type. -/
theorem Efficient.voluntary (hx : Efficient a b c d x) :
    Voluntary B S x (payment a x) (receipt d x) := by
  have hp := hx.transfers B S
  refine ⟨hp,?_,?_,?_,?_⟩
  · intro v hv t ht
    rw [hx.payoff_buy B S hp v ht,hx.payoff_buy B S hp v hv]
    exact integral_mono_ae (((hx.atBuy S ht).const_mul v).sub (hp.atBuy t ht))
      (((hx.atBuy S hv).const_mul v).sub (hp.atBuy v hv))
      (S.ae_mem.mono fun s hs => hx.buyer_truth hv hs ht)
  · intro s hs t ht
    have le : sell B (receipt d x) t - s * sell B x t ≤
        sell B (receipt d x) s - s * sell B x s := by
      rw [hx.payoff_sell B S hp s ht,hx.payoff_sell B S hp s hs]
      exact integral_mono_ae ((hp.atSell t ht).sub ((hx.atSell B ht).const_mul s))
        ((hp.atSell s hs).sub ((hx.atSell B hs).const_mul s))
        (B.ae_mem.mono fun v hv => hx.seller_truth hv hs ht)
    linarith
  · intro v hv
    rw [← sub_nonneg,hx.payoff_buy B S hp v hv]
    apply integral_nonneg_of_ae
    filter_upwards [S.ae_mem] with s hs
    rw [hx.buyer_rent hv hs]
    exact le_max_left _ _
  intro s hs
  rw [← sub_nonneg,hx.payoff_sell B S hp s hs]
  apply integral_nonneg_of_ae
  filter_upwards [B.ae_mem] with v hv
  rw [hx.seller_rent hv hs]
  exact le_max_left _ _

/-- At the lowest buyer value and the highest seller cost the respective
expected net gains from these transfers are exactly zero. -/
theorem Efficient.normalized (hx : Efficient a b c d x) :
    a * buy S x a - buy S (payment a x) a = 0 ∧
      sell B (receipt d x) d - d * sell B x d = 0 := by
  have ha := left_mem_Icc.mpr B.le
  have hd := right_mem_Icc.mpr S.le
  have hp := hx.transfers B S
  rw [hx.payoff_buy B S hp a ha,hx.payoff_sell B S hp d hd]
  constructor
  · apply integral_eq_zero_of_ae
    filter_upwards [S.ae_mem] with s hs
    rw [hx.buyer_rent ha hs, max_eq_left (sub_nonpos.mpr (le_max_left a s))]
    rfl
  apply integral_eq_zero_of_ae
  filter_upwards [B.ae_mem] with v hv
  rw [hx.seller_rent hv hd, max_eq_left (sub_nonpos.mpr (min_le_left d v))]
  rfl

end
end Vohra.Bargain
