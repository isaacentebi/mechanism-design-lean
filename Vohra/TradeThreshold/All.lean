module

public import Vohra.TradeCutoff.Bounds

@[expose] public section

/-! Pages 3 and 140–141, the continuous uniform example.
The buyer pays the lowest winning bid and the seller receives the highest
winning ask, with a sale at equality and zero transfers without trade. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set
noncomputable section

def thresholdCharge (k : ℝ) : Rule := fun r => (r.2 + k) * cutoff k r
def thresholdReceipt (k : ℝ) : Rule := fun r => (r.1 - k) * cutoff k r

/-- For real value v, cost s and cutoff k, trading when s + k ≤ v, charging s + k and
paying the seller v − k only on sale gives each truthful party the quasilinear gain
max(0, v − s − k) over no trade. -/
theorem threshold_rents (k v s : ℝ) :
    v * cutoff k (v,s) - thresholdCharge k (v,s) = max 0 (v - (s + k)) ∧
    thresholdReceipt k (v,s) - s * cutoff k (v,s) = max 0 (v - (s + k)) := by
  by_cases h : s + k ≤ v
  · simp [thresholdCharge, thresholdReceipt, cutoff, h]
    ring
  simp [thresholdCharge, thresholdReceipt, cutoff, h, max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]

/-- With real reports and quasilinear payoffs, when trade occurs exactly for v ≥ s + k
at buyer charge s + k and seller receipt v − k with no other payments, neither party can
gain by lying against any report of the other, for any real cutoff k. -/
theorem threshold_truth (k v s r t : ℝ) :
    v * cutoff k (r,s) - thresholdCharge k (r,s) ≤
      v * cutoff k (v,s) - thresholdCharge k (v,s) ∧
    thresholdReceipt k (v,t) - s * cutoff k (v,t) ≤
      thresholdReceipt k (v,s) - s * cutoff k (v,s) := by
  rw [(threshold_rents k v s).1, (threshold_rents k v s).2]
  constructor
  · simp only [thresholdCharge, cutoff]
    split
    · simpa only [mul_one] using le_max_right 0 (v - (s + k))
    · simpa only [mul_zero, sub_zero] using le_max_left 0 (v - (s + k))
  simp only [thresholdReceipt, cutoff]
  split
  · rw [mul_one, mul_one, sub_right_comm, ← sub_add_eq_sub_sub]
    exact le_max_right _ _
  simpa only [mul_zero, sub_zero] using le_max_left 0 (v - (s + k))

/-- For any real value v, cost s and cutoff k, each truthful quasilinear party weakly
prefers participating to no trade at every report of the other when trade requires
v ≥ s + k and only sales incur the charge s + k and receipt v − k. -/
theorem threshold_ir (k v s : ℝ) :
    thresholdCharge k (v,s) ≤ v * cutoff k (v,s) ∧
    s * cutoff k (v,s) ≤ thresholdReceipt k (v,s) := by
  constructor
  · rw [← sub_nonneg, (threshold_rents k v s).1]
    exact le_max_left _ _
  rw [← sub_nonneg, (threshold_rents k v s).2]
  exact le_max_left _ _

variable {k : ℝ}

private theorem transfers (hk : 0 ≤ k) :
    Transfers U U (thresholdCharge k) (thresholdReceipt k) := by
  apply bounded_transfers U U (p := thresholdCharge k) (z := thresholdReceipt k)
    ((measurable_snd.add measurable_const).mul (feasible k).measurable)
    ((measurable_fst.sub measurable_const).mul (feasible k).measurable) 1 1
  · rintro ⟨v,s⟩ ⟨hv,hs⟩
    simp only [thresholdCharge, cutoff, Real.norm_eq_abs]
    split
    · next h =>
        rw [mul_one, abs_of_nonneg (add_nonneg hs.1 hk)]
        exact h.trans hv.2
    simp
  rintro ⟨v,s⟩ ⟨hv,hs⟩
  simp only [thresholdReceipt, cutoff, Real.norm_eq_abs]
  split
  · next h =>
      rw [mul_one, abs_of_nonneg (hs.1.trans (le_sub_iff_add_le.mpr h))]
      exact (sub_le_self v hk).trans hv.2
  simp

private theorem buyer_mean (hk : 0 ≤ k) (v : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    v * buy U (cutoff k) r - buy U (thresholdCharge k) r =
      ∫ s, v * cutoff k (r,s) - thresholdCharge k (r,s) ∂U.μ := by
  rw [integral_sub ((((feasible k).means U U).atBuy r hr).const_mul v)
    ((transfers hk).atBuy r hr), integral_const_mul]
  rfl

private theorem seller_mean (hk : 0 ≤ k) (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sell U (thresholdReceipt k) t - s * sell U (cutoff k) t =
      ∫ v, thresholdReceipt k (v,t) - s * cutoff k (v,t) ∂U.μ := by
  rw [integral_sub ((transfers hk).atSell t ht)
    ((((feasible k).means U U).atSell t ht).const_mul s), integral_const_mul]
  rfl

/-- For independent uniform value v and cost s on [0,1] and any nonnegative cutoff k,
trade exactly for v ≥ s + k with charge s + k and receipt v − k only on sale makes truthful
participation optimal in expectation for every quasilinear type facing a truthful partner. -/
theorem threshold_voluntary (hk : 0 ≤ k) :
    Voluntary U U (cutoff k) (thresholdCharge k) (thresholdReceipt k) := by
  have hx := (feasible k).means U U
  have hp := transfers hk
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · intro v hv r hr
    rw [buyer_mean hk v hr, buyer_mean hk v hv]
    exact integral_mono (((hx.atBuy r hr).const_mul v).sub (hp.atBuy r hr))
      (((hx.atBuy v hv).const_mul v).sub (hp.atBuy v hv)) (fun s => (threshold_truth k v s r s).1)
  · intro s hs t ht
    simp only [mul_neg, sub_neg_eq_add, neg_add_eq_sub]
    rw [seller_mean hk s ht, seller_mean hk s hs]
    exact integral_mono ((hp.atSell t ht).sub ((hx.atSell t ht).const_mul s))
      ((hp.atSell s hs).sub ((hx.atSell s hs).const_mul s)) (fun v => (threshold_truth k v s v t).2)
  · intro v hv
    rw [← sub_nonneg, buyer_mean hk v hv]
    exact integral_nonneg fun s => sub_nonneg.mpr (threshold_ir k v s).1
  intro s hs
  rw [← sub_nonneg, seller_mean hk s hs]
  exact integral_nonneg fun v => sub_nonneg.mpr (threshold_ir k v s).2

private theorem endpoints (hk : 0 ≤ k) :
    bottomRent U 0 (cutoff k) (thresholdCharge k) = 0 ∧
    topRent U 1 (cutoff k) (thresholdReceipt k) = 0 := by
  rw [bottomRent, topRent, buyer_mean hk 0 (left_mem_Icc.mpr U.le),
    seller_mean hk 1 (right_mem_Icc.mpr U.le)]
  constructor
  · apply integral_eq_zero_of_ae
    filter_upwards [U.ae_mem] with s hs
    rw [(threshold_rents k 0 s).1, max_eq_left (sub_nonpos.mpr (add_nonneg hs.1 hk))]
    rfl
  apply integral_eq_zero_of_ae
  filter_upwards [U.ae_mem] with v hv
  rw [(threshold_rents k v 1).2,
    max_eq_left (sub_nonpos.mpr (hv.2.trans (le_add_of_nonneg_right hk)))]
  rfl

/-- With independent uniform value v and cost s on [0,1] and k in [0,1], charging
s + k and paying the seller v − k only on sales at v ≥ s + k gives expected deficit
(1 − k)²(1 − 4k)/6. -/
theorem threshold_deficit (hk : k ∈ Icc (0 : ℝ) 1) :
    deficit U U (thresholdCharge k) (thresholdReceipt k) = (1 - k)^2 * (1 - 4*k) / 6 := by
  rw [financing (feasible k) (threshold_voluntary hk.1), (endpoints hk.1).1,
    (endpoints hk.1).2, identity (feasible k), cutoff_surplus hk, cutoff_area hk]
  ring

/-- For quasilinear parties with independent uniform value and cost on [0,1] and k in
[0,1], trading for gains of at least k admits integrable transfers making honest reporting
a Bayesian equilibrium with voluntary participation at every type and expected deficit
(1 − k)²(1 − 4k)/6. -/
theorem threshold {k : ℝ} (hk : k ∈ Set.Icc (0:ℝ) 1) :
    ∃ p z, Voluntary U U (cutoff k) p z ∧ deficit U U p z = (1-k)^2 * (1-4*k)/6 :=
  ⟨_, _, threshold_voluntary hk.1, threshold_deficit hk⟩

/-- With value v, cost s and cutoff k in [0,1], charging s + k and paying v − k only
when v ≥ s + k covers the seller’s receipt at every report pair exactly when k ≥ ½. -/
theorem threshold_ex_post_iff (hk : k ∈ Icc (0 : ℝ) 1) :
    (∀ r, Box 0 1 0 1 r → thresholdReceipt k r ≤ thresholdCharge k r) ↔ 1 / 2 ≤ k := by
  constructor
  · intro h
    have he := h (1,0) ⟨right_mem_Icc.mpr U.le, left_mem_Icc.mpr U.le⟩
    simp only [thresholdReceipt, thresholdCharge, cutoff, zero_add, ite_eq_left hk.2, mul_one] at he
    linarith
  rintro h ⟨v,s⟩ ⟨hv,hs⟩
  exact mul_le_mul_of_nonneg_right (show v - k ≤ s + k by linarith [hv.2, hs.1])
    ((feasible k).prob (v,s) ⟨hv,hs⟩).1

/-- Truth and participation for the fixed cutoff at every pair of unit-interval reports. -/
structure ExPostCutoff (k : ℝ) (p z : Rule) : Prop where
  buyer : ∀ s ∈ Icc (0 : ℝ) 1, IC.HonestOn (Icc 0 1)
    (fun v => cutoff k (v,s)) (fun v => p (v,s))
  seller : ∀ v ∈ Icc (0 : ℝ) 1, IC.HonestOn (Icc 0 1)
    (fun s => -cutoff k (v,s)) (fun s => -z (v,s))
  buyerIR : ∀ r, Box 0 1 0 1 r → p r ≤ r.1 * cutoff k r
  sellerIR : ∀ r, Box 0 1 0 1 r → r.2 * cutoff k r ≤ z r

/-- For quasilinear parties with value v and cost s in [0,1] and any nonnegative k,
among all payments making trade at v ≥ s + k truthful in dominant strategies and voluntary
at every report pair, charging s + k and paying v − k only on sale gives the largest buyer
charge and smallest seller receipt at every pair. -/
theorem threshold_extremes (hk : 0 ≤ k) :
    ExPostCutoff k (thresholdCharge k) (thresholdReceipt k) ∧
    ∀ p z, ExPostCutoff k p z → ∀ r, Box 0 1 0 1 r →
      p r ≤ thresholdCharge k r ∧ thresholdReceipt k r ≤ z r := by
  constructor
  · refine ⟨fun s _ v _ r _ => (threshold_truth k v s r s).1, ?_,
      fun r _ => (threshold_ir k r.1 r.2).1, fun r _ => (threshold_ir k r.1 r.2).2⟩
    intro v _ s _ t _
    simpa only [mul_neg, sub_neg_eq_add, neg_add_eq_sub] using (threshold_truth k v s v t).2
  rintro p z h ⟨v,s⟩ ⟨hv,hs⟩
  change v ∈ Icc (0 : ℝ) 1 at hv
  change s ∈ Icc (0 : ℝ) 1 at hs
  by_cases sale : s + k ≤ v
  · -- Both parties can imitate their marginal trading type without losing the trade.
    have hb : s + k ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg hs.1 hk, sale.trans hv.2⟩
    have hw : v - k ∈ Icc (0 : ℝ) 1 :=
      ⟨hs.1.trans (le_sub_iff_add_le.mpr sale), (sub_le_self v hk).trans hv.2⟩
    have a := h.buyer s hs v hv (s+k) hb
    have b := h.buyerIR (s+k,s) ⟨hb,hs⟩
    have c := h.seller v hv s hs (v-k) hw
    have d := h.sellerIR (v,v-k) ⟨hv,hw⟩
    simp only [thresholdCharge, thresholdReceipt, cutoff, sale, sub_add_cancel,
      le_refl, ite_true, mul_one] at a b c d ⊢
    constructor <;> linarith
  have a := h.buyerIR (v,s) ⟨hv,hs⟩
  have b := h.sellerIR (v,s) ⟨hv,hs⟩
  simpa only [thresholdCharge, thresholdReceipt, cutoff, ite_eq_right sale, mul_zero] using
    And.intro a b

/-- With quasilinear payoffs, value v, cost s and cutoff k in [0,1], the rule trading
exactly when v ≥ s + k admits dominant-strategy truthful payments with voluntary participation
and no subsidy at every report pair exactly when k ≥ ½. -/
theorem cutoff_ex_post_iff (hk : k ∈ Icc (0 : ℝ) 1) :
    (∃ p z, ExPostCutoff k p z ∧ ∀ r, Box 0 1 0 1 r → z r ≤ p r) ↔ 1 / 2 ≤ k := by
  rw [← threshold_ex_post_iff hk]
  obtain ⟨h, best⟩ := threshold_extremes hk.1
  constructor
  · rintro ⟨p,z,hp,covered⟩ r hr
    obtain ⟨a,b⟩ := best p z hp r hr
    exact b.trans ((covered r hr).trans a)
  exact fun covered => ⟨_, _, h, covered⟩

end
end Vohra.Bargain.UnitMarket
