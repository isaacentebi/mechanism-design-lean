module

public import Vohra.Bargain.Gains
public import Vohra.InterimRent.All

@[expose] public section

/-! Page 3. Missing strictly profitable agreements has positive
probability even if the mechanism may also make wasteful trades. -/

namespace Vohra.Bargain
open MeasureTheory Set Vohra.Continuous
noncomputable section

variable {a b c d : ℝ} (B : Law a b) (S : Law c d) {x p z : Rule}

private theorem buyer_strict (hx : Feasible a b c d x)
    (hle : strictTrade ≤ᵐ[B.μ.prod S.μ] x) :
    ∀ᵐ v ∂B.μ, buy S strictTrade v ≤ buy S x v := by
  filter_upwards [B.ae_mem, Measure.ae_ae_of_ae_prod hle] with v hv h
  exact integral_mono_ae (strict_efficient.atBuy S hv) ((hx.means B S).atBuy v hv) h

private theorem seller_strict (hx : Feasible a b c d x)
    (hle : strictTrade ≤ᵐ[B.μ.prod S.μ] x) :
    ∀ᵐ s ∂S.μ, sell B strictTrade s ≤ sell B x s := by
  have hswap : ∀ᵐ r ∂(S.μ.prod B.μ), strictTrade r.swap ≤ x r.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hle
  filter_upwards [S.ae_mem, Measure.ae_ae_of_ae_prod hswap] with s hs h
  exact integral_mono_ae (strict_efficient.atSell B hs) ((hx.means B S).atSell s hs) h

/-- For independent densities positive almost everywhere on compact
intervals, any Bayesian truthful interim-voluntary trade lottery with
integrable transfers that realizes almost every strict gain needs at
least the efficient minimum deficit, even if some trades destroy value. -/
theorem no_miss_bound (hb : B.Positive) (hs : S.Positive)
    (hx : Feasible a b c d x) (h : Voluntary B S x p z)
    (hle : strictTrade ≤ᵐ[B.μ.prod S.μ] x) :
    minimumDeficit B S ≤ deficit B S p z := by
  have hy : Efficient a b c d strictTrade := strict_efficient
  have ht := hy.voluntary B S
  have hu := hy.normalized B S
  have hr {v : ℝ} (hv : v ∈ Icc a b) := buyer_rent_mono B S h ht hb hu.1 (buyer_strict B S hx hle) hv
  have hk {s : ℝ} (hsx : s ∈ Icc c d) := seller_rent_mono B S h ht hs hu.2 (seller_strict B S hx hle) hsx
  have hp : Integrable (buy S p) B.μ := h.left.integral_prod_left
  have hz : Integrable (sell B z) S.μ := h.right.integral_prod_right
  have hu' : Integrable (buy S (payment a strictTrade)) B.μ := ht.left.integral_prod_left
  have hw : Integrable (sell B (receipt d strictTrade)) S.μ := ht.right.integral_prod_right
  have hr' := integral_mono_ae ((hy.feasible.buyer_mean B S).1.sub hu')
    ((hx.buyer_mean B S).1.sub hp) (B.ae_mem.mono fun _ hv => hr hv)
  have hk' := integral_mono_ae (hw.sub (hy.feasible.seller_mean B S).1)
    (hz.sub (hx.seller_mean B S).1) (S.ae_mem.mono fun _ hv => hk hv)
  have hc := add_le_add hr' hk'
  change (∫ v, v * buy S strictTrade v - buy S (payment a strictTrade) v ∂B.μ) +
    (∫ s, sell B (receipt d strictTrade) s - s * sell B strictTrade s ∂S.μ) ≤
    (∫ v, v * buy S x v - buy S p v ∂B.μ) + (∫ s, sell B z s - s * sell B x s ∂S.μ) at hc
  rw [accounting B S hy.feasible ht.toTransfers, accounting B S hx h.toTransfers,
    hy.threshold_deficit B S] at hc
  linarith only [hc,hx.best B S]

/-- At each pair of types this is the probability of failing to trade
despite a strict gain relative to keeping the initial assignment. -/
def miss (x : Rule) : Rule := fun r => if r.2 < r.1 then 1 - x r else 0

/-- For any measurable trade probability, the chance of no trade when value exceeds cost, set
to zero elsewhere, is a measurable probability on the same report rectangle. -/
theorem Feasible.miss (hx : Feasible a b c d x) : Feasible a b c d (Bargain.miss x) := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    (measurable_const.sub hx.measurable) measurable_const, ?_⟩
  intro r hr
  unfold Bargain.miss
  split
  · exact ⟨sub_nonneg.mpr (hx.prob r hr).2,sub_le_self _ (hx.prob r hr).1⟩
  simp

/-- For independent private values with densities positive almost
everywhere on overlapping compact intervals, any measurable trade lottery
with Bayesian truthfulness, interim participation, integrable transfers
and no expected outside subsidy misses a strict gain with positive probability. -/
theorem missed_agreements (hb : B.Positive) (hs : S.Positive)
    (hover : max a c < min b d) (hx : Feasible a b c d x)
    (h : Voluntary B S x p z) (hfund : deficit B S p z ≤ 0) :
    0 < ∫ r, miss x r ∂(B.μ.prod S.μ) := by
  have hn : 0 ≤ᵐ[B.μ.prod S.μ] miss x := (ae_box B S).mono fun r hr => (hx.miss.prob r hr).1
  by_contra! hle
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (hx.miss.means B S).left).mp
    (le_antisymm hle (integral_nonneg_of_ae hn))
  apply (not_le_of_gt ((minimum_pos_iff B S hb hs).mpr hover))
  refine (no_miss_bound B S hb hs hx h ?_).trans hfund
  filter_upwards [hz, ae_box B S] with r hr hbox
  change miss x r = 0 at hr
  unfold miss at hr
  unfold strictTrade
  split
  · rename_i hlt
    rw [ite_eq_left hlt] at hr
    exact (sub_eq_zero.mp hr).le
  exact (hx.prob r hbox).1

end
end Vohra.Bargain
