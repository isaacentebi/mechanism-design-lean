module

public import Vohra.Bargain.Deficit

@[expose] public section

/-! Page 3. Exact Myerson–Satterthwaite deficit with two independent
types, arbitrary measurable tie choices and interim participation. -/

namespace Vohra.Bargain
open MeasureTheory Set Vohra.Continuous
noncomputable section

variable {a b c d : ℝ} (B : Law a b) (S : Law c d) {x p z : Rule}

/-- With independent densities on compact intervals, quasilinear
risk-neutral parties, efficient trade, Bayesian truth, interim participation
and integrable transfers, the mean deficit is the threshold deficit plus
the gains of the lowest buyer and highest seller. -/
theorem Voluntary.identity (h : Voluntary B S x p z) (hx : Efficient a b c d x) :
    deficit B S p z = minimumDeficit B S + bottomRent S a x p + topRent B d x z := by
  have ht := hx.transfers B S
  have buy_eq : (∫ v, buy S p v ∂B.μ) =
      (∫ v, buy S (payment a x) v ∂B.μ) - bottomRent S a x p := by
    calc
      _ = ∫ v, buy S (payment a x) v - bottomRent S a x p ∂B.μ :=
        integral_congr_ae (B.ae_mem.mono fun _ hv => h.buyer_formula B S hx hv)
      _ = _ := by
        have hi : Integrable (buy S (payment a x)) B.μ := ht.left.integral_prod_left
        rw [integral_sub hi (integrable_const _)]
        simp
  have sell_eq : (∫ s, sell B z s ∂S.μ) =
      (∫ s, sell B (receipt d x) s ∂S.μ) + topRent B d x z := by
    calc
      _ = ∫ s, sell B (receipt d x) s + topRent B d x z ∂S.μ :=
        integral_congr_ae (S.ae_mem.mono fun _ hs => h.seller_formula B S hx hs)
      _ = _ := by
        have hi : Integrable (sell B (receipt d x)) S.μ := ht.right.integral_prod_right
        rw [integral_add hi (integrable_const _)]
        simp
  rw [h.toTransfers.deficit_eq B S, ← hx.threshold_deficit B S, ht.deficit_eq B S, buy_eq, sell_eq]
  ring

/-- For efficient, Bayesian truthful, interim-voluntary trade under
independent densities, no integrable transfer scheme requires less
expected subsidy than the two threshold prices. -/
theorem Voluntary.lower (h : Voluntary B S x p z) (hx : Efficient a b c d x) :
    minimumDeficit B S ≤ deficit B S p z := by
  rw [h.identity B S hx]
  exact (le_add_of_nonneg_right (sub_nonneg.mpr (h.buyerIR a (left_mem_Icc.mpr B.le)))).trans
    (le_add_of_nonneg_right (sub_nonneg.mpr (h.sellerIR d (right_mem_Icc.mpr S.le))))

/-- With private interval values and costs independently distributed
by densities, the least expected deficit among all efficient Bayesian
truthful, interim-voluntary schemes is attained by dominant-strategy
threshold transfers for every efficient trade rule. -/
theorem Efficient.least (hx : Efficient a b c d x) :
    IsLeast {y : ℝ | ∃ x p z, Efficient a b c d x ∧ Voluntary B S x p z ∧
        y = deficit B S p z} (minimumDeficit B S) :=
  ⟨⟨x, _, _, hx, hx.voluntary B S, (hx.threshold_deficit B S).symm⟩,
    by rintro _ ⟨_,_,_,hy,h,rfl⟩; exact h.lower B S hy⟩

/-- Under independent densities positive almost everywhere on the two
compact intervals, achieving efficient voluntary Bayesian trade has a
strictly positive minimum mean deficit exactly for overlapping interiors. -/
theorem minimum_pos_iff (hb : B.Positive) (hs : S.Positive) :
    0 < minimumDeficit B S ↔ max a c < min b d := by
  rw [minimumDeficit]
  constructor
  · intro hn
    exact (gap_pos_iff B S hb hs).mp ((le_max_left 0 (a-d)).trans_lt (sub_pos.mp hn))
  intro h
  have had : a < d := (le_max_left _ _).trans_lt (h.trans_le (min_le_right _ _))
  rw [max_eq_left (sub_nonpos.mpr had.le),sub_zero]
  exact gap_pos B S hb hs h

/-- Myerson–Satterthwaite, page 3. With independent densities positive
almost everywhere on overlapping compact intervals, efficient trade,
Bayesian honesty, interim voluntary participation and integrable transfers
force a strictly positive expected outside subsidy. -/
theorem myerson_satterthwaite (hb : B.Positive) (hs : S.Positive)
    (hover : max a c < min b d) (hx : Efficient a b c d x) (h : Voluntary B S x p z) :
    0 < deficit B S p z :=
  ((minimum_pos_iff B S hb hs).mpr hover).trans_le (h.lower B S hx)

end
end Vohra.Bargain
