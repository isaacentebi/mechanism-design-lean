module

public import Vohra.FiniteBargain.Efficiency

@[expose] public section

/-! Trading at equality changes neither party's gross contribution to total
surplus, but it can increase the rents needed for truthfulness. The best
budget test among all efficient tie policies therefore leaves ties alone. -/

namespace Vohra.FiniteBargain
open Exchange Optimal Finset
noncomputable section

variable {S B : Type} [Fintype S] [Fintype B] [LinearOrder S] [LinearOrder B]
  (F : Law S) (G : Law B) (c : S → ℝ) (v : B → ℝ)

/-- The greatest expected revenue compatible with efficient trade under the hypotheses below. -/
def efficientRevenue := net F G c v (strictTrade c v)

variable {c v} {x p q : Sheet S B}

/-- For positive masses on a finite ordered support, a nondecreasing private value bounds its virtual value from above. -/
theorem virtual_le {u : S → ℝ} (hu : Monotone u) (s : S) :
    virtual F.mass u s ≤ u s :=
  sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr (hu (le_next s)))
    (sum_nonneg fun t _ => (F.pos t).le)) (F.pos s).le)

/-- Under independent full-support finite types in strict cost and value order, trading on every strict gain gives virtual surplus at most that of trading only on strict gains. -/
theorem net_le_strict (hc : StrictAnti c) (hv : StrictMono v) (hx : Probability x)
    (sell : ∀ s b, c s < v b → x s b = 1) :
    net F G c v x ≤ efficientRevenue F G c v := by
  rw [efficientRevenue,net_eq,net_eq]
  apply F.jointMean_mono
  intro s b
  by_cases h : c s < v b
  · rw [sell s b h,strictTrade,ite_eq_left h]
  rw [strictTrade,ite_eq_right h,mul_zero]
  have hs : virtual F.mass (-c) s ≤ -c s := virtual_le F hc.neg.monotone s
  have hb := virtual_le G hv.monotone b
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hx s b).1

/-- Under independent full-support finite types in strict cost and value order, every efficient Bayesian truthful interim-voluntary rule has expected broker revenue bounded by the virtual surplus of strict trade. -/
theorem efficient_bound (hc : StrictAnti c) (hv : StrictMono v) (hx : Efficient c v x)
    (h : Bayesian F G c v x x p q) (hi : Participation F G c v x x p q) :
    revenue F G p q ≤ efficientRevenue F G c v :=
  (broker_bound F G h hi).trans (net_le_strict F G hc hv hx.feasible hx.sell)

/-- Under independent finite types in strict cost and value order, the virtual surplus of strict trade is the greatest expected revenue among efficient Bayesian truthful interim-voluntary rules, even allowing randomized ties. -/
theorem efficient_maximum (hc : StrictAnti c) (hv : StrictMono v) :
    IsGreatest {r : ℝ | ∃ x p q, Efficient c v x ∧ Bayesian F G c v x x p q ∧
      Participation F G c v x x p q ∧ r = revenue F G p q} (efficientRevenue F G c v) := by
  have hx := strict_efficient c v
  obtain ⟨h,hi,e⟩ := efficient_prices F G hc hv hx
  refine ⟨⟨_,_,_,hx,h.bayesian F G,hi.participation F G,e.symm⟩,?_⟩
  rintro _ ⟨_,_,_,hy,ht,hv',rfl⟩
  exact efficient_bound F G hc hv hy ht hv'

/-- Under independent finite types in strict cost and value order, some efficient Bayesian truthful interim-voluntary rule avoids expected subsidy exactly when the virtual surplus of strict trade is nonnegative. -/
theorem efficient_funding (hc : StrictAnti c) (hv : StrictMono v) :
    (∃ x, Efficient c v x ∧ Funded F G c v x) ↔ 0 ≤ efficientRevenue F G c v := by
  constructor
  · rintro ⟨x,hx,_,p,q,h,hi,hr⟩
    exact hr.trans (efficient_bound F G hc hv hx h hi)
  intro h
  have hx := strict_efficient c v
  exact ⟨_,hx,(efficient_funded_iff F G hc hv hx).mpr h⟩

/-- Under independent finite types in strict cost and value order, some efficient Bayesian truthful interim-voluntary rule balances the budget in every state exactly when the virtual surplus of strict trade is nonnegative. -/
theorem efficient_balance (hc : StrictAnti c) (hv : StrictMono v) :
    (∃ x, Efficient c v x ∧ Balanced F G c v x) ↔ 0 ≤ efficientRevenue F G c v := by
  simp_rw [← funded_iff_balanced F G]
  exact efficient_funding F G hc hv

/-- Page 3 for independent finite types in strict cost and value order with negative efficient revenue, where every Bayesian truthful interim-voluntary rule without expected subsidy sometimes misses a strictly beneficial trade. -/
theorem misses_gain (hc : StrictAnti c) (hv : StrictMono v)
    (loss : efficientRevenue F G c v < 0) (h : Funded F G c v x) :
    ∃ s b, c s < v b ∧ x s b < 1 := by
  obtain ⟨hx,p,q,ht,hi,hr⟩ := h
  by_contra! no
  have sell (s b) (hs : c s < v b) := le_antisymm (hx s b).2 (no s b hs)
  exact loss.not_ge (hr.trans ((broker_bound F G ht hi).trans (net_le_strict F G hc hv hx sell)))

end
end Vohra.FiniteBargain
