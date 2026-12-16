module

public import Vohra.Exchange.Optimal

@[expose] public section

/-! Interpretation of the correction and the transfers in section 6.4.1.
Changing the seller variable to retention also changes the outside option.
All charges are measured relative to keeping the initial endowment. -/

namespace Vohra.Exchange
open Finset Optimal
noncomputable section

variable {S B : Type}

/-- With one good and possible disposal, the book's sum bound becomes correct when its first probability measures retention, and valuing retention at cost requires subtracting the value of the initial endowment. -/
theorem retention (x y : Sheet S B) (c : S → ℝ) (p : Sheet S B) :
    (Possible x y ↔ Printed (fun s b => 1 - x s b) y) ∧
    ∀ s b, -c s * x s b - p s b = c s * (1 - x s b) - p s b - c s := by
  refine ⟨⟨fun h => ?_, fun h s b => ?_⟩, fun s b => by ring⟩
  · obtain ⟨hx, hy⟩ := h.bounds
    refine ⟨fun s b => ⟨sub_nonneg.mpr (hx s b).2, sub_le_self _ (hx s b).1⟩, hy, ?_⟩
    exact fun s b => by linarith [(h s b).2.1]
  · exact ⟨(h.2.1 s b).1, by linarith [h.2.2 s b], sub_nonneg.mp (h.1 s b).1⟩

section Single
variable [Fintype S] [LinearOrder S]

/-- With seller reports ordered by decreasing cost and positive masses on a finite support, virtual cost is cost plus the drop to the next cost times the probability of lower costs divided by the current mass. -/
theorem virtual_cost (F : Law S) (c : S → ℝ) (s : S) :
    -virtual F.mass (-c) s =
      c s + (c s - c (nextType s)) * (∑ t with s < t, F.mass t) / F.mass s := by
  simp only [virtual, tailMass, Pi.neg_apply]
  ring

/-- On a finite seller support ordered by decreasing cost, the envelope receipt equals cost times trade probability plus each earlier cost drop times that earlier report's probability. -/
theorem seller_receipt (c : S → ℝ) (x : Sheet S B) (s : S) (b : B) :
    -sellerCharge c x s b =
      c s * x s b + ∑ t with t < s, (c t - c (nextType t)) * x t b := by
  rw [sellerCharge, price_eq]
  simp only [Pi.neg_apply, neg_sub_neg]
  ring

private theorem threshold_price {v z : S → ℝ} (hv : StrictMono v) (hz : Monotone z)
    (binary : ∀ t, z t = 0 ∨ z t = 1) {i : S} (hi : z i = 1) :
    ∃ j, (∀ t, z t = 1 ↔ j ≤ t) ∧ price v z i = v j := by
  let k := univ.filter (fun t => z t = 1)
  have mem (t : S) : t ∈ k ↔ z t = 1 := by simp [k]
  obtain ⟨j, hj, least⟩ := exists_min_image k id ⟨i, (mem i).mpr hi⟩
  have e := (mem j).mp hj
  have iff' (t : S) : z t = 1 ↔ j ≤ t := by
    refine ⟨fun h => least t ((mem t).mpr h), fun h => ?_⟩
    rcases binary t with a | a
    · linarith [hz h]
    · exact a
  refine ⟨j, iff', ?_⟩
  have eq := IC.taxation (price_IC hv hz) (hi.trans e.symm)
  rw [eq, price_eq, e, mul_one, sum_eq_zero, sub_zero]
  intro t ht
  have zero := (binary t).resolve_right (fun h => (mem_filter.mp ht).2.not_ge ((iff' t).mp h))
  rw [zero, mul_zero]

end Single

variable [Fintype S] [Fintype B] [LinearOrder S] [LinearOrder B]
  {c u : S → ℝ} {v w : B → ℝ}

/-- For one seller and one buyer with finite private types ordered by strictly decreasing cost and
strictly increasing value and nondecreasing signed scores, if one object trades exactly when the
scores sum to at least zero, the discrete envelope prices on each trade pay the seller the highest
cost and charge the buyer the lowest value that would still lead to trade with the other report
fixed. -/
theorem critical_prices (hc : StrictAnti c) (hv : StrictMono v) (hu : Monotone u) (hw : Monotone w)
    {s : S} {b : B} (h : trade u w s b = 1) :
    (∃ i, (∀ t, trade u w t b = 1 ↔ i ≤ t) ∧ -sellerCharge c (trade u w) s b = c i) ∧
    (∃ j, (∀ t, trade u w s t = 1 ↔ j ≤ t) ∧ buyerCharge v (trade u w) s b = v j) := by
  have hm := trade_increasing hu hw
  have binary (i : S) (j : B) : trade u w i j = 0 ∨ trade u w i j = 1 := by
    unfold trade
    split <;> simp
  obtain ⟨i, k, e⟩ := threshold_price hc.neg (hm.1 b) (fun t => binary t b) h
  refine ⟨⟨i, k, ?_⟩, threshold_price hv (hm.2 s) (binary s) h⟩
  exact (congrArg Neg.neg e).trans (neg_neg _)

end
end Vohra.Exchange
