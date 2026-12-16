module

public import Vohra.Bargain.Market

@[expose] public section

/-! Efficient trade, prices adjusted for the two outside options.
Only expected transfers conditional on reports matter. -/

namespace Vohra.Bargain
open MeasureTheory Set Vohra.Continuous
noncomputable section

def payment (a : ℝ) (x : Rule) : Rule := fun r => max a r.2 * x r
def receipt (d : ℝ) (x : Rule) : Rule := fun r => min d r.1 * x r

variable {a b c d : ℝ} {x : Rule} {v s t : ℝ}

/-- Every efficient trade lottery gives a buyer the positive part of
value less the larger of seller cost and the lowest buyer value when
the buyer pays that threshold on trade. -/
theorem Efficient.buyer_rent (hx : Efficient a b c d x) (hv : v ∈ Icc a b) (hs : s ∈ Icc c d) :
    v * x (v,s) - payment a x (v,s) = max 0 (v - max a s) := by
  change v * x (v,s) - max a s * x (v,s) = _
  rw [← sub_mul]
  rcases lt_trichotomy s v with h | h | h
  · rw [hx.trade (v,s) ⟨hv,hs⟩ h,mul_one,max_eq_right (sub_nonneg.mpr (max_le hv.1 h.le))]
  · rw [h, max_eq_right hv.1, sub_self, zero_mul,max_self]
  rw [hx.keep (v,s) ⟨hv,hs⟩ h,mul_zero,
    max_eq_left (sub_nonpos.mpr (h.le.trans (le_max_right _ _)))]

/-- Every efficient trade lottery gives a seller the positive part of
the smaller of the buyer's value and the highest seller cost less the
true cost when the seller receives that threshold on trade. -/
theorem Efficient.seller_rent (hx : Efficient a b c d x) (hv : v ∈ Icc a b) (hs : s ∈ Icc c d) :
    receipt d x (v,s) - s * x (v,s) = max 0 (min d v - s) := by
  change min d v * x (v,s) - s * x (v,s) = _
  rw [← sub_mul]
  rcases lt_trichotomy s v with h | h | h
  · rw [hx.trade (v,s) ⟨hv,hs⟩ h,mul_one,max_eq_right (sub_nonneg.mpr (le_min hs.2 h.le))]
  · rw [← h, min_eq_right hs.2, sub_self, zero_mul,max_self]
  rw [hx.keep (v,s) ⟨hv,hs⟩ h,mul_zero,
    max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans h.le))]

private theorem fractional (u : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    u * y ≤ max 0 u := by
  rcases le_total u 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hy.1).trans (le_max_left _ _)
  exact (mul_le_of_le_one_right h hy.2).trans (le_max_right _ _)

/-- With quasilinear payoffs, truthful reporting is weakly dominant
for the buyer under the efficient rule's threshold charge, ties included. -/
theorem Efficient.buyer_truth (hx : Efficient a b c d x) (hv : v ∈ Icc a b) (hs : s ∈ Icc c d)
    (ht : t ∈ Icc a b) :
    v * x (t,s) - payment a x (t,s) ≤ v * x (v,s) - payment a x (v,s) := by
  rw [hx.buyer_rent hv hs,payment,← sub_mul]
  exact fractional _ (hx.prob _ ⟨ht,hs⟩)

/-- With quasilinear payoffs, truthful reporting is weakly dominant
for the seller under the efficient rule's threshold receipt, ties included. -/
theorem Efficient.seller_truth (hx : Efficient a b c d x) (hv : v ∈ Icc a b) (hs : s ∈ Icc c d)
    (ht : t ∈ Icc c d) :
    receipt d x (v,t) - s * x (v,t) ≤ receipt d x (v,s) - s * x (v,s) := by
  rw [hx.seller_rent hv hs, receipt, ← sub_mul]
  exact fractional _ (hx.prob _ ⟨hv,ht⟩)

end
end Vohra.Bargain
