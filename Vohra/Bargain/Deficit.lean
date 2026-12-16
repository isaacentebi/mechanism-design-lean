module

public import Vohra.Bargain.Average

@[expose] public section

/-! Page 3. Sharp lower bound on the cash needed to achieve efficiency.
The two endpoint utilities account for every departure from the minimum. -/

namespace Vohra.Bargain
open MeasureTheory Set Vohra.Continuous Vohra.IC
noncomputable section

variable {a b c d : ℝ} {x p z : Rule} {v s : ℝ}

/-- For any efficient rule, the excess of the threshold receipt over
the threshold charge is the length of the profitable price interval
inside [a,d], less any certain gain between separated supports. -/
theorem Efficient.transfer_gap (hx : Efficient a b c d x) {r : ℝ × ℝ}
    (hr : Box a b c d r) :
    receipt d x r - payment a x r = gap a d r - max 0 (a - d) := by
  obtain ⟨v,s⟩ := r
  have ha : a ≤ v := hr.1.1
  have hd : s ≤ d := hr.2.2
  change min d v * x (v,s) - max a s * x (v,s) =
    max 0 (min d v - max a s) - max 0 (a - d)
  rw [← sub_mul]
  rcases le_or_gt a d with had|had
  · rw [max_eq_left (sub_nonpos.mpr had),sub_zero]
    rcases lt_trichotomy s v with h|h|h
    · have hle : max a s ≤ min d v := max_le (le_min had ha) (le_min hd h.le)
      rw [hx.trade _ hr h, mul_one, max_eq_right (sub_nonneg.mpr hle)]
    · rw [h] at hd ⊢
      rw [min_eq_right hd,max_eq_right ha,sub_self,zero_mul,max_self]
    have hle : min d v ≤ max a s := (min_le_right _ _).trans (h.le.trans (le_max_right _ _))
    rw [hx.keep _ hr h, mul_zero, max_eq_left (sub_nonpos.mpr hle)]
  have lt : s < v := hd.trans_lt (had.trans_le ha)
  rw [hx.trade _ hr lt,mul_one,min_eq_left (had.le.trans ha),max_eq_left (hd.trans had.le),
    max_eq_left (sub_nonpos.mpr had.le),max_eq_right (sub_nonneg.mpr had.le)]
  ring

variable (B : Law a b) (S : Law c d)

def minimumDeficit : ℝ :=
  (∫ r, gap a d r ∂(B.μ.prod S.μ)) - max 0 (a - d)

def bottomRent (a : ℝ) (x p : Rule) : ℝ := a * buy S x a - buy S p a
def topRent (d : ℝ) (x z : Rule) : ℝ := sell B z d - d * sell B x d

/-- The expected threshold deficit is independent of efficient tie
choices for independent interval types with densities. -/
theorem Efficient.threshold_deficit (hx : Efficient a b c d x) :
    deficit B S (payment a x) (receipt d x) = minimumDeficit B S := by
  unfold minimumDeficit deficit
  have he : (∫ r, gap a d r - max 0 (a - d) ∂(B.μ.prod S.μ)) =
      (∫ r, gap a d r ∂(B.μ.prod S.μ)) - max 0 (a - d) := by
    rw [integral_sub (gap_integrable B S) (integrable_const _)]
    simp
  exact (integral_congr_ae ((ae_box B S).mono fun _ hr => hx.transfer_gap hr)).trans he

/-- For efficient Bayesian truthful bilateral trade on independent
intervals the buyer's interim charge is its threshold charge less one
constant, the buyer's expected gain at the lowest value. -/
theorem Voluntary.buyer_formula (h : Voluntary B S x p z) (hx : Efficient a b c d x)
    (hv : v ∈ Icc a b) :
    buy S p v = buy S (payment a x) v - bottomRent S a x p := by
  have he := interval_unique ordConnected_Icc h.buyer (hx.voluntary B S).buyer
    (left_mem_Icc.mpr B.le) hv
  unfold bottomRent
  linarith [(hx.normalized B S).1]

/-- For efficient Bayesian truthful bilateral trade on independent
intervals the seller's interim receipt is its threshold receipt plus
one constant, the seller's expected gain at the highest cost. -/
theorem Voluntary.seller_formula (h : Voluntary B S x p z) (hx : Efficient a b c d x)
    (hs : s ∈ Icc c d) :
    sell B z s = sell B (receipt d x) s + topRent B d x z := by
  have he := interval_unique ordConnected_Icc h.seller (hx.voluntary B S).seller
    (right_mem_Icc.mpr S.le) hs
  unfold topRent
  linarith [(hx.normalized B S).2]

end
end Vohra.Bargain
