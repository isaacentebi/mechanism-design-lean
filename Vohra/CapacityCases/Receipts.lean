module

public import Vohra.CapacityCases.Sales

@[expose] public section

/-! Exact interim quantities and revenues for both one unit and two units.
The second market keeps every possible capacity within total supply. -/

namespace Vohra.CapacityCases
open Capacity Finset Function
open Optimal (Prior Rule offers)
noncomputable section

def bound (Q c : ℝ) (i : Bool) := ∑ t, f t * w t * F.interim (sale Q c) i t
def receipts (Q c : ℝ) := F.expected (charges (sale Q c))

theorem interim (Q c : ℝ) (i : Bool) (t : T) :
    F.interim (sale Q c) i t = ∑ s, f s * quantity Q c t s := by
  have h (r : Bool → T) : offers (sale Q c) i r t = quantity Q c t (r (!i)) := by
    simp [offers, sale_eq]
  simp only [Prior.interim, h]
  rw [← F.resample (!i) (fun r => quantity Q c t (r (!i)))]
  simp only [update_self, ← sum_mul, F.prob_sum, one_mul]
  rfl

/-- With one unit and independent draws from the four-type law, the
interim quantities at admitted reports are 1/16, 5/16, 5/8 and 7/8. -/
theorem one_interim (c : ℝ) (i : Bool) :
    F.interim (sale 1 c) i = four (if c ≤ -6 then 1/16 else 0)
      (if c ≤ -2/3 then 5/16 else 0) (if c ≤ -1/2 then 5/8 else 0)
      (if c ≤ 1/2 then 7/8 else 0) := by
  funext ⟨v,j⟩
  rw [interim, sum4]
  fin_cases v <;> fin_cases j <;>
    norm_num [quantity, printed_table, level, f, four] <;> split_ifs <;> norm_num

/-- With two units and independent draws from the four-type law, the
interim quantities at admitted reports are 3/8, 7/8, 3/4 and 7/4. -/
theorem two_interim (c : ℝ) (i : Bool) :
    F.interim (sale 2 c) i = four (if c ≤ -6 then 3/8 else 0)
      (if c ≤ -2/3 then 7/8 else 0) (if c ≤ -1/2 then 3/4 else 0)
      (if c ≤ 1/2 then 7/4 else 0) := by
  funext ⟨v,j⟩
  rw [interim, sum4]
  fin_cases v <;> fin_cases j <;>
    norm_num [quantity, printed_table, level, f, four] <;> split_ifs <;> norm_num

theorem revenue {Q : ℝ} (hq : 0 ≤ Q) (c : ℝ) :
    receipts Q c = 2 * ∑ t, f t * score f t * F.interim (sale Q c) false t := by
  have law : Border.Common F f := fun _ => rfl
  have pos : ∀ t, 0 < f t := F.pos false
  rw [receipts, expected_common law (valid hq c).2.1 false,
    interim_charges, revenue_identity pos]
  simp

/-- At the optimal cutoff for the four-type law, the normalized charges
give each bidder these interim payments for one and two units of supply. -/
theorem optimal_payments (i : Bool) :
    F.interim (charges (sale 1 (-1))) i = four 0 (5/16) (5/4) (23/16) ∧
    F.interim (charges (sale 2 (-1))) i = four 0 (7/8) (3/2) (21/8) := by
  rw [interim_charges, interim_charges, one_interim, two_interim]
  constructor <;> funext ⟨v,j⟩ <;> fin_cases v <;> fin_cases j <;>
    norm_num [tariff_eq, sum_filter, sum2, four, level]

/-- For one divisible unit and two independent bidders whose private (unit value, capacity) pairs
(1, 1), (1, 2), (2, 1) and (2, 2) have probabilities 1/8, 3/8, 1/4 and 1/4, serving the highest
printed scores first with equal shares at ties and discrete envelope charges earns 25/16 when
filling supply, 7/8 when skipping negative scores and 101/64 when skipping scores below −1. -/
theorem one_receipts :
    receipts 1 (-6) = 25/16 ∧ receipts 1 0 = 7/8 ∧ receipts 1 (-1) = 101/64 := by
  simp only [revenue (Q := 1) (by norm_num), conditional_table]
  norm_num [one_interim, sum4, f, four]

/-- For two divisible units and two independent bidders whose private (unit value, capacity) pairs
(1, 1), (1, 2), (2, 1) and (2, 2) have probabilities 1/8, 3/8, 1/4 and 1/4, serving the highest
printed scores first up to capacity with equal shares at ties and discrete envelope charges earns
21/8 when filling supply, 7/4 when skipping negative scores and 87/32 when skipping scores below
−1. -/
theorem two_receipts :
    receipts 2 (-6) = 21/8 ∧ receipts 2 0 = 7/4 ∧ receipts 2 (-1) = 87/32 := by
  simp only [revenue (Q := 2) (by norm_num), conditional_table]
  norm_num [two_interim, sum4, f, four]

/-- With two bidders and the four-type joint law, the printed expression
for one bidder is negative at the optimum for either supply, and positive
but still too small at cutoff zero. -/
theorem printed_amounts (i : Bool) :
    bound 1 (-1) i = -3/64 ∧ bound 2 (-1) i = -3/32 ∧
    bound 1 0 i = 7/64 ∧ bound 2 0 i = 7/32 := by
  norm_num [bound, one_interim, two_interim, printed_table, sum4, f, four]

theorem per_bidder {Q : ℝ} (hq : 0 ≤ Q) (c : ℝ) (i : Bool) :
    ∑ t, f t * F.interim (charges (sale Q c)) i t = receipts Q c / 2 := by
  rw [receipts, expected_common (f := f) (fun _ => rfl) (valid hq c).2.1 i]
  simp

end
end Vohra.CapacityCases
