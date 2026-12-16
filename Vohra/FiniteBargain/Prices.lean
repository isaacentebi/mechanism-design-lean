module

public import Vohra.FiniteBargain.Threshold

@[expose] public section

/-! Explicit bilateral transfers on the five small grids. The price is
in half units so that all finite payoff comparisons use integers. The
rules are used only for the sizes covered by the proofs below. -/

namespace Vohra.FiniteBargain.Grid
open Exchange Optimal Finset
noncomputable section

variable (m : ℕ)

/-- At most three types use a posted price, while four and five use a trade price depending on both reports. -/
def twicePrice (s b : Fin m) : ℤ :=
  if s.rev < b then
    if m = 5 then
      if s.val = 4 ∧ b.val ≤ 2 then 4 else if b.val = 4 ∧ s.val ≤ 2 then 8 else 6
    else if m = 4 then
      if b.val = 1 then 4 else if s.val = 1 then 6 else 5
    else (m : ℤ) + 1
  else 0

def payment (s b : Fin m) : ℝ := (twicePrice m s b : ℝ) / 2

/-- These direct bilateral transfers are zero whenever the strict trade decision is no sale. -/
theorem payment_no_sale (s b : Fin m) (h : strict m s b = 0) : payment m s b = 0 := by
  rw [strict_eq] at h
  by_cases e : s.rev < b
  · simp [e] at h
  simp [payment,twicePrice,e]

namespace Test

def units (s b : Fin m) : ℤ := if s.rev < b then 2 else 0
def seller (s t b : Fin m) := twicePrice m t b - ((m : ℤ) - s.val) * units m t b
def buyer (b t s : Fin m) := ((b.val : ℤ) + 1) * units m s t - twicePrice m s t

theorem units_eq (s b : Fin m) : (units m s b : ℝ) = 2 * strict m s b := by
  rw [units,strict_eq]
  split <;> norm_num

theorem seller_eq (s t b : Fin m) :
    (seller m s t b : ℝ) / 2 = -cost m s * strict m t b - (-payment m) t b := by
  simp only [seller,Int.cast_sub,Int.cast_mul,Int.cast_natCast,units_eq,cost,Pi.neg_apply,payment]
  ring

theorem buyer_eq (b t s : Fin m) :
    (buyer m b t s : ℝ) / 2 = value m b * strict m s t - payment m s t := by
  simp only [buyer,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,units_eq,
    value,payment]
  ring

theorem participation (lo : 1 ≤ m) (hi : m ≤ 5) :
    ∀ s b : Fin m, 0 ≤ seller m s s b ∧ 0 ≤ buyer m b b s := by
  obtain rfl|rfl|rfl|rfl|rfl : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  all_goals decide +kernel

theorem unilateral (lo : 1 ≤ m) (hi : m ≤ 3) :
    ∀ s b t : Fin m, seller m s t b ≤ seller m s s b ∧ buyer m b t s ≤ buyer m b b s := by
  obtain rfl|rfl|rfl : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  all_goals decide +kernel

theorem interim (lo : 1 ≤ m) (hi : m ≤ 5) :
    ∀ i j : Fin m, (∑ b, seller m i j b) ≤ (∑ b, seller m i i b) ∧
                   (∑ s, buyer m i j s) ≤ (∑ s, buyer m i i s) := by
  obtain rfl|rfl|rfl|rfl|rfl : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  all_goals decide +kernel

end Test

variable [NeZero m]

/-- For at most five uniform-grid types on each side, the displayed strict-trade prices make participation voluntary for each party at every profile. -/
theorem payment_voluntary (h : m ≤ 5) :
    Voluntary (cost m) (value m) (strict m) (strict m) (-payment m) (payment m) := by
  have safe := Test.participation m (Nat.pos_of_ne_zero (NeZero.ne m)) h
  constructor
  · intro b s
    change 0 ≤ -cost m s * strict m s b - (-payment m) s b
    rw [← Test.seller_eq]
    exact div_nonneg (by exact_mod_cast (safe s b).1) (by norm_num)
  intro s b
  change 0 ≤ value m b * strict m s b - payment m s b
  rw [← Test.buyer_eq]
  exact div_nonneg (by exact_mod_cast (safe s b).2) (by norm_num)

/-- For at most three grid types on each side, the displayed posted price makes strict trade dominant-strategy truthful for each party. -/
theorem payment_dominant (h : m ≤ 3) :
    Truthful (cost m) (value m) (strict m) (strict m) (-payment m) (payment m) := by
  have valid := Test.unilateral m (Nat.pos_of_ne_zero (NeZero.ne m)) h
  constructor
  · intro b s t
    simp only [IC.table,linear,Pi.neg_apply]
    have cmp := div_le_div_of_nonneg_right
      (Int.cast_le (R := ℝ) |>.mpr (valid s b t).1) (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [Test.seller_eq,Pi.neg_apply] using cmp
  intro s b t
  have cmp := div_le_div_of_nonneg_right
    (Int.cast_le (R := ℝ) |>.mpr (valid s b t).2) (by norm_num : (0 : ℝ) ≤ 2)
  rw [Test.buyer_eq,Test.buyer_eq] at cmp
  exact cmp

private theorem mean_le {a b : Fin m → ℤ} (h : ∑ i, a i ≤ ∑ i, b i) :
    (∑ i, (uniform m).mass i * ((a i : ℝ) / 2)) ≤
    (∑ i, (uniform m).mass i * ((b i : ℝ) / 2)) := by
  have le : (∑ i, (a i : ℝ)) ≤ ∑ i, (b i : ℝ) := by exact_mod_cast h
  simp only [uniform,← mul_sum,← sum_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right le (by norm_num))
    (one_div_pos.mpr (size_pos m)).le

/-- For independent uniform costs and values from 1 through m with m at most five, both sides prefer truthful reporting in expectation under the displayed balanced trade prices. -/
theorem payment_bayesian (h : m ≤ 5) :
    Bayesian (uniform m) (uniform m) (cost m) (value m)
      (strict m) (strict m) (-payment m) (payment m) := by
  have valid := Test.interim m (Nat.pos_of_ne_zero (NeZero.ne m)) h
  rw [bayesian_iff]
  constructor
  · intro s t
    have cmp := mean_le m (valid s t).1
    simp only [Test.seller_eq,Pi.neg_apply] at cmp
    convert cmp using 1 <;> apply sum_congr rfl <;> intro i _ <;> simp only [Pi.neg_apply] <;> ring
  intro b t
  have cmp := mean_le m (valid b t).2
  simpa only [Test.buyer_eq] using cmp

end
end Vohra.FiniteBargain.Grid
