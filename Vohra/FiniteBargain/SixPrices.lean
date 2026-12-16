module

public import Vohra.FiniteBargain.Sharp

@[expose] public section

/-! A direct implementation of the six-type optimum with a payment only
when trade occurs. At a unit gain, two of three equally likely tickets
trade. At larger gains every ticket trades. The matrix below stores
three times the mean transfer, in cost and value coordinates. -/

namespace Vohra.FiniteBargain.Grid.Six
open Exchange Optimal Finset
noncomputable section

def ticks (s b : Fin 6) : ℤ :=
  match 6 - s.val, b.val + 1 with
  | 1, 2 => 4
  | 1, 3 | 1, 4 => 8
  | 1, 5 | 1, 6 => 10
  | 2, 3 => 5
  | 2, 4 | 2, 5 => 10
  | 2, 6 => 12
  | 3, 4 => 7
  | 3, 5 => 11
  | 3, 6 => 13
  | 4, 5 => 9
  | 4, 6 => 13
  | 5, 6 => 10
  | _, _ => 0

def charge (s b : Fin 6) : ℝ := (ticks s b : ℝ) / 3

def perSale (s b : Fin 6) : ℝ := charge s b / sale s b

private def tickets (s b : Fin 6) : ℤ :=
  if 6 < s.val + b.val then 3 else if 6 = s.val + b.val then 2 else 0

private def seller (s t b : Fin 6) := ticks t b - (6 - (s.val : ℤ)) * tickets t b
private def buyer (b t s : Fin 6) := ((b.val : ℤ) + 1) * tickets s t - ticks s t

private theorem tickets_eq (s b : Fin 6) : (tickets s b : ℝ) = 3 * sale s b := by
  have large : 6 < s.val + b.val ↔ 1 < gap 6 s b := by
    have e : 6 < s.val + b.val ↔ (6 : ℝ) < (s.val : ℝ) + b.val := by norm_cast
    rw [e]
    norm_num [gap,cost,value]
    constructor <;> intro k <;> linarith
  have unit : 6 = s.val + b.val ↔ 1 = gap 6 s b := by
    have e : 6 = s.val + b.val ↔ (6 : ℝ) = (s.val : ℝ) + b.val := by norm_cast
    rw [e]
    norm_num [gap,cost,value]
    constructor <;> intro k <;> linarith
  simp only [tickets,large,unit,sale,chance]
  by_cases h : 0 < gap 6 s b
  · rcases (unit_gap 6 s b h).eq_or_lt with he|lt
    · rw [← he]; norm_num
    norm_num [lt,h]
  have lt : gap 6 s b < 1 := by linarith
  norm_num [h,lt.not_gt,lt.ne']

private theorem seller_eq (s t b : Fin 6) :
    (seller s t b : ℝ) / 3 = -(-charge) t b - cost 6 s * sale t b := by
  simp only [seller,Int.cast_sub,Int.cast_mul,Int.cast_natCast,tickets_eq,cost,Pi.neg_apply,charge]
  push_cast
  ring

private theorem buyer_eq (b t s : Fin 6) :
    (buyer b t s : ℝ) / 3 = value 6 b * sale s t - charge s t := by
  simp only [buyer,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,tickets_eq,
    value,charge]
  ring

private theorem average {a b : Fin 6 → ℤ} (h : ∑ i, a i ≤ ∑ i, b i) :
    (∑ i, (uniform 6).mass i * ((a i : ℝ) / 3)) ≤
    (∑ i, (uniform 6).mass i * ((b i : ℝ) / 3)) := by
  have le : (∑ i, (a i : ℝ)) ≤ ∑ i, (b i : ℝ) := by exact_mod_cast h
  simp only [uniform,← mul_sum,← sum_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right le (by norm_num))
    (one_div_pos.mpr (size_pos 6)).le

/-- Under independent uniform costs and values from 1 to 6, the explicit prices for the optimal trade lottery make every truthful interim payoff at least every deviation payoff. -/
theorem truthful :
    Bayesian (uniform 6) (uniform 6) (cost 6) (value 6) sale sale (-charge) charge := by
  have check : ∀ i j : Fin 6, (∑ b, seller i j b) ≤ (∑ b, seller i i b) ∧
      (∑ s, buyer i j s) ≤ (∑ s, buyer i i s) := by decide +kernel
  rw [bayesian_iff]
  constructor
  · intro s t
    simpa only [seller_eq] using average (check s t).1
  intro b t
  simpa only [buyer_eq] using average (check b t).2

/-- The explicit six-type prices for the trade lottery make both parties willing to participate at each realized type pair. -/
theorem voluntary : Voluntary (cost 6) (value 6) sale sale (-charge) charge := by
  have safe : ∀ s b : Fin 6, 0 ≤ seller s s b ∧ 0 ≤ buyer b b s := by decide +kernel
  constructor
  · intro b s
    have cmp : (0 : ℝ) ≤ (seller s s b : ℝ) / 3 :=
      div_nonneg (by exact_mod_cast (safe s b).1) (by norm_num)
    rw [seller_eq] at cmp
    change 0 ≤ -cost 6 s * sale s b - (-charge) s b
    linarith
  intro s b
  change 0 ≤ value 6 b * sale s b - charge s b
  rw [← buyer_eq]
  exact div_nonneg (by exact_mod_cast (safe s b).2) (by norm_num)

/-- At every type pair in the six-type lottery, paying only upon sale realizes the required mean transfer and charges a price between cost and value whenever trade has positive probability. -/
theorem sale_price (s b : Fin 6) :
    sale s b * perSale s b = charge s b ∧
    (0 < sale s b → cost 6 s ≤ perSale s b ∧ perSale s b ≤ value 6 b) := by
  have lo : 0 ≤ -cost 6 s * sale s b - (-charge) s b := voluntary.1 b s
  have hi : 0 ≤ value 6 b * sale s b - charge s b := voluntary.2 s b
  simp only [Pi.neg_apply] at lo
  unfold perSale
  constructor
  · by_cases h : sale s b = 0
    · rw [h] at lo hi ⊢
      linarith
    exact mul_div_cancel₀ _ h
  intro h
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith

end
end Vohra.FiniteBargain.Grid.Six
