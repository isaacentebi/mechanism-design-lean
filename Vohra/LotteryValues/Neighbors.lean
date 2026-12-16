module

public import Vohra.LotteryValues.Quadratic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Pages 116–117. With three genuine types there is a deviation that skips a
neighbor. Here it changes the optimal price for a fixed, implementable rule.
The outside option has zero utility and is separate from the three reports. -/

namespace Vohra.LotteryValues.Neighbors
open IC Optimal TwoAgents Finset
noncomputable section

abbrev T := Fin 3

def mass (_ : T) : ℝ := 1/3

def value (t : T) (q : ℝ) : ℝ := ![q, 2*q, 2*q + q^2] t

-- Each row gives own quantity against the three opponent reports.
def rule : T → T → ℕ := ![![0,0,3], ![1,1,2], ![2,2,2]]

abbrev V := gross value (quantity rule)
abbrev U := interim mass V
def full : T → ℝ := ![1,5/3,4]
def revenue (p : T → ℝ) := ∑ t, mass t * p t

/-- Each of the three types has strictly positive mass under the uniform distribution. -/
theorem positive (t : T) : 0 < mass t := by norm_num [mass]

/-- With three types of mass 1/3 each, the total mass is one. -/
theorem total : ∑ t, mass t = 1 := by norm_num [Fin.sum_univ_three, mass]

/-- On all nonnegative quantities the values q, 2q and 2q + q² vanish at zero, are nondecreasing and have strict increasing differences. -/
theorem assumptions : Assumptions value := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    fin_cases t <;> norm_num [value]
  · intro t x y le
    rcases le.eq_or_lt with rfl | lt
    · exact le_rfl
    have h : x.val < y.val := lt
    fin_cases t <;> norm_num [value] <;> first | exact le | linarith [square_lt lt]
  intro i j ij x y xy
  have h : x.val < y.val := xy
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at ij <;>
    norm_num [value] <;> linarith [square_lt xy]

/-- For two independent uniform three-type agents the anonymous rule uses at most five units and its mean quantities are strictly increasing at 1, 4/3 and 2. -/
theorem quantities :
    FiveUnits rule ∧ mean mass id (quantity rule) = ![1,4/3,2] ∧
    StrictMono (mean mass id (quantity rule)) := by
  have he : mean mass id (quantity rule) = ![1,4/3,2] := by
    funext t
    fin_cases t <;> norm_num [mean, Fin.sum_univ_three, mass, quantity, rule]
  refine ⟨⟨fun _ _ => rfl, by decide⟩, he, ?_⟩
  rw [he]
  intro i j ij
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at ij <;> norm_num

/-- For the specified three quantity lotteries against a uniform rival, the expected gross values
across reports are (1, 4/3, 2) for q, (2, 8/3, 4) for 2q and (5, 14/3, 8) for 2q + q². -/
theorem values : U = ![![1,4/3,2], ![2,8/3,4], ![5,14/3,8]] := by
  funext t r
  fin_cases t <;> fin_cases r <;>
    norm_num [U, V, interim, gross, value, quantity, rule, mass, Fin.sum_univ_three]

private theorem next0 : nextType (0 : T) = 1 := by
  have a := next_le (show (0 : T) < 1 by decide)
  have b := lt_next (show (0 : T) < 1 by decide)
  exact (show ∀ x : T, x ≤ 1 → 0 < x → x = 1 by decide) _ a b

private theorem next1 : nextType (1 : T) = 2 := by
  have a := next_le (show (1 : T) < 2 by decide)
  have b := lt_next (show (1 : T) < 2 by decide)
  exact (show ∀ x : T, x ≤ 2 → 1 < x → x = 2 by decide) _ a b

private theorem next2 : nextType (2 : T) = 2 := by
  have a := le_next (2 : T)
  exact (show ∀ x : T, 2 ≤ x → x = 2 by decide) _ a

/-- For the three quantity lotteries against a uniform rival and values q, 2q and 2q + q², zero rent
at the lowest type and binding downward neighbor constraints give prices 1, 5/3 and 5. -/
theorem neighbor_prices : prices U = ![1,5/3,5] := by
  funext t
  fin_cases t <;> rw [values] <;>
    norm_num [prices, charge, rent, increment, sum_filter, Fin.sum_univ_three,
      Fin.lt_def, next0, next1, next2]

/-- When two agents independently draw values q, 2q or 2q + q² uniformly and maximize expected value
minus payment, giving the three reports (0,0,3), (1,1,2) and (2,2,2) units against ascending rival
reports makes prices 1, 5/3 and 5 pass both neighbor checks and interim participation at zero, yet
the highest type gains 1 by claiming the lowest. -/
theorem neighbors_insufficient :
    FiveUnits rule ∧ Assumptions value ∧ StrictMono (mean mass id (quantity rule)) ∧
    Adjacent U (prices U) ∧ IR U (prices U) ∧ (∀ t, 0 ≤ prices U t) ∧
    gain U (prices U) 2 0 = 1 ∧ ¬ Honest U (prices U) := by
  refine ⟨quantities.1, assumptions, quantities.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [neighbor_prices, values]
    intro t
    fin_cases t <;> norm_num [next0, next1, next2]
  · rw [neighbor_prices, values]
    intro t
    fin_cases t <;> norm_num
  · rw [neighbor_prices]
    intro t
    fin_cases t <;> norm_num
  · rw [neighbor_prices, values]
    norm_num [gain]
  rw [neighbor_prices, values]
  intro h
  have k := h 2 0
  norm_num at k

/-- For two agents with independent uniform values q, 2q and 2q + q² receiving (0,0,3), (1,1,2) and
(2,2,2) units respectively against ascending rival reports, prices 1, 5/3 and 5 earn the maximum
23/9 per agent among unrestricted expected prices satisfying both neighbor checks and participation
at zero for expected value minus price. -/
theorem neighbor_optimum :
    revenue (prices U) = 23/9 ∧ ∀ p, Adjacent U p → IR U p → revenue p ≤ revenue (prices U) := by
  constructor
  · rw [neighbor_prices]
    norm_num [revenue, mass, Fin.sum_univ_three]
  intro p hp hr
  have upper := downward_upper (fun s => (hp s).1) (fun t _ => sub_nonneg.mp (hr t))
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (upper t) (positive t).le

/-- Under full truthfulness and zero outside utility, the lowest type's participation and the two higher types' deviations to the lowest bound every expected charge for this rule. -/
theorem full_upper {p : T → ℝ} (hp : Honest U p) (hr : IR U p) (t : T) :
    p t ≤ full t := by
  rw [values] at hp hr
  have a := hr 0
  have b := hp 1 0
  have c := hp 2 0
  norm_num at a b c
  fin_cases t <;> norm_num [full] <;> linarith

/-- For two agents with independent uniform values q, 2q and 2q + q² receiving (0,0,3), (1,1,2) and
(2,2,2) units against ascending rival reports, the Bayesian truthful optimum with unrestricted
contingent charges and interim participation at zero earns 20/9 per agent at unique expected prices
1, 5/3 and 4, where the highest type loses 1 in expected value minus price by reporting the middle. -/
theorem full_optimum :
    Bayesian mass V (fun t _ => full t) ∧ IR U full ∧ revenue full = 20/9 ∧
    gain U full 2 1 = -1 ∧
    ∀ P, Bayesian mass V P → IR U (expectedPay mass P) →
      revenue (expectedPay mass P) ≤ revenue full ∧
      (revenue (expectedPay mass P) = revenue full ↔ expectedPay mass P = full) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bayesian_interim, expected_fixed total]
    change Honest U full
    rw [values]
    intro t r
    fin_cases t <;> fin_cases r <;> norm_num [full]
  · rw [values]
    intro t
    fin_cases t <;> norm_num [full]
  · norm_num [revenue, mass, full, Fin.sum_univ_three]
  · rw [values]
    norm_num [gain, full]
  intro P hp hr
  have upper := full_upper ((bayesian_interim _ _ _).mp hp) hr
  have le (t : T) (_ : t ∈ univ) :=
    mul_le_mul_of_nonneg_left (upper t) (positive t).le
  refine ⟨sum_le_sum le, ?_, fun h => by rw [h]⟩
  intro eq
  funext t
  apply le_antisymm (upper t)
  by_contra! h
  exact eq.not_lt (sum_lt_sum le ⟨t, mem_univ _, mul_lt_mul_of_pos_left h (positive t)⟩)

end
end Vohra.LotteryValues.Neighbors
