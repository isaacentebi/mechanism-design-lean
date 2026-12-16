module

public import Vohra.DiscreteCases.TwoBidders

@[expose] public section

/-! Pages 120–121. In this example the lowest type already has positive
virtual value. A second price with reserve equal to the lowest bid still
leaves more rent than the optimal discrete payment rule. -/

namespace Vohra.DiscreteCases
open Finset Function IC Optimal Optimal.Reserve
noncomputable section

def third : Prior Bool Bool where
  mass _ := vector (2/3) (1/3)
  pos _ t := by cases t <;> norm_num [vector]
  total _ := by norm_num [Fintype.sum_bool, vector]

/-- At each profile a winner pays the larger of 1 and the other report. -/
def second : Rule Bool Bool :=
  fun r i => lottery (1/2) r i * max 1 (value (!i) (r (!i)))

/-- At values 1 and 2 with high probability one third the virtual values
are 1/2 and 2. -/
theorem third_scores : scores third value = fun _ => vector (1/2) 2 := by
  funext i t
  cases t <;> norm_num [scores, virtual, value, third, vector, tailMass,
    sum_filter, Fintype.sum_bool, next_low, show ¬true < false by decide]

/-- With two bidders valued 1 or 2, both virtual values are strictly positive
when each independently draws 2 with probability one third. -/
theorem first_eligible (i : Bool) :
    (∀ t, 0 < scores third value i t) ∧ value i false = 1 ∧ ∀ t, value i false ≤ value i t := by
  rw [third_scores]
  exact ⟨by intro t; cases t <;> norm_num [vector], rfl,
    by intro t; cases t <;> norm_num [value]⟩

theorem second_rule :
    second = rule (fun t u => if t then 1 else vector (1/2) 0 u) := by
  funext r i
  cases h : r i <;> cases k : r (!i) <;>
    norm_num [second, lottery, rule, value, vector, h, k]

/-- For two risk-neutral bidders with private values 1 or 2 and payoffs equal to value minus
payment, selling one object to the highest report with equal tie chances at the second price with
reserve 1 makes honesty and participation at zero optimal at every profile. -/
theorem second_valid :
    Feasible (lottery (1/2)) ∧ Dominant value (lottery (1/2)) second ∧
      ExPostIR value (lottery (1/2)) second := by
  rw [second_rule]
  refine ⟨feasible (by norm_num) le_rfl, ?_, ?_⟩
  · intro i r t s
    cases t <;> cases s <;> cases h : r (!i) <;>
      norm_num [table, linear, lottery, offers_rule, value, vector, h]
  · intro i r t
    cases t <;> cases h : r (!i) <;>
      norm_num [table, linear, lottery, offers_rule, value, vector, h]

/-- For values 1 and 2, each bidder wins half of either tie and all of a sole
high report, where the second price is 1 and the envelope charge is 3/2. -/
theorem profile_table (r : Bool → Bool) (i : Bool) :
    (lottery (1/2) r i, second r i, bill (1/2) r i) =
      if r i then (if r (!i) then (1/2, 1, 1) else (1, 1, 3/2))
      else (if r (!i) then (0, 0, 0) else (1/2, 1/2, 1/2)) := by
  rw [second_rule]
  cases h : r i <;> cases k : r (!i) <;> norm_num [lottery, bill, rule, vector, h, k]

/-- With two independent values 1 or 2 and high probability one third, the
interim winning chances are 1/3 and 5/6 and only high types pay more under
the envelope, which raises their interim charge from 1 to 4/3. -/
theorem third_interim (i : Bool) :
    third.interim (lottery (1/2)) i = vector (1/3) (5/6) ∧
    third.interim second i = vector (1/3) 1 ∧
    third.interim (bill (1/2)) i = vector (1/3) (4/3) := by
  rw [second_rule]
  refine ⟨?_, ?_, ?_⟩ <;> funext t <;> cases t <;>
    norm_num [lottery, bill, interim_rule, third, vector]

/-- When two risk-neutral bidders independently value one object at 1 or 2 with probability 1/3 of 2
and receive value minus payment, awarding it to the highest report with equal tie chances earns 10/9
at the second price with reserve 1 and 4/3 with discrete envelope charges, the maximum among
Bayesian truthful lotteries with unrestricted charges and interim participation at zero. -/
theorem second_price_gap :
    OptimalAuction third value (lottery (1/2)) (bill (1/2)) ∧
    third.expected second = 10/9 ∧ third.expected (bill (1/2)) = 4/3 ∧
    third.expected second < third.expected (bill (1/2)) ∧
    ¬OptimalAuction third value (lottery (1/2)) second := by
  have best := optimal_full third_scores (by norm_num) (by norm_num)
  have old : third.expected second = 10/9 := by
    simp only [Prior.expected_eq, fun i => (third_interim i).2.1]
    norm_num [Fintype.sum_bool, third, vector]
  have new : third.expected (bill (1/2)) = 4/3 := by
    simp only [Prior.expected_eq, fun i => (third_interim i).2.2]
    norm_num [Fintype.sum_bool, third, vector]
  have gap : third.expected second < third.expected (bill (1/2)) := by norm_num [old, new]
  exact ⟨best, old, new, gap, fun h =>
    gap.not_ge (h.2.2.2.2.2 _ _ best.1 best.2.2.2.1 best.2.2.2.2.1)⟩

/-- A deterministic reserve drops bids below the threshold and a winning
bidder pays the larger of that threshold and the rival's bid. -/
def reserved (c : ℝ) : Rule Bool Bool :=
  rule fun t u => if c ≤ value false t then
    (if t then vector 1 (1/2) u else vector (1/2) 0 u) * max c (value false u)
    else 0

/-- For two bidders reporting 1 or 2 and any reserve, each bidder pays zero below reserve and
otherwise pays the winning probability with fair ties multiplied by the larger of the reserve and
the rival’s bid. -/
theorem reserved_profile (c : ℝ) (r : Bool → Bool) (i : Bool) :
    reserved c r i = if c ≤ value i (r i) then
      lottery (1/2) r i * max c (value (!i) (r (!i))) else 0 := rfl

/-- For two bidders reporting 1 or 2, the reserve payment rule at reserve 1 equals the second-price
charge with equally split ties at every profile. -/
theorem reserved_one : reserved 1 = second := by
  rw [second_rule]
  funext r i
  cases h : r i <;> cases k : r (!i) <;>
    norm_num [reserved, rule, value, vector, h, k]

/-- With two independent values 1 or 2 and high probability one third, a
second price with a fixed reserve earns 10/9 up to reserve 1, (2+4c)/9
for reserves c above 1 through 2, and zero above 2. -/
theorem reserved_revenue (c : ℝ) :
    third.expected (reserved c) =
      if c ≤ 1 then 10/9 else if c ≤ 2 then (2+4*c)/9 else 0 := by
  simp only [Prior.expected_eq, reserved, interim_rule]
  by_cases lo : c ≤ 1
  · have hi : c ≤ 2 := by linarith
    norm_num [Fintype.sum_bool, third, vector, value, lo, hi, max_eq_right lo, max_eq_right hi]
  have lt := lt_of_not_ge lo
  by_cases hi : c ≤ 2
  · norm_num [Fintype.sum_bool, third, vector, value, lo, hi, max_eq_left lt.le, max_eq_right hi]
    ring
  norm_num [Fintype.sum_bool, third, vector, value, lo, hi]

/-- When two bidders independently value one object at 1 or 2 with probability 1/3 of 2, no fixed
reserve in a second-price auction with fair ties earns more than the 10/9 earned at reserve 1, below
the 4/3 from discrete envelope charges for the highest-report lottery. -/
theorem every_reserve_loses (c : ℝ) :
    third.expected (reserved c) ≤ third.expected second ∧
    third.expected (reserved c) < third.expected (bill (1/2)) := by
  have bound : third.expected (reserved c) ≤ third.expected second := by
    rw [reserved_revenue, second_price_gap.2.1]
    split_ifs <;> linarith
  exact ⟨bound, bound.trans_lt second_price_gap.2.2.2.1⟩

end
end Vohra.DiscreteCases
