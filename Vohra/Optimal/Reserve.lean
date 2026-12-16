module

public import Vohra.Optimal.Auction

@[expose] public section

/-! A diagnostic for pp. 120–121, not an additional example attributed to the
book. Two bidders, values 1 and 2, each independently high with probability 3/4.
Only a high type receives anything. In a tie each wins with probability 1/2. -/

namespace Vohra.Optimal.Reserve
open IC Function
noncomputable section

def law : Prior Bool Bool where
  mass _ t := if t then 3/4 else 1/4
  pos _ t := by cases t <;> norm_num
  total _ := by norm_num [Fintype.sum_bool]

def value (_ : Bool) (t : Bool) : ℝ := if t then 2 else 1

def allocation : Rule Bool Bool := fun r i =>
  if r i then (if r (!i) then 1/2 else 1) else 0

/-- Expected charge conditional on both reports. In a high tie a winner pays
two, so each bidder's conditional expected charge is one. -/
def payment (reserve : ℝ) : Rule Bool Bool := fun r i =>
  if r i then (if r (!i) then 1 else reserve) else 0

private def profile (z : Bool × Bool) (i : Bool) : Bool := if i then z.1 else z.2

private def pairEquiv : (Bool × Bool) ≃ (Bool → Bool) where
  toFun := profile
  invFun r := (r true, r false)
  left_inv z := rfl
  right_inv r := by funext i; cases i <;> rfl

private theorem four (f : (Bool → Bool) → ℝ) :
    ∑ r, f r = f (profile (true,true)) + f (profile (true,false)) +
      (f (profile (false,true)) + f (profile (false,false))) := by
  rw [← Fintype.sum_equiv pairEquiv (fun z => f (profile z)) f (by intro; rfl)]
  simp [Fintype.sum_prod_type]

theorem revenue (r : ℝ) : law.expected (payment r) = 9/8 + (3/8) * r := by
  rw [Prior.expected, four]
  norm_num [payment, profile, law, Prior.prob, Fintype.sum_bool, Fintype.prod_bool]
  ring

theorem allocation_feasible : Feasible allocation := by
  constructor
  · intro r i
    unfold allocation
    split_ifs <;> norm_num
  intro r
  rw [Fintype.sum_bool]
  cases h : r true <;> cases k : r false <;> norm_num [allocation,h,k]

theorem truthful : Dominant value allocation (payment 2) := by
  intro i r t s
  cases i <;> cases t <;> cases s <;>
    norm_num [IC.table, linear, offers, payment, value, allocation, update] <;>
    split_ifs <;> norm_num

theorem voluntary : ExPostIR value allocation (payment 2) := by
  intro i r t
  cases i <;> cases t <;>
    norm_num [IC.table, linear, offers, payment, value, allocation, update]

theorem interim_high (i : Bool) :
    law.interim allocation i true = 5/8 ∧ law.interim (payment 2) i true = 5/4 := by
  cases i <;> norm_num [Prior.interim, four, offers, profile, payment, allocation, law,
    Prior.prob, Fintype.prod_bool, update]

/-- When two bidders independently value one object at 1 or 2 with probability 3/4 of 2 and maximize
expected value minus price, a second-price auction with fair ties and reserve 2 is truthful and
voluntary at zero at every profile and earns 15/8, but replacing the reserve with the high type’s
expected charge of 5/4 earns only 51/32 (page 121). -/
theorem interim_is_not_reserve :
    Feasible allocation ∧ Dominant value allocation (payment 2) ∧
    ExPostIR value allocation (payment 2) ∧
    (∀ i, law.interim (payment 2) i true = 5/4) ∧
    law.expected (payment (5/4)) = 51/32 ∧ law.expected (payment 2) = 15/8 ∧
    law.expected (payment (5/4)) < law.expected (payment 2) := by
  refine ⟨allocation_feasible, truthful, voluntary, fun i => (interim_high i).2, ?_⟩
  norm_num [revenue]

end
end Vohra.Optimal.Reserve
