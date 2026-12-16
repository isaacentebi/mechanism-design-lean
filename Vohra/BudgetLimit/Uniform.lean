module

public import Vohra.BudgetLimit.Auction
public import Vohra.Continuous.Examples

@[expose] public section

/-! A diagnostic for the distinction between interim and pointwise
incentives in (6.30). This calculation is not a numbered book example. -/

namespace Vohra.BudgetLimit.Uniform
open MeasureTheory Set PoolLottery
open Vohra.Continuous (uniform uniform_virtual expected)
open Vohra.Optimal (Rule offers)
noncomputable section

/-- The uniform law on [0,1] has positive continuous density and strictly increasing virtual values. -/
theorem regular : Regular uniform := by
  refine ⟨continuousOn_const,fun _ _ => zero_lt_one,?_⟩
  intro t _ s _ h
  rw [uniform_virtual,uniform_virtual]
  linarith

theorem cdf (t : ℝ) : uniform.cdf t = t := by
  simp [uniform, Vohra.Continuous.Law.cdf]

theorem chance_top : pool uniform 2 (1/2) = 3/4 := by
  norm_num [pool,cdf,Finset.sum_range_succ]

theorem budget : price uniform 2 (3/8) (1/2) = 41/128 := by
  norm_num [price,chance_top,cdf,integral_id]

/-- For two independent uniform values on [0,1], a reserve of 3/8 and a pool starting at 1/2 give
zero adjusted score at the reserve and a top charge equal to the common budget of 41/128. -/
theorem cuts : Cutoffs uniform 2 (41/128) (3/8) (1/2) := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_,budget.le,Or.inr budget⟩
  rw [score,uniform_virtual,eta,cdf]
  norm_num [uniform]

def chances := chance uniform 2 (3/8) (1/2)
def sale := allocation Bool (3/8) (1/2)
def charges := collect Bool chances

theorem middle : (∫ t in (3/8:ℝ)..1/2, uniform.virtual t * (uniform.pdf t * chances t))
    = -5/768 := by
  have he : (Ioo (3/8:ℝ) (1/2)).EqOn (fun t => uniform.virtual t * (uniform.pdf t * chances t))
      (fun t => 2 * t ^ 2 - t) := by
    intro t ht
    dsimp only
    rw [uniform_virtual,chances,chance,ite_eq_right (not_lt.mpr ht.1.le),ite_eq_left ht.2,cdf]
    norm_num [uniform]
    ring
  have i : IntervalIntegrable (fun t : ℝ => 2 * t ^ 2) volume (3/8) (1/2) :=
    (by fun_prop : Continuous (fun t : ℝ => 2 * t ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) he,
    intervalIntegral.integral_sub i ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_id]
  norm_num

/-- For two independent uniform values on [0,1], a reserve of 3/8 and pooling from 1/2 give
expected virtual surplus of 139/768 per bidder. -/
theorem each : revenue uniform chances = 139/768 := by
  have p : LR uniform 2 (41/128) (3/8) (1/2) chances :=
    (solves_LR regular (by decide) cuts budget).1
  rw [p.revenue_eq regular, objective, middle, cdf]
  norm_num [chances,chance,chance_top]

/-- For two bidders with independent uniform private values on [0,1] and a hard budget of 41/128
each, the lottery with reserve 3/8 and pool starting at 1/2 earns the maximum expected revenue of
139/384 among measurable one-item auctions with charges integrable jointly and at each own report in
which truth maximizes expected value won minus payment with payoff at least zero. -/
theorem best : Best uniform (41/128) sale charges ∧
    expected (fun _ : Bool => uniform) charges = 139/384 := by
  have e := best_auction Bool regular
    (show Cutoffs uniform (Fintype.card Bool) (41/128) (3/8) (1/2) by
      simpa using cuts)
  rw [Fintype.card_bool] at e
  refine ⟨e.1, e.2.2.trans ?_⟩
  change (2 : ℕ) * revenue uniform chances = _
  rw [each]
  norm_num

theorem zero : IC.envelope chances 0 0 0 = 0 := by simp [IC.envelope]

/-- For two independent uniform values on [0,1] with reserve 3/8 and pooling from 1/2, the
normalized envelope charge at the reserve is 9/64. -/
theorem reserve_charge : IC.envelope chances 0 0 (3/8) = 9/64 := by
  have eq : (Ioo (0:ℝ) (3/8)).EqOn chances (fun _ => 0) := by
    intro t ht
    exact ite_eq_left ht.2
  rw [IC.envelope, intervalIntegral.integral_congr_Ioo_of_le (by norm_num) eq]
  norm_num [chances,chance,cdf]

/-- For two independent uniform values on [0,1] with reserve 3/8 and pooling from 1/2, the
normalized envelope charge at the pooling cutoff is 41/128. -/
theorem pool_charge : IC.envelope chances 0 0 (1/2) = 41/128 := by
  have p : LR uniform 2 (41/128) (3/8) (1/2) chances :=
    (solves_LR regular (by decide) cuts budget).1
  have ic := IC.envelope_honest ordConnected_Icc (left_mem_Icc.mpr zero_le_one) p.mono 0
  exact (Budget.Continuous.binding_equation ic zero p.low p.le p.high p.zero rfl).symm.trans p.budget

end
end Vohra.BudgetLimit.Uniform
