module

public import Vohra.BudgetLimit.Uniform
public import Vohra.Examples

@[expose] public section

/-! A finite slice of the continuous optimal auction. The rival bid
is fixed at one half throughout. The three bids are 0, 3/8 and 1/2. -/

namespace Vohra.BudgetLimit.Uniform
open MeasureTheory Set PoolLottery Checker IC
open Vohra.Optimal (offers)
open Vohra.Continuous (uniform expected BIC InterimIR Dominant ExPostIR InBox)

def reports : Fin 3 → ℚ
  | 0 => 0
  | 1 => 3/8
  | 2 => 1/2

def tickets : Fin 3 → ℚ := fun s => if s = 2 then 1/2 else 0

def fees : Fin 3 → ℚ
  | 0 => 0
  | 1 => 9/64
  | 2 => 41/128

def slice : Input 3 := fun t s => reports t * tickets s

noncomputable section

def rivals : Bool → ℝ := fun _ => 1/2

theorem seats (s : Fin 3) : offers sale true rivals (reports s) = (tickets s : ℝ) := by
  let z := Function.update rivals true (reports s : ℝ)
  have hit : ∃ k, (1/2:ℝ) ≤ z k := ⟨false, by simp [z,rivals]⟩
  rw [offers,sale, allocation_top (by norm_num) _ hit]
  have univ : (Finset.univ : Finset Bool) = {false,true} := by decide
  fin_cases s <;> norm_num [tickets, reports, univ, z, rivals, Function.update, Finset.filter_insert]

theorem dues (s : Fin 3) : offers charges true rivals (reports s) = (fees s : ℝ) := by
  have inside : (reports s : ℝ) ∈ unit := by fin_cases s <;> norm_num [reports, unit]
  rw [charges, offer_collect _ _ _ inside]
  fin_cases s <;> norm_num [reports, fees, zero, reserve_charge, pool_charge]

/-- In the one-item auction for two independent uniform values on [0,1] with budget 41/128 each,
reserve 3/8, pooling from 1/2 and charges fixed by own report, the checker table gives the exact
payoff for every value and report in {0, 3/8, 1/2} against a bid of 1/2. -/
theorem faithful (t s : Fin 3) :
    (reports t : ℝ) * offers sale true rivals (reports s) - offers charges true rivals (reports s)
      = ((slice t s - fees s : ℚ) : ℝ) := by
  rw [seats,dues]
  simp [slice]

/-- Against a bid of 1/2, the checker finds that on reports 0, 3/8 and 1/2 with winning chances 0, 0
and 1/2 and charges 0, 9/64 and 41/128, a bidder worth 3/8 gains 9/64 by bidding zero or leaving,
while charges 0, 0 and 1/4 make truth optimal with nonnegative payoffs on just this table. -/
theorem checked_lie :
    audit slice fees = some (1,0) ∧ gain slice fees 1 0 = 9/64 ∧
    optOut slice fees = some 1 ∧ Examples.signature (solve slice) = .inl [0,0,1/4] ∧
    audit slice (fun i => if i = 2 then 1/4 else 0) = none ∧
    optOut slice (fun i => if i = 2 then 1/4 else 0) = none := by decide +kernel

/-- With two independent uniform values on [0,1], budget 41/128 each, reserve 3/8, pooling from 1/2
and charges fixed by own report even on losses, a bidder worth 3/8 facing a bid of 1/2 loses either
way but pays 9/64 when honest and nothing when bidding zero. -/
theorem payoffs :
    (3/8:ℝ) * offers sale true rivals (3/8) - offers charges true rivals (3/8) = -(9/64) ∧
    (3/8:ℝ) * offers sale true rivals 0 - offers charges true rivals 0 = 0 := by
  exact ⟨by simpa [reports, fees, slice, tickets] using faithful 1 1,
    by simpa [reports, fees, slice, tickets] using faithful 1 0⟩

/-- For two bidders with independent uniform private values on [0,1] and a hard budget of 41/128
each, the one-item lottery with reserve 3/8, pooling from 1/2 and fixed charges by own report
maximizes revenue under Bayesian truthfulness and nonnegative interim payoffs, yet truthful bidding
can lose money and a lie can pay once the rival’s bid is known. -/
theorem interim_only :
    Best uniform (41/128) sale charges ∧
    ¬ Dominant 0 1 sale charges ∧ ¬ ExPostIR 0 1 sale charges := by
  have valid : InBox 0 1 rivals := by intro i; norm_num [rivals]
  have t : (3/8:ℝ) ∈ Icc 0 1 := by norm_num
  refine ⟨best.1,fun h => ?_,fun h => ?_⟩
  · have le := h true rivals valid _ t 0 (left_mem_Icc.mpr zero_le_one)
    rw [payoffs.1,payoffs.2] at le
    norm_num at le
  have le := h true rivals valid _ t
  rw [payoffs.1] at le
  norm_num at le

end
end Vohra.BudgetLimit.Uniform
