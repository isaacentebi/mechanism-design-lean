module

public import Vohra.IrregularBudget.Equation
public import Vohra.BudgetLimit.Auction

@[expose] public section

/-! One bidder, one object. Charges depend only on the report. An
individual draw can leave the bidder paying without receiving the object,
as permitted by the book's interim participation convention on page 135. -/

namespace Vohra.BudgetLimit.Irregular
open MeasureTheory Set
open Vohra.Optimal (Rule)
open Vohra.Continuous (expected interim)
open PoolLottery (collect collect_bound)
noncomputable section

def sale : Rule Unit ℝ := fun z i => lottery (z i)
def charges : Rule Unit ℝ := collect Unit lottery

theorem sale_feasible : Continuous.Feasible 0 1 sale := by
  refine ⟨fun i => lottery_mono.measurable.comp (measurable_pi_apply i),?_⟩
  intro z _
  exact ⟨fun i => (lottery_bounds (z i)).1,by simpa [sale] using (lottery_bounds (z ())).2⟩

theorem sale_interim (i : Unit) (t : ℝ) :
    interim (fun _ => law) sale i t = lottery t := by
  simp [interim,Optimal.offers,sale]

private theorem implement {x : Rule Unit ℝ} {A : ℝ → ℝ} (hf : Feasible law 1 budget A)
    (hx : Continuous.Feasible 0 1 x)
    (hi : ∀ i, EqOn (interim (fun _ => law) x i) A unit) :
    Rival law budget x (collect Unit A) ∧ (∀ z i, collect Unit A z i ∈ Icc 0 budget) ∧
    expected (fun _ => law) (collect Unit A) = revenue law A := by
  have hh := IC.envelope_honest ordConnected_Icc (left_mem_Icc.mpr zero_le_one) hf.mono 0
  have cap := collect_bound (I := Unit) hf.mono hf.budget
  refine ⟨⟨hx,PoolLottery.collect_integrable Unit law hf.mono hf.budget,?_,?_,
    fun z _ i => (cap z i).2⟩,cap,?_⟩
  · intro i t ht s hs
    rw [hi i ht,hi i hs,PoolLottery.interim_collect law A i ht,
      PoolLottery.interim_collect law A i hs]
    exact hh t ht s hs
  · intro i t ht
    rw [hi i ht,PoolLottery.interim_collect law A i ht,IC.envelope,sub_zero,sub_sub_cancel]
    exact intervalIntegral.integral_nonneg ht.1 fun _ hu => hf.nn _ ⟨hu.1,hu.2.trans ht.2⟩
  simpa using PoolLottery.collect_revenue Unit positive hf.mono hf.budget

/-- For one bidder with value t drawn on [0,1] from density 1/2 + 16 max(1/4 − t, 0), a fair lottery
over thresholds 3/16 and 1/4 with fixed charges by report between zero and the hard budget of 7/32
makes truth maximize expected value won minus payment with payoff at least zero and earns 360/4096. -/
theorem lottery_auction :
    Rival law budget sale charges ∧ (∀ z i, charges z i ∈ Icc 0 budget) ∧
    expected (fun _ => law) charges = 360/4096 := by
  rw [← lottery_revenue]
  exact implement lottery_LR.feasible sale_feasible (fun i _ _ => sale_interim i _)

/-- For one bidder with value t drawn on [0,1] from density 1/2 + 16 max(1/4 − t, 0) and budget
7/32, every rule of form (6.30) meeting the binding LR constraints with ordered cutoffs in [0,1]
yields a truthful auction with nonnegative expected payoffs, charges from zero to 7/32 and expected
revenue 357/4096. -/
theorem cutoff_auction {r c : ℝ} (h : LR law 1 budget r c (chance law 1 r c)) :
    let x := PoolLottery.allocation Unit r c
    let p := collect Unit (chance law 1 r c)
    Rival law budget x p ∧ (∀ z i, p z i ∈ Icc 0 budget) ∧
    expected (fun _ => law) p = 357/4096 := by
  intro x p
  rw [← (binding_value h).2,← revenue_eq_objective positive h]
  refine implement h.feasible (PoolLottery.allocation_feasible Unit r c).1 ?_
  intro i
  simpa using PoolLottery.interim_eq law h.low h.le h.high i

/-- For one bidder with value t drawn on [0,1] from density 1/2 + 16 max(1/4 − t, 0), the fair
lottery over thresholds 3/16 and 1/4 earns 3/4096 more than posting 7/32, though both make truth
maximize expected value won minus payment with nonnegative payoff and respect the hard budget of
7/32. -/
theorem auction_gap :
    let x := PoolLottery.allocation Unit budget upper
    let p := collect Unit (chance law 1 budget upper)
    Rival law budget x p ∧ Rival law budget sale charges ∧
      expected (fun _ => law) charges - expected (fun _ => law) p = 3/4096 := by
  intro x p
  have hc := cutoff_auction LR_gap.2.1
  refine ⟨hc.1,lottery_auction.1,?_⟩
  have hv : expected (fun _ => law) p = 357/4096 := hc.2.2
  rw [lottery_auction.2.2,hv]
  norm_num

/-- A fair coin selects the lower threshold on heads and the upper one on tails.
The second component is a fixed charge, independent of the coin. -/
def outcome (heads : Bool) (t : ℝ) : ℝ × ℝ :=
  (posted (if heads then 3/16 else 1/4) t, payment t)

def utility (t s : ℝ) :=
  (∑ k : Bool, (t * (outcome k s).1 - (outcome k s).2)) / 2

/-- At every allowed report, both coin outcomes deliver zero or one object and collect the same nonnegative amount up to the budget, with expected allocation exactly the proposed lottery. -/
theorem realization {t : ℝ} (ht : t ∈ unit) :
    (∀ k, ((outcome k t).1 = 0 ∨ (outcome k t).1 = 1) ∧
      (outcome k t).2 = charges (fun _ => t) () ∧ (outcome k t).2 ∈ Icc 0 budget) ∧
    (∑ k : Bool, (outcome k t).1) / 2 = sale (fun _ => t) () := by
  have eq : charges (fun _ => t) () = payment t :=
    (PoolLottery.collect_eq _ _ _ ht).trans (lottery_envelope ht)
  constructor
  · intro k
    refine ⟨?_,eq.symm,?_⟩
    · simp only [outcome,posted]
      split_ifs <;> simp
    · change payment t ∈ Icc 0 budget
      rw [← eq]
      exact lottery_auction.2.1 _ _
  simp [sale,lottery,outcome,add_comm]

theorem utility_eq (t s : ℝ) : utility t s = t * lottery s - payment s := by
  simp [utility,lottery,outcome]
  ring

/-- With equal odds of the two outcomes, every risk-neutral type in the unit interval prefers truth to any other allowed report and earns nonnegative expected utility by participating. -/
theorem realized_truthful {t s : ℝ} (ht : t ∈ unit) (hs : s ∈ unit) :
    utility t s ≤ utility t t ∧ 0 ≤ utility t t := by
  rw [utility_eq,utility_eq]
  refine ⟨lottery_honest t ht s hs,?_⟩
  have h := lottery_honest t ht 0 (left_mem_Icc.mpr zero_le_one)
  simpa [payment_zero,lottery,posted] using h

/-- At report 3/16 the high-threshold draw can charge the losing bidder 3/32, so participation holds in expectation over the draw. -/
theorem losing_draw : outcome false (3/16) = (0,3/32) ∧ utility (3/16) (3/16) = 0 := by
  rw [utility_eq]
  norm_num [outcome,payment,lottery,posted]

end
end Vohra.BudgetLimit.Irregular
