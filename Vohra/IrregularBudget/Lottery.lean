module

public import Vohra.IrregularBudget.Revenue

@[expose] public section

/-! The two thresholds are equally likely. The charge at a given
report is fixed before the draw, even when the bidder loses. -/

namespace Vohra.BudgetLimit.Irregular
open MeasureTheory Set intervalIntegral
noncomputable section

def lottery (t : ℝ) := (posted (3/16) t + posted (1/4) t) / 2

def payment (t : ℝ) := ((3/16) * posted (3/16) t + (1/4) * posted (1/4) t) / 2

/-- Reports below 3/16, from 3/16 to just below 1/4, and from 1/4 up receive chances 0, 1/2 and 1 with fixed charges 0, 3/32 and 7/32 respectively. -/
theorem menu (t : ℝ) :
    (lottery t,payment t) = if t < 3/16 then (0,0) else
      if t < 1/4 then (1/2,3/32) else (1,budget) := by
  unfold lottery payment posted budget
  split_ifs <;> norm_num
  linarith

theorem lottery_bounds (t : ℝ) : lottery t ∈ unit := by
  unfold lottery posted
  split_ifs <;> norm_num [unit]

theorem lottery_mono : Monotone lottery := by
  have hm (r : ℝ) : Monotone (posted r) := by
    intro x y h
    unfold posted
    split_ifs <;> linarith
  intro x y h
  exact div_le_div_of_nonneg_right (add_le_add (hm _ h) (hm _ h)) (by norm_num)

/-- A single bidder with linear utility on the unit interval maximizes expected payoff by reporting truthfully in the two-threshold lottery. -/
theorem lottery_honest : IC.HonestOn unit lottery payment := by
  intro t ht s hs
  unfold lottery payment
  linarith only [posted_honest (3/16) t ht s hs,posted_honest (1/4) t ht s hs]

theorem payment_zero : payment 0 = 0 := by norm_num [payment,posted]

theorem lottery_zero (t : ℝ) (ht : t ∈ Ico (0:ℝ) (3/16)) : lottery t = 0 := by
  exact congrArg Prod.fst ((menu t).trans (ite_eq_left ht.2))

/-- For every permitted report the lottery's fixed charge is its zero-bottom-utility envelope, including at the two jumps. -/
theorem lottery_envelope {t : ℝ} (ht : t ∈ unit) :
    IC.envelope lottery 0 0 t = payment t := by
  have h := ((IC.payment_formula ordConnected_Icc
    (left_mem_Icc.mpr zero_le_one)).mp lottery_honest).2 t ht
  simpa only [IC.envelope,payment_zero,zero_mul,sub_zero] using h.symm

/-- With one bidder a nondecreasing allocation chance at most one on the unit interval satisfies all the upper-tail supply constraints under any density there. -/
theorem one_tail (F : Law) {A : ℝ → ℝ} (hm : MonotoneOn A unit)
    (hu : ∀ t ∈ unit, A t ≤ 1) (s : ℝ) (hs : s ∈ unit) :
    ((1:ℕ):ℝ) * mass F A s ≤ 1 - F.cdf s ^ (1:ℕ) := by
  have high : (1:ℝ) ∈ unit := right_mem_Icc.mpr zero_le_one
  have int := Continuous.mul_mono_integrable F.le F.integrable hm
  rw [Nat.cast_one,one_mul,pow_one,mass,← upper_mass F hs]
  apply integral_mono_on hs.2 (restrict_int int hs high) (restrict_int F.integrable hs high)
  intro t ht
  have h : t ∈ unit := ⟨hs.1.trans ht.1,ht.2⟩
  exact mul_le_of_le_one_right (F.nonneg _ h) (hu _ h)

/-- For one bidder with value t drawn on [0,1] from density 1/2 + 16 max(1/4 − t, 0) and budget
7/32, choosing the threshold 3/16 or 1/4 with equal probability meets every one-item LR constraint,
including the binding top charge. -/
theorem lottery_LR : LR law 1 budget (3/16) (1/4) lottery := by
  refine ⟨by norm_num,by norm_num,by norm_num,lottery_mono.monotoneOn _,
    fun t _ => (lottery_bounds t).1,lottery_zero,?_,?_,?_⟩
  · intro t ht
    have h : ¬ t < 3/16 := by linarith [ht.1]
    norm_num [lottery,posted,h,not_lt.mpr ht.1]
  · exact Budget.Continuous.binding_equation lottery_honest payment_zero
      (by norm_num) (by norm_num) (by norm_num) lottery_zero (by norm_num [payment,posted,budget])
  intro s hs
  exact one_tail law (lottery_mono.monotoneOn _) (fun t _ => (lottery_bounds t).2)
    s ⟨by linarith [hs.1],hs.2⟩

/-- For one bidder with value t drawn on [0,1] from density 1/2 + 16 max(1/4 − t, 0), the equal
lottery over thresholds 3/16 and 1/4 has virtual surplus 360/4096, the average revenue of the two
posted prices. -/
theorem lottery_revenue : revenue law lottery = 360/4096 := by
  have ha : (3/16:ℝ) ∈ unit := by norm_num [unit]
  have hb : (1/4:ℝ) ∈ unit := by norm_num [unit]
  have h (r : ℝ) := revenue_integrable positive (posted_honest r).monotone
  calc
    _ = (revenue law (posted (3/16)) + revenue law (posted (1/4))) / 2 := by
      unfold revenue
      rw [← intervalIntegral.integral_add (h (3/16)) (h (1/4)),
        ← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro t _
      unfold lottery
      ring
    _ = _ := by
      rw [posted_revenue positive ha,posted_revenue positive hb,cdf ha,cdf hb]
      norm_num

/-- For one bidder with value t drawn on [0,1] from density 1/2 + 16 max(1/4 − t, 0) and budget
7/32, the LR objective for a fair lottery over the two cutoffs 3/16 and 1/4 equals 360/4096. -/
theorem lottery_objective : objective law (3/16) (1/4) lottery = 360/4096 := by
  rw [← revenue_eq_objective positive lottery_LR,lottery_revenue]

end
end Vohra.BudgetLimit.Irregular
