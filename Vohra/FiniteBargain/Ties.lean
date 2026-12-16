module

public import Vohra.FiniteBargain.Threshold

@[expose] public section

/-! On the integer grid, equality has positive probability. Each traded
tie adds the same signed virtual surplus, 1−m, before weighting. -/

namespace Vohra.FiniteBargain.Grid
open Exchange Optimal Finset
noncomputable section

variable (m : ℕ)

/-- The average chance of sale conditional on equal cost and value on the uniform grid. -/
def tieRate (x : Sheet (Fin m) (Fin m)) := (∑ s, x s s.rev) / m

variable [NeZero m] {x : Sheet (Fin m) (Fin m)}

private def score (s b : Fin m) :=
  virtual (uniform m).mass (-(cost m)) s + virtual (uniform m).mass (value m) b

private theorem score_split (h : Efficient (cost m) (value m) x) (s b : Fin m) :
    score m s b * x s b = score m s b * strict m s b +
      if b = s.rev then (1 - (m : ℝ)) * x s s.rev else 0 := by
  rw [strict_eq]
  by_cases e : b = s.rev
  · subst b
    rw [ite_eq_right (lt_irrefl _),mul_zero,zero_add,ite_eq_left rfl,score,
      (virtual_scores m s).1,(virtual_scores m s.rev).2,reverse_cost]
    ring
  rw [ite_eq_right e,add_zero]
  rcases lt_or_gt_of_ne e with lt|gt
  · have hs : value m b < cost m s := by rw [reverse_cost]; exact value_order m lt
    rw [h.keep s b hs,ite_eq_right lt.not_gt]
  have hs : cost m s < value m b := by rw [reverse_cost]; exact value_order m gt
  rw [h.sell s b hs,ite_eq_left gt]

/-- For any efficient rule on the independent uniform grid from 1 through m, average tie probability d lowers the greatest attainable expected revenue by (m−1)d/m. -/
theorem tie_loss (h : Efficient (cost m) (value m) x) :
    net (uniform m) (uniform m) (cost m) (value m) x =
      efficientRevenue (uniform m) (uniform m) (cost m) (value m) +
        (1 - (m : ℝ)) * tieRate m x / m := by
  rw [net_eq,efficientRevenue,net_eq]
  change (uniform m).jointMean (uniform m) (fun s b => score m s b * x s b) =
    (uniform m).jointMean (uniform m) (fun s b => score m s b * strict m s b) + _
  simp only [Law.jointMean,score_split m h,mul_add,sum_add_distrib]
  congr 1
  simp only [uniform,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,tieRate,← mul_sum]
  ring

/-- On the independent uniform grid from 1 through m, an efficient rule with average tie probability d has maximal expected Bayesian truthful interim-voluntary revenue (m−1)(5−m−6d)/(6m). -/
theorem tie_revenue (h : Efficient (cost m) (value m) x) :
    net (uniform m) (uniform m) (cost m) (value m) x =
      ((m : ℝ) - 1) * (5 - m - 6 * tieRate m x) / (6 * m) := by
  rw [tie_loss m h,strict_net]
  have hm := (size_pos m).ne'
  field_simp
  ring

/-- With independent uniform costs and values from 1 through m and m at least two, a fixed efficient rule permits Bayesian truth, interim participation and exact balance precisely when average tie probability is at most (5−m)/6. -/
theorem balance_ties_iff (hm : 2 ≤ m) (h : Efficient (cost m) (value m) x) :
    Balanced (uniform m) (uniform m) (cost m) (value m) x ↔
      tieRate m x ≤ (5 - (m : ℝ)) / 6 := by
  rw [efficient_balanced_iff _ _ (cost_order m) (value_order m) h,tie_revenue m h]
  have lower : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have pos : 0 < 6 * (m : ℝ) := by linarith
  rw [le_div_iff₀ pos,zero_mul,mul_nonneg_iff_of_pos_left (by linarith : 0 < (m : ℝ) - 1)]
  constructor <;> intro k <;> linarith

/-- For independent uniform costs and values from 1 through m with m at least two, always trading on equality forces expected subsidy under Bayesian truth and interim participation. -/
theorem inclusive_unfunded (hm : 2 ≤ m) :
    ¬ Funded (uniform m) (uniform m) (cost m) (value m) (inclusive m) := by
  have h : Efficient (cost m) (value m) (inclusive m) := inclusive_efficient _ _
  rw [funded_iff_balanced,balance_ties_iff m hm h]
  have rate : tieRate m (inclusive m) = 1 := by
    simp [tieRate,inclusive_eq,(size_pos m).ne']
  have lower : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

end
end Vohra.FiniteBargain.Grid
