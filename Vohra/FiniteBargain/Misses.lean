module

public import Vohra.FiniteBargain.Examples

@[expose] public section

/-! Page 3 says that beneficial agreements can go unmade. On the common
uniform grid a missed beneficial sale saves at most m−3 in virtual losses.
This converts the financing shortfall into a probability bound. -/

namespace Vohra.FiniteBargain.Grid
open Exchange Optimal Finset
noncomputable section

variable (m : ℕ) (x : Sheet (Fin m) (Fin m))

def gap (s b : Fin m) := value m b - cost m s

def missed (s b : Fin m) := if 0 < gap m s b then 1 - x s b else 0

def margin (s b : Fin m) := 2 * gap m s b + 1 - m

theorem unit_gap (s b : Fin m) (h : 0 < gap m s b) : 1 ≤ gap m s b := by
  unfold gap cost value at *
  have lt : (m : ℝ) < (s.val : ℝ) + b.val + 1 := by linarith
  have hn : m < s.val + b.val + 1 := by exact_mod_cast lt
  have le : (m : ℝ) ≤ (s.val : ℝ) + b.val := by exact_mod_cast (show m ≤ s.val + b.val by omega)
  linarith

theorem strict_gap (s b : Fin m) :
    strict m s b = if 0 < gap m s b then 1 else 0 := by
  simp only [strict,strictTrade,gap,sub_pos]

variable [NeZero m]

/-- Probability of a strict gain going unrealized, including the trade lottery. -/
def missRate := (uniform m).jointMean (uniform m) (missed m x)

/-- Expected gains forgone relative to efficient assignment. -/
def loss := benchmark (-(cost m)) (value m) (uniform m) (uniform m) -
  surplus (uniform m) (uniform m) (-(cost m)) (value m)
    ((uniform m).rows x) ((uniform m).cols x)

theorem mean_add (a b : Sheet (Fin m) (Fin m)) (k : ℝ) :
    (uniform m).jointMean (uniform m) (fun i j => a i j + k * b i j) =
    (uniform m).jointMean (uniform m) a + k * (uniform m).jointMean (uniform m) b := by
  simp only [Law.jointMean,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by ring

theorem net_margin :
    net (uniform m) (uniform m) (cost m) (value m) x =
      (uniform m).jointMean (uniform m) (fun s b => margin m s b * x s b) := by
  rw [net_eq]
  congr 1
  funext s b
  rw [(virtual_scores m s).1,(virtual_scores m b).2,margin,gap]
  ring

theorem loss_eq :
    loss m x = (uniform m).jointMean (uniform m)
      (fun s b => max (gap m s b) 0 - gap m s b * x s b) := by
  rw [loss,benchmark,surplus_eq]
  simp only [← add_mul,Pi.neg_apply,neg_add_eq_sub,gap,Law.jointMean,mul_sub,sum_sub_distrib]

variable {x}

/-- On the common uniform integer grid, each missed beneficial trade costs at least one, so expected gains forgone bound the unconditional miss probability from above. -/
theorem miss_le_loss (hx : Probability x) : missRate m x ≤ loss m x := by
  rw [loss_eq]
  apply Law.jointMean_mono
  intro s b
  rw [missed]
  split
  next h =>
    rw [max_eq_left h.le]
    have ge := unit_gap m s b h
    linarith [mul_nonneg (sub_nonneg.mpr ge) (sub_nonneg.mpr (hx s b).2)]
  next h =>
    rw [max_eq_right (not_lt.mp h)]
    exact sub_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (hx s b).1)

/-- On the common uniform grid of m types, relative to strict trade, no valid allocation can improve virtual surplus by more than m−3 times the probability of missing a strict gain. -/
theorem net_le_misses (hx : Probability x) :
    net (uniform m) (uniform m) (cost m) (value m) x ≤
      efficientRevenue (uniform m) (uniform m) (cost m) (value m) +
        ((m : ℝ) - 3) * missRate m x := by
  change _ ≤ net (uniform m) (uniform m) (cost m) (value m) (strict m) + _
  rw [net_margin,net_margin,missRate,← mean_add]
  apply Law.jointMean_mono
  intro s b
  rw [strict_gap,missed,margin]
  split
  next h =>
    have ge := unit_gap m s b h
    linarith [mul_nonneg (sub_nonneg.mpr ge) (sub_nonneg.mpr (hx s b).2)]
  next h =>
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have le : 2 * gap m s b + 1 - m ≤ 0 := by linarith
    simpa only [mul_zero,add_zero] using mul_nonpos_of_nonpos_of_nonneg le (hx s b).1

/-- For independent uniform costs and values from 1 through m with m at least six, a Bayesian truthful interim-voluntary rule without expected subsidy misses a strict gain with probability at least (m−1)(m−5)/(6m(m−3)). -/
theorem miss_lower_bound (hm : 6 ≤ m)
    (h : Funded (uniform m) (uniform m) (cost m) (value m) x) :
    ((m : ℝ) - 1) * (m - 5 : ℝ) / (6 * m * (m - 3 : ℝ)) ≤ missRate m x := by
  obtain ⟨hx,p,q,ht,hi,hr⟩ := h
  have le := hr.trans ((broker_bound _ _ ht hi).trans (net_le_misses m hx))
  rw [strict_net] at le
  have six : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have pos : 0 < 6 * (m : ℝ) := by linarith
  rw [div_le_iff₀ (mul_pos pos (by linarith : 0 < (m : ℝ) - 3))]
  have ge : (0 : ℝ) ≤ 6 * m * (((m : ℝ) - 1) * (5 - m) / (6 * m) +
      ((m : ℝ) - 3) * missRate m x) := mul_nonneg pos.le le
  rw [mul_add,mul_div_cancel₀ _ pos.ne'] at ge
  linarith

end
end Vohra.FiniteBargain.Grid
