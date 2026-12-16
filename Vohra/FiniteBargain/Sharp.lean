module

public import Vohra.FiniteBargain.Misses

@[expose] public section

/-! On the six-type grid, rejecting one in three trades with a gain of
one exactly finances the other trades. The resulting rule minimizes
both the probability of missing a gain and the expected loss of gains. -/

namespace Vohra.FiniteBargain.Grid.Six
open Exchange Finset
noncomputable section

def chance (d : ℝ) : ℝ := if 0 < d then (if 1 < d then 1 else 2/3) else 0
def sale (s b : Fin 6) := chance (gap 6 s b)

theorem probability : Probability sale := by
  intro s b
  unfold sale chance
  split_ifs <;> norm_num

theorem increasing : Increasing sale := by
  have monotone : Monotone chance := by
    intro a b h
    unfold chance
    split_ifs <;> linarith
  exact ⟨fun _ _ _ h => monotone (sub_le_sub_left ((cost_order 6).antitone h) _),
    fun _ _ _ h => monotone (sub_le_sub ((value_order 6).monotone h) le_rfl)⟩

private def adjacent (s b : Fin 6) : ℕ := if s.val + b.val = 6 then 1 else 0

private theorem adjacent_eq (s b : Fin 6) :
    (adjacent s b : ℝ) = if gap 6 s b = 1 then 1 else 0 := by
  have eq : gap 6 s b = 1 ↔ s.val + b.val = 6 := by
    have e : s.val + b.val = 6 ↔ (s.val : ℝ) + b.val = 6 := by norm_cast
    rw [e]
    norm_num [gap,cost,value]
    constructor <;> intro h <;> linarith
  simp only [eq,adjacent]
  split <;> norm_num

private theorem missed_adjacent (s b : Fin 6) :
    missed 6 sale s b = (adjacent s b : ℝ) / 3 := by
  rw [adjacent_eq,missed,sale,chance]
  by_cases h : 0 < gap 6 s b
  · rcases (unit_gap 6 s b h).eq_or_lt with he|lt
    · rw [← he]; norm_num
    simp [h,lt,lt.ne']
  have ne : gap 6 s b ≠ 1 := by linarith
  simp [h,ne]

/-- On the independent uniform six-type grid, trading on two thirds of unit gains and all larger gains misses a beneficial trade with probability 5/108. -/
theorem miss_exact : missRate 6 sale = 5/108 := by
  have count : (∑ s, ∑ b, adjacent s b) = 5 := by decide +kernel
  have cast : (∑ s, ∑ b, (adjacent s b : ℝ)) = 5 := by exact_mod_cast count
  rw [missRate,Law.jointMean]
  simp only [missed_adjacent,uniform,← mul_sum,← sum_div,cast]
  norm_num

/-- On the independent uniform six-type grid the rule missing only unit gains loses exactly 5/108 in expected gains from trade. -/
theorem loss_exact : loss 6 sale = 5/108 := by
  rw [← miss_exact,loss_eq,missRate]
  congr 1
  funext s b
  rw [missed,sale,chance]
  by_cases h : 0 < gap 6 s b
  · rw [max_eq_left h.le,ite_eq_left h,ite_eq_left h]
    rcases (unit_gap 6 s b h).eq_or_lt with e|lt
    · rw [← e]; ring
    rw [ite_eq_left lt]; ring
  rw [max_eq_right (not_lt.mp h),ite_eq_right h,ite_eq_right h]
  ring

/-- For independent uniform costs and values from 1 through 6, rejecting one third of unit gains raises virtual surplus from −5/36 to zero. -/
theorem net_zero : net (uniform 6) (uniform 6) (cost 6) (value 6) sale = 0 := by
  have e : net (uniform 6) (uniform 6) (cost 6) (value 6) sale =
      efficientRevenue (uniform 6) (uniform 6) (cost 6) (value 6) +
        ((6 : ℝ) - 3) * missRate 6 sale := by
    change _ = net (uniform 6) (uniform 6) (cost 6) (value 6) (strict 6) + _
    rw [net_margin,net_margin,missRate,← mean_add]
    congr 1
    funext s b
    rw [margin,strict_gap,missed,sale,chance]
    by_cases h : 0 < gap 6 s b
    · simp only [h,ite_true]
      rcases (unit_gap 6 s b h).eq_or_lt with eq|lt
      · rw [← eq]; norm_num
      rw [ite_eq_left lt]; ring
    simp [h]
  rw [e,strict_net,miss_exact]
  norm_num

/-- On the independent uniform six-type grid, the displayed trade lottery is Bayesian truthful and interim voluntary with exactly balanced bilateral transfers. -/
theorem balanced : Balanced (uniform 6) (uniform 6) (cost 6) (value 6) sale := by
  obtain ⟨ht,hi,_⟩ := trade_incentives (cost_order 6) (value_order 6) probability increasing
  apply (funded_iff_balanced _ _).mp
  refine ⟨probability,_,_,ht.bayesian _ _,hi.participation _ _,?_⟩
  rw [broker_identity]
  exact net_zero.ge

/-- For independent uniform costs and values from 1 through 6, all Bayesian truthful interim-voluntary rules without expected subsidy miss at least 5/108 of draws and lose at least 5/108 of expected gains, with both bounds attained under exact balance. -/
theorem sharp :
    Balanced (uniform 6) (uniform 6) (cost 6) (value 6) sale ∧
    missRate 6 sale = 5/108 ∧ loss 6 sale = 5/108 ∧
    ∀ x, Funded (uniform 6) (uniform 6) (cost 6) (value 6) x →
      5/108 ≤ missRate 6 x ∧ 5/108 ≤ loss 6 x := by
  refine ⟨balanced,miss_exact,loss_exact,?_⟩
  intro x hx
  have le : 5/108 ≤ missRate 6 x := by
    convert miss_lower_bound 6 (by decide) hx using 1
    norm_num
  exact ⟨le,le.trans (miss_le_loss 6 hx.1)⟩

end
end Vohra.FiniteBargain.Grid.Six
