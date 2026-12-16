module

public import Vohra.Partitions.Crossing

@[expose] public section

/-! Page 85. Mix the row and column partitions equally. Give each
buyer one half of each of their two favorite pairs. CAP2 limits the
buyer's total consumption only across the mixture. -/

namespace Vohra.Partitions.Crossing
open Finset Items Efficiency.Packages
noncomputable section

def half (k : Bool × Finset Good) : ℝ :=
  if k.2 ∈ (split k.1).val then 1/2 else 0

def lottery (σ : Partition Good) : ℝ :=
  point (split true) σ / 2 + point (split false) σ / 2

theorem buyer (i : Bool) : (∑ b, half (i,b)) = 1 := by
  simp only [half, sum_ite_mem, univ_inter]
  norm_num [split, different]

theorem supply (b : Finset Good) :
    (∑ σ : Partition Good, if b ∈ σ.val then lottery σ else 0) = ∑ i, half (i,b) := by
  have one (i : Bool) :
      (∑ σ : Partition Good, if b ∈ σ.val then point (split i) σ / 2 else 0) = half (i,b) := by
    rw [sum_eq_single_of_mem (split i) (mem_univ _)]
    · simp [half,point]
    · intro σ _ ne
      simp [point,ne.symm]
  have add (σ : Partition Good) : (if b ∈ σ.val then lottery σ else 0) =
      (if b ∈ σ.val then point (split true) σ / 2 else 0) +
      (if b ∈ σ.val then point (split false) σ / 2 else 0) := by
    by_cases h : b ∈ σ.val <;> simp [h,lottery]
  simp only [add, sum_add_distrib, one, Fintype.sum_bool]

theorem feasible : Feasible half lottery := by
  refine ⟨fun k => ?_, fun σ => ?_, fun i => (buyer i).le, fun b => (supply b).ge, ?_⟩
  · change 0 ≤ half k
    unfold half
    split <;> norm_num
  · change 0 ≤ lottery σ
    unfold lottery point
    split_ifs <;> norm_num
  · norm_num [lottery, sum_add_distrib, ← sum_div, point]

theorem favorite (i j : Bool) : v i (pair i j) = 4 := by
  have e : score i (pair i j) = 4 := by cases i <;> cases j <;> decide
  norm_num [v,e]

theorem fractional_welfare : LP.dot (worth v) half = 8 := by
  have row (i : Bool) : (∑ b, v i b * half (i,b)) = 4 := by
    simp only [half, mul_ite, mul_zero, sum_ite_mem, univ_inter]
    norm_num [split, different, favorite]
  rw [LP.dot, Fintype.sum_prod_type]
  simp only [worth, row, Fintype.sum_bool]
  norm_num

private theorem upper : Z₁ v ≤ 8 := by
  obtain ⟨y,h,e⟩ := (cap1_max v).1
  have row (i : Bool) : ∑ b, v i b * y (i,b) ≤ 4 := by
    calc
      _ ≤ ∑ b, 4 * y (i,b) := by
        apply sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_right _ (h.nonneg _)
        have full : score i univ = 4 := by cases i <;> decide
        exact (standard.mono i (subset_univ b)).trans (by norm_num [v,full])
      _ ≤ 4 := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (by norm_num) (h.buyers _)
  rw [← e, LP.dot, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [worth]
  linarith [row true,row false]

/-- With two buyers and four goods, normalized nonnegative monotone
integer submodular values give whole welfare seven and both relaxed
optima eight, contradicting the sufficiency claim on p. 85. -/
theorem gap : Standard v ∧ (∀ i, Submodular (v i)) ∧ value held v univ = 7 ∧
    Z₂ v = 8 ∧ Z₁ v = 8 ∧ value held v univ < Z₂ v := by
  have lo := fractional_welfare.symm.trans_le (le_Z₂ v feasible)
  have z₂ := le_antisymm ((dominance v).trans upper) lo
  have z₁ := le_antisymm upper (lo.trans (dominance v))
  exact ⟨standard,submodular,whole,z₂,z₁,by rw [whole,z₂]; norm_num⟩

/-- In the submodular square example, CAP2 has no optimal zero-one
solution and neither anonymous bundle prices nor item prices support a sale. -/
theorem no_prices : ¬ IntegerOptimum v ∧ (¬∃ a p, Supports v a p) ∧
    (¬∃ p, Clears v univ p) := by
  rw [anonymous_iff standard.empty, integer_iff standard.empty, item_iff standard.empty,
    whole, gap.2.2.2.1, gap.2.2.2.2.1]
  norm_num

end
end Vohra.Partitions.Crossing
