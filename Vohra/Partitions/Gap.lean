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

/-- In the square of four goods, assigning each buyer half of each of their two preferred
pairs gives that buyer total bundle weight one. -/
theorem buyer (i : Bool) : (∑ b, half (i,b)) = 1 := by
  simp only [half, sum_ite_mem, univ_inter]
  norm_num [split, different]

/-- For four goods in a square, mixing the row and column partitions equally supplies exactly
the quantity of every bundle needed to give one buyer half of each row and the other half of
each column. -/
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

/-- For four goods in a square, giving one buyer half of each row and the other half of each
column with equal weights on the two partitions is feasible in fractional CAP2. -/
theorem feasible : Feasible half lottery := by
  refine ⟨fun k => ?_, fun σ => ?_, fun i => (buyer i).le, fun b => (supply b).ge, ?_⟩
  · change 0 ≤ half k
    unfold half
    split <;> norm_num
  · change 0 ≤ lottery σ
    unfold lottery point
    split_ifs <;> norm_num
  · norm_num [lottery, sum_add_distrib, ← sum_div, point]

/-- In the four-good square, the buyer who prefers rows values each row at four and the buyer
who prefers columns values each column at four. -/
theorem favorite (i j : Bool) : v i (pair i j) = 4 := by
  have e : score i (pair i j) = 4 := by cases i <;> cases j <;> decide
  norm_num [v,e]

/-- If one buyer values each row of a four-good square at four and the other values each
column at four, assigning them half of each preferred pair yields welfare eight. -/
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

/-- If two buyers of four goods in a square favor rows and columns respectively and each values
the empty bundle at zero, singles at two, favorite pairs and larger bundles at four and other
pairs at three, these submodular values give maximum whole welfare seven and maximum fractional
welfare eight under both item and partition supply limits. -/
theorem gap : Standard v ∧ (∀ i, Submodular (v i)) ∧ value held v univ = 7 ∧
    Z₂ v = 8 ∧ Z₁ v = 8 ∧ value held v univ < Z₂ v := by
  have lo := fractional_welfare.symm.trans_le (le_Z₂ v feasible)
  have z₂ := le_antisymm ((dominance v).trans upper) lo
  have z₁ := le_antisymm upper (lo.trans (dominance v))
  exact ⟨standard,submodular,whole,z₂,z₁,by rw [whole,z₂]; norm_num⟩

/-- If two buyers of four goods in a square favor rows and columns respectively, value the empty
bundle at zero, singles at two, favorite pairs and larger bundles at four and other pairs at
three and maximize value minus price, fractional CAP2 has no zero-one optimum and neither common
bundle prices nor item prices can clear the market. -/
theorem no_prices : ¬ IntegerOptimum v ∧ (¬∃ a p, Supports v a p) ∧
    (¬∃ p, Clears v univ p) := by
  rw [anonymous_iff standard.empty, integer_iff standard.empty, item_iff standard.empty,
    whole, gap.2.2.2.1, gap.2.2.2.2.1]
  norm_num

end
end Vohra.Partitions.Crossing
