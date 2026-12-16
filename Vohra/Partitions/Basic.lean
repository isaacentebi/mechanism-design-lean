module

public import Vohra.Items.Assignment

@[expose] public section

/-! Section 5.2, pp. 83–85. The seller partitions all goods into nonempty
blocks and may leave blocks unsold. A buyer who receives nothing need
not use a column for the empty set. -/

namespace Vohra.Partitions
open Finset Items
noncomputable section

/-- Each good belongs to exactly one block, and every block is nonempty. -/
abbrev Partition (G : Type) [DecidableEq G] :=
  {σ : Finset (Finset G) // ∅ ∉ σ ∧
    ∀ x : G, ∃ b ∈ σ, x ∈ b ∧ ∀ c ∈ σ, x ∈ c → c = b}

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

/-- The three constraints on p. 84 are the buyer limits, the supply of
each bundle from the chosen partitions, and the total partition weight. -/
structure Feasible (y : I × Finset G → ℝ) (z : Partition G → ℝ) : Prop where
  nonneg : 0 ≤ y
  weights : 0 ≤ z
  buyers : ∀ i, ∑ b, y (i, b) ≤ 1
  capacity : ∀ b, ∑ i, y (i, b) ≤ ∑ σ, if b ∈ σ.val then z σ else 0
  total : ∑ σ, z σ ≤ 1

variable {y : I × Finset G → ℝ} {z : Partition G → ℝ}

omit [Fintype G] in
/-- Two distinct blocks of a partition have no good in common. -/
theorem disjoint {σ : Partition G} {b c : Finset G}
    (hb : b ∈ σ.val) (hc : c ∈ σ.val) (ne : b ≠ c) : Disjoint b c := by
  refine disjoint_left.mpr fun x xb xc => ?_
  obtain ⟨_, _, _, unique⟩ := σ.property.2 x
  exact ne ((unique b hb xb).trans (unique c hc xc).symm)

/-- For a partition of finitely many goods, summing any fixed real weight over the blocks
containing a given good counts that weight exactly once. -/
theorem one_block (σ : Partition G) (x : G) (w : ℝ) :
    ∑ b : Finset G, (if x ∈ b then if b ∈ σ.val then w else 0 else 0) = w := by
  obtain ⟨b, hb, xb, unique⟩ := σ.property.2 x
  rw [sum_eq_single_of_mem b (mem_univ _)]
  · simp [hb, xb]
  · intro c _ ne
    split_ifs with xc hc
    · exact (ne (unique c hc xc)).elim
    all_goals rfl

omit [DecidableEq I] in
/-- For finitely many buyers and goods, if nonnegative bundle quantities total at most one per
buyer and each bundle’s supply is covered by nonnegative weights totaling at most one on
partitions into nonempty bundles, deleting the weights keeps the same quantities and uses at
most one unit of each good. -/
theorem Feasible.cap1 (h : Feasible y z) : Fractional y := by
  refine ⟨h.nonneg, h.buyers, fun x => ?_⟩
  rw [sum_comm]
  calc
    _ ≤ ∑ b : Finset G, ∑ σ : Partition G,
        if x ∈ b then if b ∈ σ.val then z σ else 0 else 0 := by
      apply sum_le_sum
      intro b _
      by_cases xb : x ∈ b
      · simpa only [xb, ite_true] using h.capacity b
      · simp [xb]
    _ = ∑ σ, z σ := by
      rw [sum_comm]
      exact sum_congr rfl fun σ _ => one_block σ x _
    _ ≤ 1 := h.total

omit [DecidableEq I] in
/-- In a finite market, every feasible fractional CAP2 allocation gives each buyer zero weight
on the empty bundle. -/
theorem Feasible.empty (h : Feasible y z) (i : I) : y (i, ∅) = 0 := by
  have cap := h.capacity ∅
  have zero (σ : Partition G) : (if ∅ ∈ σ.val then z σ else 0) = 0 := ite_eq_right σ.property.1
  simp only [zero, sum_const_zero] at cap
  exact le_antisymm ((single_le_sum (f := fun j => y (j, ∅))
    (fun j _ => h.nonneg _) (mem_univ i)).trans cap) (h.nonneg _)

end
end Vohra.Partitions
