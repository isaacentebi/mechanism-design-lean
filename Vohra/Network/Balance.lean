module

public import Vohra.Network.Flow

@[expose] public section

namespace Vohra.Network.Flow
open Finset
noncomputable section

variable {V : Type} [Fintype V] {x : Flow V} {b : V → ℝ}

/-- In a finite directed network where real inflow minus outflow equals net demand at each
vertex, total supply at vertices with negative net demand equals total demand at vertices
with positive net demand. -/
theorem supply_demand (h : balance x = b) :
    ∑ i with b i < 0, -b i = ∑ i with 0 < b i, b i := by
  have zero := sum_balance x
  rw [h] at zero
  have eq : ∑ i, b i =
      (∑ i with 0 < b i, b i) - (∑ i with b i < 0, -b i) := by
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    split_ifs <;> linarith
  exact (sub_eq_zero.mp (eq.symm.trans zero)).symm

/-- For real flows on a finite directed network with net demands summing to zero, if inflow
minus outflow equals net demand at every vertex except possibly one, it does so at the
remaining vertex as well. -/
theorem redundant (h : ∑ i, b i = 0) (v : V)
    (rest : ∀ i, i ≠ v → balance x i = b i) : balance x v = b v := by
  classical
  have a := sum_erase_add _ (balance x) (mem_univ v)
  have c := sum_erase_add _ b (mem_univ v)
  rw [sum_balance] at a
  rw [h] at c
  have u : ∑ i ∈ univ.erase v, balance x i = ∑ i ∈ univ.erase v, b i :=
    sum_congr rfl fun i hi => rest i (mem_erase.mp hi).1
  linarith

/-- For real flows with finite lower and upper bounds and linear arc costs on a finite
directed network, subtracting each lower bound from its flow and capacity and subtracting
the lower bounds’ net inflows from demand preserves feasibility in both directions and
reduces cost by the cost of the lower bounds. -/
theorem lower_bounds (lo hi w : Flow V) :
    (Feasible x b lo hi ↔ Feasible (x - lo) (b - balance lo) 0 (hi - lo)) ∧
    expense w x = expense w (x - lo) + expense w lo := by
  constructor
  · simp [Feasible, balance_sub]
    intro _
    exact ⟨fun h => ⟨fun i j => sub_nonneg.mpr (h.1 i j), fun i j => (sub_le_sub_iff_right (lo i j)).mpr (h.2 i j)⟩,
      fun h => ⟨fun i j => sub_nonneg.mp (h.1 i j), fun i j => (sub_le_sub_iff_right (lo i j)).mp (h.2 i j)⟩⟩
  · rw [← expense_add, sub_add_cancel]

end
end Vohra.Network.Flow
