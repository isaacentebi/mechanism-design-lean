module

public import Vohra.Network.Balance
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Vohra.Network.Assignment
open Flow Finset
noncomputable section

variable {W J : Type} [Fintype W] [Fintype J]

def net (x : W → J → ℝ) : Flow (W ⊕ J)
  | .inl i, .inr j => x i j
  | _, _ => 0

def needs : W ⊕ J → ℝ
  | .inl _ => -1
  | .inr _ => 1

variable {x : W → J → ℝ}

/-- With finite sets of workers and jobs and real flows only from workers to jobs, the
balances for unit supplies and unit demands hold exactly when every row and column of the
flow table sums to one. -/
theorem balanced :
    balance (net x) = needs ↔ (∀ w, ∑ j, x w j = 1) ∧ (∀ j, ∑ w, x w j = 1) := by
  constructor
  · intro h
    exact ⟨fun w => by simpa [balance, Fintype.sum_sum_type, net, needs] using congrFun h (.inl w),
      fun j => by simpa [balance, Fintype.sum_sum_type, net, needs] using congrFun h (.inr j)⟩
  rintro ⟨rows,cols⟩
  funext k
  cases k <;> simp [balance, Fintype.sum_sum_type, net, needs, rows, cols]

private theorem one_entry {A : Type} [Fintype A] {f : A → ℝ}
    (bin : ∀ a, f a = 0 ∨ f a = 1) (total : ∑ a, f a = 1) : ∃! a, f a = 1 := by
  classical
  have eq (a : A) : f a = if f a = 1 then 1 else 0 := by
    rcases bin a with h|h <;> simp [h]
  have c : (↑(univ.filter fun a => f a = 1).card : ℝ) = 1 := by
    calc
      _ = ∑ a, if f a = 1 then (1:ℝ) else 0 := by simp
      _ = ∑ a, f a := sum_congr rfl fun a _ => (eq a).symm
      _ = 1 := total
  have cc : (univ.filter fun a => f a = 1).card = 1 := by exact_mod_cast c
  simpa using card_eq_one_iff_existsUnique.mp cc

/-- In Example 2, if each of finitely many workers supplies one unit, each of finitely many
jobs demands one and only worker-to-job arcs carry flow, an integer flow meeting these
balances with each entry between zero and one pairs each worker with exactly one job and
vice versa. -/
theorem assignment (h : Feasible (net x) needs 0 (net (fun _ _ => 1)))
    (integer : ∀ i j, ∃ z : ℤ, x i j = z) :
    ∃ e : W ≃ J, ∀ i j, x i j = 1 ↔ e i = j := by
  have bin (i : W) (j : J) : x i j = 0 ∨ x i j = 1 := by
    have low : 0 ≤ x i j := h.2.1 (.inl i) (.inr j)
    have high : x i j ≤ 1 := h.2.2 (.inl i) (.inr j)
    obtain ⟨z,e⟩ := integer i j
    rw [e] at low high ⊢
    have l : 0 ≤ z := by exact_mod_cast low
    have u : z ≤ 1 := by exact_mod_cast high
    rcases (show z = 0 ∨ z = 1 by omega) with hz | hz <;> simp [hz]
  obtain ⟨rows, cols⟩ := balanced.mp h.1
  have row i := one_entry (bin i) (rows i)
  have col j := one_entry (fun i => bin i j) (cols j)
  choose w hw using fun i => (row i).exists
  choose v hv using fun j => (col j).exists
  let e : W ≃ J := ⟨w, v, fun i => (col (w i)).unique (hv _) (hw i),
    fun j => (row (v j)).unique (hw _) (hv j)⟩
  refine ⟨e, fun i j => ⟨fun k => (row i).unique (hw i) k, ?_⟩⟩
  rintro rfl
  exact hw i

/-- For finite sets of workers and jobs with every worker-to-job arc available, any
one-to-one matching covering both sets yields a feasible integer flow for unit supplies,
demands and capacities by sending one unit on matched pairs and zero elsewhere. -/
theorem from_assignment [DecidableEq J] (e : W ≃ J) :
    let y (i : W) (j : J) := if e i = j then (1:ℝ) else 0
    Feasible (net y) needs 0 (net (fun _ _ => 1)) ∧ ∀ i j, ∃ z : ℤ, y i j = z := by
  intro y
  refine ⟨⟨balanced.mpr ⟨fun i => by simp [y], fun j => ?_⟩, ?_, ?_⟩, ?_⟩
  · simp [y, card_eq_one_iff_existsUnique]
    exact ⟨e.symm j, e.apply_symm_apply j, fun i h => e.injective (h.trans (e.apply_symm_apply j).symm)⟩
  · rintro (i|j) (k|l) <;> simp [net,y]
    split <;> simp
  · rintro (i|j) (k|l) <;> simp [net,y]
    split <;> simp
  · intro i j
    unfold y
    split
    · exact ⟨1,by simp⟩
    exact ⟨0,by simp⟩

end
end Vohra.Network.Assignment
