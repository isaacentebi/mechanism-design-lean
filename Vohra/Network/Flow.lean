module

public import Vohra.Network.Finite
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Chapter 3.2–3.3. A missing arc has zero flow. Positive-support paths therefore
respect any given arc set. We count repeated traversals of an arc with multiplicity. -/

namespace Vohra.Network
open Quiver Finset

/-- All ordered pairs are allowed as potential arcs. -/
abbrev complete (V : Type) : Quiver V := ⟨fun _ _ => Unit⟩
attribute [local instance] complete
abbrev Route {V : Type} (s t : V) := @Path V (complete V) s t

theorem connected_complete (V : Type) : Connected V :=
  fun _ _ => ⟨.cons .nil ()⟩

abbrev Flow (V : Type) := V → V → ℝ

namespace Flow
noncomputable section
variable {V : Type} [DecidableEq V] {s t a b : V}

def pulse (a b : V) : Flow V := fun i j => if i = a ∧ j = b then 1 else 0

def incidence (p : Route s t) : Flow V := fun i j => cost (fun a b => pulse a b i j) p

@[simp] theorem inc_nil (i : V) : incidence (Path.nil : Route i i) = 0 := by
  funext a b
  simp [incidence]

@[simp] theorem inc_cons (p : Route s a) (e : a ⟶ b) :
    incidence (p.cons e) = incidence p + pulse a b := by
  funext i j
  simp [incidence]

theorem inc_comp (p : Route s a) (q : Route a t) :
    incidence (p.comp q) = incidence p + incidence q := by
  funext i j
  simp [incidence]

theorem inc_nn (p : Route s t) (i j : V) : 0 ≤ incidence p i j := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [inc_cons]
    exact add_nonneg ih (by unfold pulse; split <;> simp)

theorem last_pos (p : Route s a) (e : a ⟶ b) : 0 < incidence (p.cons e) a b := by
  rw [inc_cons]
  simpa [pulse] using add_pos_of_nonneg_of_pos (inc_nn p a b) (by exact zero_lt_one : (0 : ℝ) < 1)

theorem inc_zero_of_notMem (p : Route s t) (i j : V) (hj : j ∉ p.vertices) :
    incidence p i j = 0 := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Path.mem_vertices_cons, not_or] at hj
    simp [ih hj.1, pulse, hj.2]

theorem inc_binary (p : Route s t) (hn : p.vertices.Nodup) (i j : V) :
    incidence p i j = 0 ∨ incidence p i j = 1 := by
  induction p with
  | nil => simp
  | @cons a b p e ih =>
    rw [Path.vertices_cons, List.nodup_concat] at hn
    by_cases h : i = a ∧ j = b
    · have h0 := inc_zero_of_notMem p i j (by rw [h.2]; exact hn.1)
      rcases h with ⟨rfl, rfl⟩
      simp [pulse, h0]
    · simpa [pulse, h] using ih hn.2

variable [Fintype V] {x y : Flow V}

def balance (x : Flow V) (i : V) : ℝ := ∑ j, x j i - ∑ j, x i j

def demand (s t : V) (i : V) : ℝ := (if i = t then 1 else 0) - (if i = s then 1 else 0)

def Feasible (x : Flow V) (b : V → ℝ) (lo hi : Flow V) : Prop :=
  balance x = b ∧ lo ≤ x ∧ x ≤ hi

def expense (w x : Flow V) := ∑ i, ∑ j, x i j * w i j

section
omit [DecidableEq V]
@[simp] theorem balance_zero : balance (0 : Flow V) = 0 := by
  funext i
  simp [balance]

theorem balance_add (x y : Flow V) : balance (x + y) = balance x + balance y := by
  funext i
  simp [balance, sum_add_distrib]
  ring

theorem balance_sub (x y : Flow V) : balance (x - y) = balance x - balance y := by
  funext i
  simp [balance, sum_sub_distrib]
  ring

theorem balance_smul (c : ℝ) (x : Flow V) : balance (c • x) = c • balance x := by
  funext i
  simp [balance, mul_sub, mul_sum]

/-- For any real flow on a finite directed network, summing inflow minus outflow over all
vertices gives zero. -/
theorem sum_balance (x : Flow V) : ∑ i, balance x i = 0 := by
  simp only [balance, sum_sub_distrib]
  exact sub_eq_zero.mpr sum_comm

end
theorem balance_pulse (s t : V) : balance (pulse s t) = demand s t := by
  funext i
  simp [balance, demand, pulse, ite_and, sum_ite_irrel]

/-- In a finite directed network, sending one unit on every traversal of a finite walk
subtracts one unit of net inflow at its start and adds one at its end, so the two effects
cancel if it is closed. -/
theorem balance_inc (p : Route s t) : balance (incidence p) = demand s t := by
  induction p with
  | nil => ext; simp [demand]
  | cons p e ih =>
    rw [inc_cons, balance_add, ih, balance_pulse]
    funext i
    simp [demand]

@[simp] theorem balance_cycle (p : Route s s) : balance (incidence p) = 0 := by
  ext
  simp [balance_inc, demand]

/-- For a real flow satisfying all vertex balances and finite arc bounds on a finite
directed network, adding the same real amount per traversal of a closed walk preserves
feasibility whenever the updated flows stay within those bounds. -/
theorem add_cycle {b : V → ℝ} {lo hi : Flow V} (hx : Feasible x b lo hi)
    (p : Route s s) (c : ℝ) (hl : lo ≤ x + c • incidence p) (hu : x + c • incidence p ≤ hi) :
    Feasible (x + c • incidence p) b lo hi := by
  exact ⟨by simp [balance_add, balance_smul, hx.1], hl, hu⟩

section
omit [DecidableEq V]
theorem expense_add (w x y : Flow V) : expense w (x + y) = expense w x + expense w y := by
  simp [expense, add_mul, sum_add_distrib]

theorem expense_smul (w : Flow V) (c : ℝ) (x : Flow V) :
    expense w (c • x) = c * expense w x := by
  simp [expense, mul_sum, mul_assoc]

end
theorem expense_inc (w : Flow V) (p : Route s t) : expense w (incidence p) = cost w p := by
  induction p with
  | nil => simp [expense]
  | cons p e ih =>
    rw [inc_cons, expense_add, ih, cost_cons]
    simp [expense, pulse, ite_and, ite_mul]

omit [DecidableEq V] in
/-- For any nonnegative real flow on a finite directed network, if the rise in real prices
on each used arc is at most its real cost per unit, the sum of each vertex’s price times
its net inflow cannot exceed total flow cost. -/
theorem weak_duality (w : Flow V) (u : V → ℝ) (hx : 0 ≤ x)
    (hu : ∀ i j, 0 < x i j → u j - u i ≤ w i j) :
    ∑ i, balance x i * u i ≤ expense w x := by
  calc
    _ = ∑ i, ∑ j, x i j * (u j - u i) := by
      simp only [balance, sub_mul, sum_mul, mul_sub, sum_sub_distrib]
      rw [sum_comm (f := fun i j => x j i * u i)]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rcases (show 0 ≤ x i j from hx i j).eq_or_lt with hz | hp
      · simp [← hz]
      exact mul_le_mul_of_nonneg_left (hu i j hp) hp.le

end
end Flow
end Vohra.Network
