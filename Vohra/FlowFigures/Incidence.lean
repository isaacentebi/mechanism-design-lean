module

public import Vohra.Network.Duality
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Page 28. Each column represents one directed arc. These formulas
translate the book's arc vectors and incidence matrices into the flow
tables used by the general results in Chapter 3. -/

namespace Vohra.FlowFigures
open Network Network.Flow Finset
noncomputable section

variable {V : Type} [DecidableEq V] {n : ℕ}

def matrix (e : Fin n → V × V) : Matrix V (Fin n) ℝ :=
  Matrix.of fun i a => demand (e a).1 (e a).2 i

def table (e : Fin n → V × V) (z : Fin n → ℝ) : Flow V :=
  ∑ a, z a • pulse (e a).1 (e a).2

def entries (e : Fin n → V × V) (x : Flow V) : Fin n → ℝ :=
  fun a => x (e a).1 (e a).2

def OnArcs (e : Fin n → V × V) (x : Flow V) :=
  ∀ i j, (∀ a, e a ≠ (i,j)) → x i j = 0

variable {e : Fin n → V × V} {x : Flow V} {z : Fin n → ℝ}

/-- The flow from one vertex to another sums exactly the quantities of the columns with
that ordered pair. -/
theorem table_apply (e : Fin n → V × V) (z : Fin n → ℝ) (i j : V) :
    table e z i j = ∑ a, if e a = (i,j) then z a else 0 := by
  simp only [table, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pulse]
  apply sum_congr rfl
  intro a _
  simp [Prod.ext_iff,eq_comm]

/-- Every real arc vector gives a table with zero flow on all missing arcs. -/
theorem onArcs (e : Fin n → V × V) (z : Fin n → ℝ) : OnArcs e (table e z) := by
  intro i j h
  simp [table_apply,h]

/-- When no ordered pair occurs twice, looking up an arc in the table recovers its vector
entry. -/
theorem read_entry (he : Function.Injective e) (z : Fin n → ℝ) (a : Fin n) :
    table e z (e a).1 (e a).2 = z a := by
  simp [table_apply,he.eq_iff]

/-- For a finite list of distinct ordered pairs, reading the listed entries and rebuilding
the table recovers any real flow table with zero flow on all unlisted pairs. -/
theorem table_entries (he : Function.Injective e) (hx : OnArcs e x) :
    table e (entries e x) = x := by
  funext i j
  by_cases h : ∃ a, e a = (i,j)
  · obtain ⟨a,ha⟩ := h
    simpa [entries,ha] using read_entry he (entries e x) a
  · have hh := not_exists.mp h
    rw [onArcs e _ i j hh,hx i j hh]

/-- For distinct ordered arcs the table is nonnegative exactly when its vector is
nonnegative. -/
theorem table_nonneg (he : Function.Injective e) : 0 ≤ table e z ↔ 0 ≤ z := by
  constructor
  · intro h a
    simpa [read_entry he] using h (e a).1 (e a).2
  · intro h i j
    rw [table_apply]
    apply sum_nonneg
    intro a _
    split
    · exact h a
    · exact le_rfl

variable [Fintype V]

omit [DecidableEq V] in
private theorem balance_sum (f : Fin n → Flow V) (s : Finset (Fin n)) :
    balance (∑ a ∈ s, f a) = ∑ a ∈ s, balance (f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h,sum_insert h,balance_add,ih]

/-- In a finite directed network, multiplying the vertex–arc incidence matrix by any real
vector of arc flows gives inflow minus outflow at every vertex, with repeated columns
counted separately. -/
theorem balance_table (e : Fin n → V × V) (z : Fin n → ℝ) :
    balance (table e z) = (matrix e).mulVec z := by
  unfold table
  rw [balance_sum]
  funext i
  simp [balance_smul,balance_pulse,Finset.sum_apply,Matrix.mulVec,dotProduct,matrix,mul_comm]

omit [DecidableEq V] in
private theorem expense_sum (w : Flow V) (f : Fin n → Flow V) (s : Finset (Fin n)) :
    expense w (∑ a ∈ s, f a) = ∑ a ∈ s, expense w (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [expense]
  | @insert a s h ih => rw [sum_insert h,sum_insert h,expense_add,ih]

/-- For any finite list of directed arcs on a finite vertex set and one real cost per
ordered pair, the sum of each arc’s real flow times its cost equals the cost of the flow
table obtained by adding quantities with the same endpoints. -/
theorem expense_table (w : Flow V) (e : Fin n → V × V) (z : Fin n → ℝ) :
    expense w (table e z) = dotProduct (entries e w) z := by
  unfold table
  rw [expense_sum]
  apply sum_congr rfl
  intro a _
  rw [expense_smul]
  simp [entries,expense,pulse,ite_and,mul_comm]

end
end Vohra.FlowFigures
