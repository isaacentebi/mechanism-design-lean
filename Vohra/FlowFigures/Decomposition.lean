module

public import Vohra.Network.Decomposition

@[expose] public section

/-! The sum over path and cycle costs used on pages 33–34 follows
directly from the finite shipment representation of Section 3.3. -/

namespace Vohra.FlowFigures
open Network Network.Flow
attribute [local instance] complete
noncomputable section

variable {V : Type} [DecidableEq V]

/-- Every shipment with positive weight in a finite decomposition uses only
arcs with positive total flow. -/
theorem supported_shipment {l : List (Shipment V)} {q : Shipment V} (h : q ∈ l) :
    Supported (assemble l) q.path := by
  intro i j hp
  induction l with
  | nil => simp at h
  | cons a l ih =>
    change 0 < a.amount * incidence a.path i j + assemble l i j
    rcases List.mem_cons.mp h with rfl | h
    · exact add_pos_of_pos_of_nonneg (mul_pos q.positive hp) (assemble_nn _ i j)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg a.positive.le (inc_nn _ _ _)) (ih h)

variable [Fintype V]

/-- In a finite directed network with a real unit cost per ordered pair, the total cost of
any finite list of positive real shipments equals the sum of each amount times its walk
cost, counting every traversal. -/
theorem expense_assemble (w : Flow V) (l : List (Shipment V)) :
    expense w (assemble l) = (l.map fun q => q.amount * cost w q.path).sum := by
  induction l with
  | nil => simp [assemble,expense]
  | cons a l ih =>
    change expense w (a.amount • incidence a.path + assemble l) = _
    rw [expense_add,expense_smul,expense_inc,ih]
    simp

/-- In a finite directed network with arbitrary real unit costs per ordered pair, any
nonnegative real flow splits into finitely many positive shipments on simple
supply-to-demand paths and simple cycles using only its positive arcs, preserving balances
and total cost. -/
theorem decompose_expense (w f : Flow V) (hf : 0 ≤ f) :
    ∃ l : List (Shipment V), assemble l = f ∧ net l = balance f ∧
      (∀ q ∈ l, Piece (balance f) q.path ∧ Supported f q.path) ∧
      expense w f = (l.map fun q => q.amount * cost w q.path).sum := by
  obtain ⟨l,h,hn,hp⟩ := decomposition hf
  refine ⟨l,h,hn,fun q hq => ⟨hp q hq,?_⟩,?_⟩
  · rw [← h]
    exact supported_shipment hq
  · rw [← h,expense_assemble]

end
end Vohra.FlowFigures
