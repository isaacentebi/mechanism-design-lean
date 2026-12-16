module

public import Vohra.Partitions.Integer

@[expose] public section

/-! Section 5.2, pp. 84–85. The matrix includes the negative supply
coefficients of the partition columns. Each bundle row has zero right-hand
side, so its anonymous price does not appear in the dual objective. -/

namespace Vohra.Partitions
open Finset Items
noncomputable section

abbrev Row (I G : Type) := I ⊕ Option (Finset G)
abbrev Column (I G : Type) [DecidableEq G] := (I × Finset G) ⊕ Partition G

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

def matrix : Row I G → Column I G → ℝ
  | .inl i, .inl (j, _) => if i = j then 1 else 0
  | .inl _, .inr _ => 0
  | .inr none, .inl _ => 0
  | .inr none, .inr _ => 1
  | .inr (some b), .inl (_, c) => if b = c then 1 else 0
  | .inr (some b), .inr σ => if b ∈ σ.val then -1 else 0

def rhs : Row I G → ℝ
  | .inl _ => 1
  | .inr none => 1
  | .inr (some _) => 0

def bids (v : I → Val G) : Column I G → ℝ := Sum.elim (worth v) 0

def quote (u : I → ℝ) (r : ℝ) (p : Val G) : Row I G → ℝ
  | .inl i => u i
  | .inr none => r
  | .inr (some b) => p b

/-- All buyers face one price for each bundle, and the seller's revenue
bound covers the total price of every partition of the goods. -/
structure Dual (v : I → Val G) (u : I → ℝ) (r : ℝ) (p : Val G) : Prop where
  buyers : 0 ≤ u
  seller : 0 ≤ r
  prices : 0 ≤ p
  cover : ∀ i b, v i b - p b ≤ u i
  revenue : ∀ σ : Partition G, ∑ b ∈ σ.val, p b ≤ r

variable {v : I → Val G} {y : I × Finset G → ℝ} {z : Partition G → ℝ}
  {u : I → ℝ} {r : ℝ} {p : Val G}

/-- For finite buyers and goods the matrix inequalities are exactly
the three families of relaxed CAP2 constraints and nonnegativity. -/
theorem primal_iff {q : Column I G → ℝ} :
    LP.Primal matrix rhs q ↔ Feasible (fun k => q (.inl k)) (fun σ => q (.inr σ)) := by
  have buyer (i : I) : ∑ k, matrix (.inl i) k * q k = ∑ b, q (.inl (i,b)) := by
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, matrix, ite_mul]
    rw [sum_comm]
    simp
  have supply (b : Finset G) : ∑ k, matrix (.inr (some b)) k * q k =
      (∑ i, q (.inl (i,b))) - ∑ σ : Partition G, if b ∈ σ.val then q (.inr σ) else 0 := by
    have e (σ : Partition G) : matrix (I := I) (.inr (some b)) (.inr σ) * q (.inr σ) =
        -(if b ∈ σ.val then q (.inr σ) else 0) := by
      by_cases k : b ∈ σ.val <;> simp [matrix, k]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [e, sum_neg_distrib]
    simp [matrix, ite_mul, sub_eq_add_neg]
  have total : ∑ k, matrix (.inr none) k * q k = ∑ σ, q (.inr σ) := by
    simp [Fintype.sum_sum_type, matrix]
  constructor
  · rintro ⟨nn, h⟩
    refine ⟨fun _ => nn _, fun _ => nn _, fun i => (buyer i).symm.trans_le (h _),
      fun b => sub_nonpos.mp ((supply b).symm.trans_le (h _)), total.symm.trans_le (h _)⟩
  · intro h
    constructor
    · rintro (k|σ)
      · exact h.nonneg k
      · exact h.weights σ
    · rintro (i|_|b)
      · exact (buyer i).trans_le (h.buyers i)
      · exact total.trans_le h.total
      · exact (supply b).trans_le (sub_nonpos.mpr (h.capacity b))

/-- For finite buyers and goods the matrix dual requires a nonnegative
surplus bound per buyer and a revenue bound covering every partition
at the same nonnegative bundle prices for all buyers. -/
theorem dual_iff {a : Row I G → ℝ} :
    LP.Dual matrix (bids v) a ↔
      Dual v (fun i => a (.inl i)) (a (.inr none)) (fun b => a (.inr (some b))) := by
  have buyer (i : I) (b : Finset G) : ∑ t, a t * matrix t (.inl (i,b)) =
      a (.inl i) + a (.inr (some b)) := by
    simp [Fintype.sum_sum_type, Fintype.sum_option, matrix, mul_ite]
  have seller (σ : Partition G) : ∑ t, a t * matrix t (.inr σ) =
      a (.inr none) - ∑ b ∈ σ.val, a (.inr (some b)) := by
    have e (b : Finset G) : a (.inr (some b)) * matrix (I := I) (.inr (some b)) (.inr σ) =
        -(if b ∈ σ.val then a (.inr (some b)) else 0) := by
      by_cases k : b ∈ σ.val <;> simp [matrix, k]
    rw [Fintype.sum_sum_type, Fintype.sum_option]
    simp only [e, sum_neg_distrib, sum_ite_mem, univ_inter]
    simp [matrix, sub_eq_add_neg]
  constructor
  · rintro ⟨nn,h⟩
    exact ⟨fun _ => nn _, nn _, fun _ => nn _,
      fun i b => sub_le_iff_le_add.mpr ((h _).trans_eq (buyer i b)),
      fun σ => sub_nonneg.mp ((h _).trans_eq (seller σ))⟩
  · intro h
    constructor
    · rintro (i|_|b)
      · exact h.buyers i
      · exact h.seller
      · exact h.prices b
    · rintro (⟨i,b⟩|σ)
      · rw [buyer]
        exact sub_le_iff_le_add.mp (h.cover i b)
      · rw [seller]
        exact sub_nonneg.mpr (h.revenue σ)

omit [DecidableEq I] in
/-- For finite buyers and goods, the CAP2 objective at any real quantities equals the total
value of buyer allocations because the partition weights contribute zero. -/
theorem primal_cost (q : Column I G → ℝ) :
    LP.dot (bids v) q = LP.dot (worth v) (fun k => q (.inl k)) := by
  simp [LP.dot, bids, Fintype.sum_sum_type]

omit [DecidableEq I] [DecidableEq G] in
/-- For finite buyers and goods, the CAP2 dual objective at any real row values equals the sum
of the buyer entries plus the seller entry. -/
theorem dual_cost (a : Row I G → ℝ) :
    LP.dot rhs a = (∑ i, a (.inl i)) + a (.inr none) := by
  simp [LP.dot, rhs, Fintype.sum_sum_type, Fintype.sum_option]

/-- In a finite market with real bundle values, the welfare of any feasible fractional CAP2
allocation cannot exceed the sum of the buyer surplus bounds and seller revenue bound in any
feasible CAP2 dual. -/
theorem weak (h : Feasible y z) (d : Dual v u r p) :
    LP.dot (worth v) y ≤ (∑ i, u i) + r := by
  have le := LP.weak ((primal_iff (q := Sum.elim y z)).mpr h)
    ((dual_iff (a := quote u r p)).mpr d)
  rw [primal_cost, dual_cost] at le
  exact le

omit [Fintype I] [DecidableEq I] in
/-- For finitely many goods and arbitrary real bundle values, zero bundle prices and zero
seller revenue give a feasible CAP2 dual when each buyer’s surplus bound is the larger of zero
and their best bundle value. -/
theorem free_dual (v : I → Val G) : Dual v (fun i => max 0 (indirect (v i) 0)) 0 0 := by
  refine ⟨fun i => le_max_left _ _, le_rfl, le_rfl, ?_, by simp⟩
  intro i b
  simpa [net] using (net_le (v i) 0 b).trans (le_max_right 0 _)

/-- For finitely many buyers and goods with real bundle values, when nonnegative quantities
total at most one per buyer and each bundle’s supply is covered by nonnegative partition weights
totaling at most one, maximum welfare equals the minimum sum of nonnegative bounds on buyers’
net values and the seller’s partition receipts at common nonnegative bundle prices. -/
theorem strong (v : I → Val G) :
    ∃ y z u r p, Feasible y z ∧ Dual v u r p ∧ LP.dot (worth v) y = (∑ i, u i) + r := by
  have ok : ∃ q : Column I G → ℝ, LP.Primal matrix rhs q := by
    refine ⟨0, le_rfl, ?_⟩
    rintro (i|_|b) <;> simp [rhs]
  have d := (dual_iff (v := v) (a := quote (fun i => max 0 (indirect (v i) 0)) 0 0)).mpr (free_dual v)
  obtain ⟨q,a,hq,ha,e⟩ := LP.strong ok ⟨_,d⟩
  rw [primal_cost, dual_cost] at e
  exact ⟨_,_,_,_,_,primal_iff.mp hq,dual_iff.mp ha,e⟩

end
end Vohra.Partitions
