module

public import Vohra.Partitions.Gap

@[expose] public section

/-! Section 5.2, pp. 83–86. A mixture over assignments induces a
mixture over partitions by grouping assignments with the same blocks.
The converse may fail even at submodular integer values. -/

namespace Vohra.Partitions
open Finset Items Efficiency.Packages
noncomputable section

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {v : I → Val G}

/-- For finite buyers and goods, a zero-one CAP1 allocation extends to
integer CAP2 exactly when it uses no empty-bundle columns. -/
theorem integer_projection {y : I × Finset G → ℝ} (bit : Binary y) :
    (∃ z, Feasible y z ∧ Binary z) ↔ Fractional y ∧ ∀ i, y (i,∅) = 0 := by
  constructor
  · rintro ⟨_,h,_⟩
    exact ⟨h.cap1,h.empty⟩
  · rintro ⟨h,none⟩
    obtain ⟨a,gets⟩ := recover h bit
    have eq : y = sold a := by
      funext k
      rcases k with ⟨i,b⟩
      by_cases e : b = ∅
      · simp [sold,e,none]
      · simp only [sold,e,ite_false,gets i b e]
    rw [eq]
    exact ⟨_,lift_assignment a,point_binary _⟩

def nonemptyBids (y : I → Finset G → ℝ) (k : I × Finset G) :=
  if k.2 = ∅ then 0 else y k.1 k.2

def distribution (δ : Assignment I G → ℝ) (σ : Partition G) :=
  ∑ a, point (blocks a) σ * δ a

private theorem distribution_supply (δ : Assignment I G → ℝ) (b : Finset G) :
    (∑ σ : Partition G, if b ∈ σ.val then distribution δ σ else 0) =
      ∑ a, (if b ∈ (blocks a).val then 1 else 0) * δ a := by
  rw [← sum_filter]
  unfold distribution
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_mul, sum_filter, point_supply]

/-- For finitely many buyers and goods with real bundle values and zero value for nothing, if
nonnegative weights totaling at most one on whole assignments with unsold goods allowed cover
each buyer’s nonnegative bundle quantities totaling at most one, grouping those assignments by
partition and dropping empty bundles preserves welfare and satisfies CAP2. -/
theorem cap3_projection (empty : ∀ i, v i ∅ = 0) {y : I → Finset G → ℝ}
    {δ : Assignment I G → ℝ} (h : Relaxation held y δ) :
    Feasible (nonemptyBids y) (distribution δ) ∧
      LP.dot (worth v) (nonemptyBids y) = objective v y := by
  have nn (σ : Partition G) : 0 ≤ distribution δ σ := by
    refine sum_nonneg fun a _ => mul_nonneg ?_ (h.mass a)
    rcases point_binary (blocks a) σ with e | e <;> simp [e]
  refine ⟨⟨fun k => ?_, nn, fun i => ?_, fun b => ?_, ?_⟩, ?_⟩
  · unfold nonemptyBids
    split
    · exact le_rfl
    · exact h.qty _ _
  · refine (sum_le_sum ?_).trans (h.unit i)
    intro b _
    unfold nonemptyBids
    split
    · exact h.qty _ _
    · exact le_rfl
  · by_cases e : b = ∅
    · simp [nonemptyBids,e,show ∀ σ : Partition G, ∅ ∉ σ.val from fun σ => σ.property.1]
    simp only [nonemptyBids,e,ite_false,distribution_supply]
    refine (sum_le_sum fun i _ => h.capacity i b).trans ?_
    rw [sum_comm]
    apply sum_le_sum
    intro a _
    have bound := (lift_assignment a).capacity b
    rw [point_supply] at bound
    simpa only [sold, e, ite_false, certain, sum_mul, ite_mul, one_mul, zero_mul]
      using mul_le_mul_of_nonneg_right bound (h.mass a)
  · unfold distribution
    rw [sum_comm]
    simpa [point,ite_mul] using h.total
  · rw [LP.dot, Fintype.sum_prod_type, objective]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro b _
    by_cases e : b = ∅ <;> simp [nonemptyBids,worth,e,empty]

/-- No mixture of partitions supplies the three half-pairs that
fractional CAP1 permits in the three-good example. -/
theorem Triangle.no_partition : ¬∃ z, Feasible Triangle.half z := by
  rintro ⟨z,h⟩
  have le := le_Z₂ Triangle.v h
  rw [Triangle.half_welfare, Triangle.gap.2.2.1] at le
  norm_num at le

/-- No lottery over whole assignments can supply the fractional row
and column purchases of the four-good submodular example. -/
theorem Crossing.no_assignment :
    ¬∃ δ, Relaxation held (fun i b => Crossing.half (i,b)) δ := by
  rintro ⟨δ,h⟩
  have le := relaxation_le Crossing.standard.nonneg h
  have eq := Crossing.fractional_welfare
  rw [LP.dot, Fintype.sum_prod_type] at eq
  have val : objective Crossing.v (fun i b => Crossing.half (i,b)) = 8 := eq
  rw [val,Crossing.whole] at le
  norm_num at le

namespace Crossing

/-- For the two buyers in the square, a personalized CAP3 dual attains
seven and every common price schedule misses this target even if seller
revenue is tested only on assignments to the two actual buyers. -/
theorem personalized_only :
    Optimal held Crossing.v 0 7 Crossing.v ∧
      ¬∃ u r p, Optimal held Crossing.v u r (fun _ => p) := by
  constructor
  · rw [optimal_iff standard.nonneg, ← whole]
    exact ⟨full_prices held standard.nonneg, by simp⟩
  · rintro ⟨u,r,p,opt⟩
    obtain ⟨d,e⟩ := (optimal_iff standard.nonneg).mp opt
    let sell (i : Bool) : Assignment Bool Good := fun x => some (if i then x.1 else x.2)
    have bundles : ∀ i j, held (sell i) j = pair i j := by unfold sell; decide
    have bound (i : Bool) : 8 ≤ r + 2 * u i := by
      have l := d.cover i (pair i true)
      have h := d.cover i (pair i false)
      have rev := d.revenue (sell i)
      rw [favorite] at l h
      simp only [Fintype.sum_bool,bundles] at rev
      linarith
    rw [whole,Fintype.sum_bool] at e
    linarith [bound true,bound false]

end Crossing
end
end Vohra.Partitions
