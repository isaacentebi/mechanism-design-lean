module

public import Vohra.CapacityMore.Adjustment
public import Vohra.LP.Duality

@[expose] public section

/-! Page 158. Dualize just the interim order constraints. The free
supply and capacity constraints then separate by profile. The program
uses the sum of all bidders' interim quantities, which suffices for
an anonymous rule under a common law. -/

namespace Vohra.Capacity.Ironing
open Finset Border LP
open Optimal (Prior Rule)
noncomputable section

variable {I : Type} {r k : ℕ}

private abbrev Cell (I : Type) (r k : ℕ) := (I → Bid r k) × I
private abbrev Resource (I : Type) (r k : ℕ) := (I → Bid r k) ⊕ Cell I r k
private abbrev Row (I : Type) (r k : ℕ) := Resource I r k ⊕ Pair r k

private def limit (Q : ℝ) : Resource I r k → ℝ
  | .inl _ => Q
  | .inr z => level (z.1 z.2).2

private def rhs (Q : ℝ) : Row I r k → ℝ := Sum.elim (limit Q) (fun _ => 0)

private def rule (x : Cell I r k → ℝ) : Rule I (Bid r k) := fun b i => x (b,i)

variable [Fintype I] [DecidableEq I]

private def cost (F : Prior I (Bid r k)) (v : Menu r k) (z : Cell I r k) :=
  F.prob z.1 * v (z.1 z.2)

private def resource : Resource I r k → Cell I r k → ℝ
  | .inl b, z => if z.1 = b then 1 else 0
  | .inr c, z => if z = c then 1 else 0

private def matrix (F : Prior I (Bid r k)) (f : Menu r k) :
    Row I r k → Cell I r k → ℝ := Sum.elim resource (fun e => cost F (gap f e))

variable {F : Prior I (Bid r k)} {f v : Menu r k} {Q : ℝ}

private theorem cost_eq (F : Prior I (Bid r k)) (v : Menu r k) (x : Cell I r k → ℝ) :
    dot (cost F v) x = objective F v (rule x) := by
  simp only [dot, cost, Fintype.sum_prod_type, objective, Optimal.Prior.weighted, rule,
    mul_sum, mul_assoc]

private theorem resource_iff (x : Cell I r k → ℝ) :
    Primal resource (limit Q) x ↔ Feasible Q (rule x) := by
  have cap (c : Cell I r k) : ∑ z, resource (.inr c) z * x z = x c := by
    simp [resource, ite_mul]
  have supply (b : I → Bid r k) :
      ∑ z, resource (.inl b) z * x z = ∑ i, rule x b i := by
    rw [Fintype.sum_prod_type_right]
    simp [resource, rule, ite_mul]
  constructor
  · rintro ⟨hn,h⟩ b
    exact ⟨fun i => ⟨hn _, (cap (b,i)).symm.trans_le (h (.inr (b,i)))⟩,
      (supply b).symm.trans_le (h (.inl b))⟩
  intro h
  refine ⟨fun z => ((h z.1).1 z.2).1,?_⟩
  rintro (b|c)
  · exact (supply b).trans_le (h b).2
  exact (cap c).trans_le ((h c.1).1 c.2).2

private theorem dual_nonempty (F : Prior I (Bid r k)) (f v : Menu r k) :
    ∃ y, Dual (matrix F f) (cost F v) y := by
  let y : Row I r k → ℝ := Sum.elim (Sum.elim (fun _ => 0) (fun z => max (cost F v z) 0))
    (fun _ => 0)
  refine ⟨y,?_,fun z => ?_⟩
  · rintro ((b|c)|e)
    · exact le_rfl
    · exact le_max_right _ _
    exact le_rfl
  simp [y, Fintype.sum_sum_type, matrix, resource, mul_ite]

private theorem remove_order {y : Row I r k → ℝ}
    (hy : Dual (matrix F f) (cost F v) y) :
    Dual resource (cost F (adjusted f v (fun e => y (.inr e)))) (fun c => y (.inl c)) := by
  refine ⟨fun _ => hy.1 _,fun z => ?_⟩
  have h := hy.2 z
  rw [Fintype.sum_sum_type] at h
  simp only [matrix, Sum.elim_inl, Sum.elim_inr] at h
  have e : cost F (adjusted f v (fun e => y (.inr e))) z =
      cost F v z - ∑ e, y (.inr e) * cost F (gap f e) z := by
    simp only [cost, adjusted, mul_sub, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [e]
  exact sub_le_iff_le_add.mpr h

variable [Nonempty I]

private theorem program_iff (law : Common F f) (x : Cell I r k → ℝ) :
    Primal (matrix F f) (rhs Q) x ↔ Feasible Q (rule x) ∧ Monotone (total F (rule x)) := by
  have h (e : Pair r k) : (∑ z, matrix F f (.inr e) z * x z) ≤ rhs (I := I) Q (.inr e) ↔
      total F (rule x) e.val.1 ≤ total F (rule x) e.val.2 := by
    change dot (cost F (gap f e)) x ≤ 0 ↔ _
    rw [cost_eq, objective_gap law, sub_nonpos]
  rw [← resource_iff]
  constructor
  · rintro ⟨hn,hx⟩
    exact ⟨⟨hn, fun c => hx (.inl c)⟩, fun s t e => (h ⟨(s,t),e⟩).mp (hx (.inr _))⟩
  rintro ⟨⟨hn,hx⟩,hm⟩
  refine ⟨hn,?_⟩
  rintro (c|e)
  · exact hx c
  exact (h e).mpr (hm e.property)

/-- For finite i.i.d. full-support type draws, nonnegative divisible supply and arbitrary unit scores, some nonnegative transfers on comparable types support a feasible allocation maximizing adjusted surplus without the interim order constraints, while its aggregate interim quantities are monotone and equal at every positively weighted pair. -/
theorem transfers (law : Common F f) (hq : 0 ≤ Q) (v : Menu r k) :
    ∃ (m : Pair r k → ℝ) (x : Rule I (Bid r k)), 0 ≤ m ∧ Feasible Q x ∧
      Monotone (total F x) ∧ pools m (total F x) ∧
      ∀ y, Feasible Q y → objective F (adjusted f v m) y ≤ objective F (adjusted f v m) x := by
  have hp : ∃ x, Primal (matrix F f) (rhs Q) x := by
    refine ⟨0,fun _ => le_rfl,?_⟩
    rintro ((b|c)|e) <;> simp [rhs,limit,hq,(level_pos _).le]
  obtain ⟨z,u,hz,hu,eq⟩ := strong hp (dual_nonempty F f v)
  obtain ⟨hf,hm⟩ := (program_iff law z).mp hz
  let m := fun e => u (.inr e)
  have hn : 0 ≤ m := fun _ => hu.1 _
  have bound (y : Rule I (Bid r k)) (hy : Feasible Q y) :
      objective F (adjusted f v m) y ≤ objective F v (rule z) := by
    have l := weak ((resource_iff (Function.uncurry y)).mpr hy) (remove_order hu)
    have eqrule : rule (Function.uncurry y) = y := by funext a b; rfl
    rw [cost_eq,eqrule] at l
    rw [← cost_eq, eq]
    simpa only [dot, Fintype.sum_sum_type, rhs, Sum.elim_inl, Sum.elim_inr, zero_mul,
      sum_const_zero, add_zero, m] using l
  obtain ⟨le,tight⟩ := objective_bound law hn v hm
  exact ⟨m,rule z,hn,hf,hm,tight.mp (le_antisymm (bound _ hf) le),
    fun y hy => (bound y hy).trans le⟩

end
end Vohra.Capacity.Ironing
