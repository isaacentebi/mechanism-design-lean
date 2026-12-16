module

public import Vohra.Capacity.Anonymous

@[expose] public section

/-! Page 158. For the monotone program, move objective weight
from a lower type to a higher one. A positive transfer is costless
exactly when the two interim quantities coincide. -/

namespace Vohra.Capacity.Ironing
open Finset Border
open Optimal (Prior Rule)
noncomputable section

abbrev Pair (r k : ℕ) := {e : Bid r k × Bid r k // e.1 ≤ e.2}

variable {I : Type} {r k : ℕ}

def gap (f : Menu r k) (e : Pair r k) (t : Bid r k) : ℝ :=
  (if t = e.val.1 then (f t)⁻¹ else 0) - (if t = e.val.2 then (f t)⁻¹ else 0)

def adjusted (f v : Menu r k) (m : Pair r k → ℝ) (t : Bid r k) :=
  v t - ∑ e, m e * gap f e t

def gain (q : Menu r k) (e : Pair r k) := q e.val.2 - q e.val.1

def pools (m : Pair r k → ℝ) (q : Menu r k) :=
  ∀ e, 0 < m e → q e.val.1 = q e.val.2

variable {f v q : Menu r k} {m : Pair r k → ℝ}

theorem gap_value (hf : ∀ t, 0 < f t) (q : Menu r k) (e : Pair r k) :
    ∑ t, f t * gap f e t * q t = q e.val.1 - q e.val.2 := by
  simp [gap, mul_sub, sub_mul, sum_sub_distrib, mul_ite, ite_mul, mul_inv_cancel₀ (hf _).ne']

/-- With positive type weights, the adjusted objective adds the sum, over ordered pairs, of the transferred weight times the increase in allocation. -/
theorem adjustment (hf : ∀ t, 0 < f t) (v q : Menu r k) (m : Pair r k → ℝ) :
    ∑ t, f t * adjusted f v m t * q t =
      ∑ t, f t * v t * q t + ∑ e, m e * gain q e := by
  simp only [adjusted, mul_sub, sub_mul, sum_sub_distrib, mul_sum, sum_mul]
  rw [sub_eq_add_neg, sum_comm, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [gain, ← neg_sub, ← gap_value hf, mul_neg, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

/-- For nonnegative transfers on comparable pairs, the adjustment is nonnegative for every monotone menu and vanishes exactly when all positively weighted pairs receive equal quantities. -/
theorem adjustment_gains (hm : 0 ≤ m) (hq : Monotone q) :
    (0 ≤ ∑ e, m e * gain q e) ∧ ((∑ e, m e * gain q e) = 0 ↔ pools m q) := by
  have hn (e : Pair r k) (_ : e ∈ univ) : 0 ≤ m e * gain q e :=
    mul_nonneg (hm e) (sub_nonneg.mpr (hq e.property))
  refine ⟨sum_nonneg hn,?_⟩
  rw [sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro h e he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (h e (mem_univ _))).resolve_left he.ne')).symm
  intro h e _
  rcases (show 0 ≤ m e from hm e).eq_or_lt with z | p
  · rw [← z, zero_mul]
  rw [gain,h e p, sub_self, mul_zero]

variable [Fintype I] [DecidableEq I] {F : Prior I (Bid r k)}

def total (F : Prior I (Bid r k)) (x : Rule I (Bid r k)) (t : Bid r k) :=
  ∑ i, F.interim x i t

def objective (F : Prior I (Bid r k)) (v : Menu r k) (x : Rule I (Bid r k)) :=
  F.weighted (fun _ => v) x

theorem objective_eq (law : Common F f) (v : Menu r k) (x : Rule I (Bid r k)) :
    objective F v x = ∑ t, f t * v t * total F x t := by
  rw [objective, F.weighted_eq, sum_comm]
  simp only [show ∀ i, F.mass i = f from law, total, mul_sum]

theorem total_monotone {x : Rule I (Bid r k)} (hx : ∀ i, Monotone (F.interim x i)) :
    Monotone (total F x) := fun _ _ h => sum_le_sum fun i _ => hx i h

variable [Nonempty I]

theorem objective_gap (law : Common F f) (x : Rule I (Bid r k)) (e : Pair r k) :
    objective F (gap f e) x = total F x e.val.1 - total F x e.val.2 := by
  rw [objective_eq law, gap_value law.positive]

/-- In the i.i.d. program the adjusted scores bound the original objective on all allocations with monotone aggregate interim quantities, with equality precisely on pooled pairs. -/
theorem objective_bound (law : Common F f) (hm : 0 ≤ m) (v : Menu r k)
    {x : Rule I (Bid r k)} (hx : Monotone (total F x)) :
    objective F v x ≤ objective F (adjusted f v m) x ∧
    (objective F (adjusted f v m) x = objective F v x ↔ pools m (total F x)) := by
  rw [objective_eq law, objective_eq law, adjustment law.positive]
  obtain ⟨hn,he⟩ := adjustment_gains hm hx
  exact ⟨le_add_of_nonneg_right hn, add_eq_left.trans he⟩

end
end Vohra.Capacity.Ironing
