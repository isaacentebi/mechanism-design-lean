module

public import Vohra.CapacityMore.Adjustment

@[expose] public section

/-! Page 158. When bidders have the same law, averaging over labels
preserves the total interim quantity for each type. -/

namespace Vohra.Capacity.Ironing
open Finset Border
open Optimal (Prior Rule)
noncomputable section

variable {I : Type} {r k : ℕ} [Fintype I] [DecidableEq I]
  {F : Prior I (Bid r k)} {f : Menu r k} {Q : ℝ} {x : Rule I (Bid r k)}

private theorem mean_le {v : Equiv.Perm I → ℝ} {b : ℝ} (h : ∀ e, v e ≤ b) :
    (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * ∑ e, v e ≤ b := by
  have pos : 0 < (Fintype.card (Equiv.Perm I) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (inv_mul_le_iff₀ pos).mpr
  simpa using sum_le_sum (s := univ) (fun e _ => h e)

theorem mean_feasible (hx : Feasible Q x) : Feasible Q (average x) := by
  intro b
  constructor
  · intro i
    constructor
    · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (sum_nonneg fun _ _ => ((hx _).1 _).1)
    apply mean_le
    intro e
    simpa [relabel] using ((hx (b ∘ e)).1 (e.symm i)).2
  simp only [average, ← mul_sum]
  rw [sum_comm]
  apply mean_le
  intro e
  unfold relabel
  rw [e.symm.sum_comp (x (b ∘ e))]
  exact (hx _).2

/-- Under i.i.d. full-support type draws, averaging over all permutations of the bidders preserves each type's summed interim quantity. -/
theorem total_average (law : Common F f) (x : Rule I (Bid r k)) :
    total F (average x) = total F x := by
  funext t
  have pos : 0 < (Fintype.card (Equiv.Perm I) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have mean (i : I) : F.interim (average x) i t =
      (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * ∑ e, F.interim (relabel e x) i t := by
    simp only [Optimal.Prior.interim, Optimal.offers, average, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have unchanged (e : Equiv.Perm I) : ∑ i, F.interim (relabel e x) i t = total F x t := by
    simp only [relabel_interim law]
    exact e.symm.sum_comp (fun i => F.interim x i t)
  rw [total]
  simp only [mean, ← mul_sum]
  rw [sum_comm]
  simp only [unchanged, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ pos.ne']

theorem objective_average (law : Common F f) (x : Rule I (Bid r k)) (v : Menu r k) :
    objective F v (average x) = objective F v x := by
  rw [objective_eq law, objective_eq law, total_average law]

theorem total_eq (law : Common F f) (hx : Anonymous x) (i : I) (t : Bid r k) :
    total F x t = Fintype.card I * F.interim x i t := by
  rw [total, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  exact sum_congr rfl fun j _ => congrFun (same_interim law hx j i) t

theorem individual_order (law : Common F f) (hx : Anonymous x) (hm : Monotone (total F x))
    (i : I) : Monotone (F.interim x i) := by
  have : Nonempty I := ⟨i⟩
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro s t e
  specialize hm e
  rw [total_eq law hx i, total_eq law hx i] at hm
  exact (mul_le_mul_iff_right₀ pos).mp hm

theorem individual_pool {m : Pair r k → ℝ} (law : Common F f) (hx : Anonymous x)
    (hp : pools m (total F x)) (i : I) : pools m (F.interim x i) := by
  have : Nonempty I := ⟨i⟩
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro e he
  specialize hp e he
  rw [total_eq law hx i, total_eq law hx i] at hp
  exact mul_left_cancel₀ pos.ne' hp

end
end Vohra.Capacity.Ironing
