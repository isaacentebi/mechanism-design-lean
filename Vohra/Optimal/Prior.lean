module

public import Vohra.Optimal.Virtual
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! Chapter 6. A full profile can be drawn and one coordinate overwritten
to integrate over the other agents. The resampling identity proves this
directly from the finite product prior. -/

namespace Vohra.Optimal
open Finset Function
noncomputable section

abbrev Rule (I T : Type) := (I → T) → I → ℝ

structure Prior (I T : Type) [Fintype T] where
  mass : I → T → ℝ
  pos : ∀ i t, 0 < mass i t
  total : ∀ i, ∑ t, mass i t = 1

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]

def offers (x : Rule I T) (i : I) (r : I → T) (t : T) : ℝ := x (update r i t) i

omit [Fintype I] [Fintype T] in
@[simp] theorem offers_update (x : Rule I T) (i : I) (r : I → T) (s : T) :
    offers x i (update r i s) = offers x i r := by
  funext t
  simp [offers]

namespace Prior
variable (F : Prior I T)

def prob (r : I → T) : ℝ := ∏ i, F.mass i (r i)

omit [DecidableEq I] in
theorem prob_pos (r : I → T) : 0 < F.prob r := prod_pos fun i _ => F.pos i _

/-- For finitely many independent bidders with normalized positive probabilities on a finite type
set, the probabilities of all type profiles sum to one. -/
theorem prob_sum : ∑ r, F.prob r = 1 := by
  rw [show (∑ r, F.prob r) = ∏ i, ∑ t, F.mass i t from (Fintype.prod_sum F.mass).symm]
  simp [F.total]

def interim (x : Rule I T) (i : I) (t : T) : ℝ := ∑ r, F.prob r * offers x i r t

def expected (x : Rule I T) : ℝ := ∑ r, F.prob r * ∑ i, x r i

def weighted (score : I → T → ℝ) (x : Rule I T) : ℝ :=
  ∑ r, F.prob r * ∑ i, score i (r i) * x r i

private def swapOwn (i : I) : (T × (I → T)) ≃ (T × (I → T)) where
  toFun z := (z.2 i, update z.2 i z.1)
  invFun z := (z.2 i, update z.2 i z.1)
  left_inv z := by simp
  right_inv z := by simp

theorem factor (i : I) (r : I → T) (t : T) :
    F.prob (update r i t) = F.mass i t * ∏ j ∈ univ.erase i, F.mass j (r j) := by
  rw [prob, ← mul_prod_erase _ _ (mem_univ i), update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [update_of_ne (mem_erase.mp hj).1]

/-- Under a finite independent product prior, replacing one coordinate by a fresh draw from that agent's own law leaves the expectation of every real profile function unchanged. -/
theorem resample (i : I) (f : (I → T) → ℝ) :
    ∑ t, F.mass i t * ∑ r, F.prob r * f (update r i t) = ∑ r, F.prob r * f r := by
  let L := fun z : T × (I → T) => F.mass i z.1 * (F.prob z.2 * f (update z.2 i z.1))
  let R := fun z : T × (I → T) => F.mass i z.1 * (F.prob z.2 * f z.2)
  have he : ∑ z, L z = ∑ z, R z := by
    apply Fintype.sum_equiv (swapOwn i)
    rintro ⟨t,r⟩
    change F.mass i t * (F.prob r * f (update r i t)) =
      F.mass i (r i) * (F.prob (update r i t) * f (update r i t))
    rw [F.factor, show F.prob r = F.mass i (r i) * ∏ j ∈ univ.erase i, F.mass j (r j)
        from (mul_prod_erase univ (fun j => F.mass j (r j)) (mem_univ i)).symm]
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simpa only [L, R, ← mul_sum, ← sum_mul, F.total, one_mul] using he

theorem expected_eq (x : Rule I T) :
    F.expected x = ∑ i, ∑ t, F.mass i t * F.interim x i t := by
  simp only [expected, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (F.resample i (fun r => x r i)).symm

theorem weighted_eq (score : I → T → ℝ) (x : Rule I T) :
    F.weighted score x = ∑ i, ∑ t, F.mass i t * score i t * F.interim x i t := by
  unfold weighted
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← F.resample i (fun r => score i (r i) * x r i)]
  simp only [update_self, interim, offers, mul_sum]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro r _
  ring

theorem interim_nonneg {x : Rule I T} (h : ∀ r i, 0 ≤ x r i) (i : I) (t : T) :
    0 ≤ F.interim x i t := sum_nonneg fun r _ =>
  mul_nonneg (F.prob_pos r).le (h _ _)

end Prior
end
end Vohra.Optimal
