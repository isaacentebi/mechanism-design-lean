module

public import Vohra.Polymatroid.Vertices

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

variable {T : Type} [Fintype T] [LinearOrder T] {f : T → ℝ}

private theorem one_bidder (pos : ∀ t, 0 < f t) (total : ∑ t, f t = 1) (a : T → ℝ) :
    scaled f a ∈ poly (rank 1 f) ↔ ∀ t, 0 ≤ a t ∧ a t ≤ 1 := by
  have bound (s : Finset T) : rank 1 f s = ∑ t ∈ s, f t := by
    have e := (sum_compl_add_sum s f).trans total
    simp only [rank, Nat.cast_one, pow_one, div_one, outside]
    linarith
  constructor
  · intro h t
    have k := h.2 {t}
    rw [bound, sum_singleton, sum_singleton, scaled] at k
    exact ⟨(mul_nonneg_iff_of_pos_left (pos t)).mp (h.1 t),
      (mul_le_mul_iff_right₀ (pos t)).mp (by rwa [mul_one])⟩
  · intro h
    refine ⟨fun t => mul_nonneg (pos t).le (h t).1, fun s => ?_⟩
    rw [bound]
    exact sum_le_sum fun t _ => mul_le_of_le_one_right (pos t).le (h t).2

private theorem one_ordered (pos : ∀ t, 0 < f t) (total : ∑ t, f t = 1) (a : T → ℝ) :
    a ∈ region 1 f ↔ Monotone a ∧ ∀ t, 0 ≤ a t ∧ a t ≤ 1 := by
  rw [← one_bidder pos total, scaled_iff pos (by decide : 0 < 1)]
  change ((∀ t, 0 ≤ a t) ∧ TailBounds 1 f a) ∧ Monotone a ↔ _
  rw [and_comm]
  exact and_congr_right fun m => by rw [tails_iff (fun i => (pos i).le) total m]

/-- For one bidder equally likely to value one object at 1 or 2, selling only at 2 maximizes
expected virtual surplus over nondecreasing winning probabilities in [0,1] but leaves the upper-tail
bound starting at the low type’s zero virtual value slack. -/
theorem zero_score_slack :
    let f : Fin 2 → ℝ := fun _ => 1/2
    let v : Fin 2 → ℝ := fun t => if t = 0 then 1 else 2
    let a : Fin 2 → ℝ := fun t => if t = 0 then 0 else 1
    virtual f v 0 = 0 ∧ virtual f v 1 = 2 ∧ a ∈ region 1 f ∧
      (∀ b ∈ region 1 f, payoff f (virtual f v) b ≤ payoff f (virtual f v) a) ∧
      mass f a (tail 0) < 1 - outside f (tail 0) := by
  intro f v a
  have ok := one_ordered (f := f) (fun _ => by norm_num [f]) (by norm_num [f, Fin.sum_univ_two])
  have first : nextType (0 : Fin 2) = 1 := by
    have := lt_next (show (0 : Fin 2) < 1 by decide)
    omega
  have last : nextType (1 : Fin 2) = 1 := by
    have := le_next (1 : Fin 2)
    omega
  have lo : virtual f v 0 = 0 := by
    rw [virtual, first, tailMass, sum_filter, Fin.sum_univ_two]
    norm_num [f, v]
  have hi : virtual f v 1 = 2 := by norm_num [virtual, last, v]
  refine ⟨lo, hi, (ok a).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s t st
    unfold a
    split_ifs <;> norm_num
    omega
  · intro t
    unfold a
    split <;> norm_num
  · intro b hb
    have b1 := ((ok b).mp hb).2 1
    norm_num [payoff, Fin.sum_univ_two, lo, hi, f, a]
    linarith
  · have all : tail (0 : Fin 2) = univ := by ext; simp
    rw [all, outside, compl_univ]
    norm_num [mass, Fin.sum_univ_two, f, a]

/-- For one bidder valuing one object at 1, 2 or 3 with probabilities 3/4, 1/20 and 1/5
respectively, allowing winning probabilities in [0,1] to fall with value raises maximum expected
virtual surplus from 1 to 11/10 by selling only at 1 and 3. -/
theorem irregular_relaxation_gap :
    let f : Fin 3 → ℝ := fun t => if t = 0 then 3/4 else if t = 1 then 1/20 else 1/5
    let v : Fin 3 → ℝ := fun t => (t.val : ℝ) + 1
    let a : Fin 3 → ℝ := fun t => if t = 1 then 0 else 1
    let b : Fin 3 → ℝ := fun _ => 1
    scaled f a ∈ poly (rank 1 f) ∧ payoff f (virtual f v) a = 11/10 ∧
      (∀ y, scaled f y ∈ poly (rank 1 f) → payoff f (virtual f v) y ≤ 11/10) ∧
      b ∈ region 1 f ∧ payoff f (virtual f v) b = 1 ∧
      ∀ x ∈ region 1 f, payoff f (virtual f v) x ≤ 1 := by
  intro f v a b
  have pos (t : Fin 3) : 0 < f t := by unfold f; split_ifs <;> norm_num
  have total : ∑ t, f t = 1 := by norm_num [f, Fin.sum_univ_three]
  have first : nextType (0 : Fin 3) = 1 := by
    have h := show (0 : Fin 3) < 1 by decide
    have := lt_next h
    have := next_le h
    omega
  have middle : nextType (1 : Fin 3) = 2 := by
    have := lt_next (show (1 : Fin 3) < 2 by decide)
    omega
  have last : nextType (2 : Fin 3) = 2 := by
    have := le_next (2 : Fin 3)
    omega
  have calcPay (x : Fin 3 → ℝ) : payoff f (virtual f v) x =
      x 0 / 2 - x 1 / 10 + 3 * x 2 / 5 := by
    norm_num [payoff, Fin.sum_univ_three, virtual, tailMass, sum_filter, first, middle, last, f, v]
    ring
  refine ⟨(one_bidder pos total a).mpr ?_, ?_, ?_, (one_ordered pos total b).mpr ?_, ?_, ?_⟩
  · intro t
    unfold a
    split <;> norm_num
  · norm_num [calcPay, a]
  · intro y hy
    have h := (one_bidder pos total y).mp hy
    rw [calcPay]
    linarith [(h 0).2, (h 1).1, (h 2).2]
  · exact ⟨monotone_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  · norm_num [calcPay, b]
  · intro x hx
    obtain ⟨m, h⟩ := (one_ordered pos total x).mp hx
    rw [calcPay]
    linarith [m (show (0 : Fin 3) ≤ 1 by decide), (h 0).2, (h 2).2]

end
end Vohra.Polymatroid
