module

public import Vohra.PublicGoods.Mechanism

@[expose] public section

namespace Vohra.PublicGoods
open Finset Function
noncomputable section

theorem four : Fintype.card Bundle = 4 := by decide

theorem three : Arrow.Three Bundle := ⟨∅, {false}, univ, by decide, by decide, by decide⟩

variable {B : Set ℝ}

/-- The value is n for receiving every good in a nonempty target, zero otherwise. -/
def wants (z : 0 ∈ B) (S : Bundle) (n : ℕ) : Report B :=
  ⟨fun T => if S ≠ ∅ ∧ S ⊆ T then n else 0, by
    refine ⟨fun T => ?_, ?_, ?_⟩
    · dsimp only
      split <;> simp
    · intro T U h
      dsimp only
      split
      · rename_i k
        rw [ite_eq_left ⟨k.1, Subset.trans k.2 h⟩]
      split <;> simp
    · by_cases hs : S = ∅ <;> simp [hs, z]⟩

/-- When zero is an allowed baseline, two agents can obtain any of the four
bundles by both reporting one for covering that nonempty target and zero
otherwise, or zero everywhere for the empty target. -/
theorem target (z : 0 ∈ B) (S : Bundle) : choose (fun _ => wants z S 1) = S := by
  have cases : ∀ T : Bundle, T = ∅ ∨ T = {false} ∨ T = {true} ∨ T = univ := by decide
  rcases cases S with rfl | rfl | rfl | rfl <;>
    norm_num [choose, succeeds, gain, provide, wants]
  decide

theorem onto (z : 0 ∈ B) : Surjective (choose (B := B)) :=
  fun S => ⟨_, target z S⟩

/-- Only both goods together give value, x to the first agent and y to the second. -/
def pair (z : 0 ∈ B) (x y : ℕ) (i : Bool) := wants z univ (if i then y else x)

theorem pair_value (z : 0 ∈ B) (x y : ℕ) (i : Bool) :
    (pair z x y i).val univ = if i then (y : ℝ) else x := by
  cases i <;> simp [pair, wants]

theorem pair_empty (z : 0 ∈ B) (x y : ℕ) (i : Bool) : (pair z x y i).val ∅ = 0 := by
  simp [pair, wants]

theorem pair_gain (z : 0 ∈ B) (x y : ℕ) (i : Bool) :
    gain (pair z x y i) = if i then (y : ℝ) else x := by
  rw [gain, pair_value, pair_empty, sub_zero]

theorem both (z : 0 ∈ B) : choose (pair z 1 1) = univ := by
  unfold pair
  simpa using target z univ

theorem first_only (z : 0 ∈ B) (n : ℕ) : choose (pair z n 0) = ∅ := by
  simp [choose, succeeds, pair_gain]

theorem second_only (z : 0 ∈ B) (n : ℕ) : choose (pair z 0 n) = ∅ := by
  simp [choose, succeeds, pair_gain]

end
end Vohra.PublicGoods
