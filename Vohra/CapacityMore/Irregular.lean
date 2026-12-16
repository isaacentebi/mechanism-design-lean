module

public import Vohra.Capacity.Revenue
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Page 158. The one-dimensional ironing certificate does not always
extend to two coordinates. This example tests that interpretation,
which the book leaves unspecified. -/

namespace Vohra.Capacity.Ironing.Example
open Finset Optimal
noncomputable section

def law (t : Bid 1 1) : ℝ :=
  if t.2 = 0 then (if t.1 = 0 then 3/8 else 1/8)
  else if t.1 = 0 then 1/3 else 1/6

def full (t : Bid 1 1) := level t.2

def payoff (w q : Menu 1 1) := ∑ t, law t * w t * q t

private theorem two (g : Fin (1 + 1) → ℝ) : ∑ i, g i = g 0 + g 1 :=
  Fin.sum_univ_two g

private theorem four (q : Menu 1 1) :
    ∑ t, q t = q (0,0) + q (0,1) + (q (1,0) + q (1,1)) := by
  simp only [Fintype.sum_prod_type, two]

theorem values (t : Bid 1 1) :
    score law t = if t.1 = 0 then (if t.2 = 0 then 2/3 else 1/2) else 2 := by
  obtain ⟨i,j⟩ := t
  fin_cases i <;> fin_cases j <;> norm_num [score,level,law,tailMass,column,sum_filter,two]

/-- For two divisible units and one bidder with (unit value, capacity) pairs (1, 1), (1, 2), (2,
1) and (2, 2) of probabilities 3/8, 1/3, 1/8 and 1/6 and conditional virtual values 2/3, 1/2, 2
and 2, delivering full capacity maximizes virtual surplus, yet no scores nondecreasing in both
coordinates preserve that maximum and bound virtual surplus from above for every nonnegative
monotone menu within reported capacity. -/
theorem no_monotone_scores :
    (∀ t, 0 < law t) ∧ ∑ t, law t = 1 ∧ (∀ t, 0 < score law t) ∧
    Bounded full ∧ Monotone full ∧ (∀ t, 0 ≤ full t ∧ full t ≤ 2) ∧
    (∀ q, Bounded q → payoff (score law) q ≤ payoff (score law) full) ∧
    ¬∃ w, Monotone w ∧
      (∀ q : Menu 1 1, Monotone q → (∀ t, 0 ≤ q t ∧ q t ≤ level t.2) →
        payoff (score law) q ≤ payoff w q) ∧ payoff w full = payoff (score law) full := by
  have hf (t) : 0 < law t := by unfold law; split_ifs <;> norm_num
  have hs (t) : 0 < score law t := by rw [values]; split_ifs <;> norm_num
  refine ⟨hf,?_,hs,fun _ => le_rfl,fun _ _ h => level_strict.monotone h.2,?_,?_,?_⟩
  · rw [four]
    norm_num [law]
  · rintro ⟨i,j⟩
    fin_cases j <;> norm_num [full,level]
  · intro q hq
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hq t) (mul_pos (hf t) (hs t)).le
  rintro ⟨w,hw,hb,he⟩
  have one := hb (fun _ => 1) monotone_const
    (fun _ => ⟨zero_le_one,le_add_of_nonneg_left (Nat.cast_nonneg _)⟩)
  let top : Menu 1 1 := fun t => (t.1.val : ℝ)
  have ht : Monotone top := fun _ _ h => Nat.cast_le.mpr h.1
  have hn (t) : 0 ≤ top t ∧ top t ≤ level t.2 := by
    have le : top t ≤ 1 := by unfold top; exact_mod_cast (show t.1.val ≤ 1 from Nat.le_of_lt_succ t.1.isLt)
    exact ⟨Nat.cast_nonneg _,le.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  have hi := hb top ht hn
  have h₁ : w (0,0) ≤ w (0,1) := hw ⟨le_rfl,Fin.zero_le _⟩
  have h₂ : w (1,0) ≤ w (1,1) := hw ⟨le_rfl,Fin.zero_le _⟩
  have h₃ : w (0,0) ≤ w (1,0) := hw ⟨Fin.zero_le _,le_rfl⟩
  simp only [payoff,four,values] at he one hi
  norm_num [law,full,level,top] at he one hi
  linarith

end
end Vohra.Capacity.Ironing.Example
