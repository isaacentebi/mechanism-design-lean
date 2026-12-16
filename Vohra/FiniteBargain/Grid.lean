module

public import Vohra.FiniteBargain.Strict
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-! Section 6.4.1 lists costs and values from 1 through m. With uniform
independent draws, seller index zero means the highest cost m and buyer
index zero means the lowest value 1. -/

namespace Vohra.FiniteBargain.Grid
open Exchange Optimal Finset
noncomputable section

variable (m : ℕ)

def cost (s : Fin m) : ℝ := m - (s.val : ℝ)
def value (b : Fin m) : ℝ := (b.val : ℝ) + 1

theorem cost_order : StrictAnti (cost m) := by
  intro i j h
  exact sub_lt_sub_left (Nat.cast_lt.mpr h) _

theorem value_order : StrictMono (value m) := by
  intro i j h
  exact add_lt_add_left (Nat.cast_lt.mpr h) _

theorem reverse_cost (s : Fin m) : cost m s = value m s.rev := by
  rw [cost,value,Fin.val_rev,Nat.cast_sub (show s.val + 1 ≤ m from s.isLt)]
  push_cast
  ring

def strict := strictTrade (cost m) (value m)
def inclusive := trade (-(cost m)) (value m)

theorem strict_eq (s b : Fin m) :
    strict m s b = if s.rev < b then 1 else 0 := by
  simp only [strict,strictTrade,reverse_cost,(value_order m).lt_iff_lt]

theorem inclusive_eq (s b : Fin m) :
    inclusive m s b = if s.rev ≤ b then 1 else 0 := by
  simp only [inclusive,trade,Pi.neg_apply,neg_add_eq_sub,sub_nonneg,reverse_cost,
    (value_order m).le_iff_le]

variable [NeZero m]

theorem size_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))

def uniform : Law (Fin m) where
  mass _ := 1 / m
  pos _ := one_div_pos.mpr (size_pos m)
  total := by simp [sum_const,nsmul_eq_mul,(size_pos m).ne']

/-- For independent uniform costs and values from 1 through m, strict trade gives both sides interim trade probability equal to their zero-based report index divided by m. -/
theorem strict_probabilities :
    (uniform m).rows (strict m) = (fun i => (i.val : ℝ) / m) ∧
    (uniform m).cols (strict m) = (fun i => (i.val : ℝ) / m) := by
  have row : (uniform m).rows (strict m) = (fun i => (i.val : ℝ) / m) := by
    funext s
    have ids : univ.filter (fun b => s.rev < b) = Ioi s.rev := by ext; simp
    have count : m - 1 - (m - (s.val + 1)) = s.val := by omega
    simp only [Law.rows,Law.mean,strict_eq,uniform,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,ids,sum_const,Fin.card_Ioi,Fin.val_rev,count,nsmul_eq_mul]
    ring
  refine ⟨row,?_⟩
  rw [← row]
  funext b
  exact congrArg (uniform m).mean (funext fun s => by simp only [strict_eq,Fin.rev_lt_iff (i := s) (j := b)])

/-- For independent uniform costs and values from 1 through m, trading also on ties raises both sides' interim probabilities by exactly one over m. -/
theorem inclusive_probabilities :
    (uniform m).rows (inclusive m) = (fun i => ((i.val : ℝ) + 1) / m) ∧
    (uniform m).cols (inclusive m) = (fun i => ((i.val : ℝ) + 1) / m) := by
  have row : (uniform m).rows (inclusive m) = (fun i => ((i.val : ℝ) + 1) / m) := by
    funext s
    have ids : univ.filter (fun b => s.rev ≤ b) = Ici s.rev := by ext; simp
    have count : m - (m - (s.val + 1)) = s.val + 1 := by omega
    simp only [Law.rows,Law.mean,inclusive_eq,uniform,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,ids,sum_const,Fin.card_Ici,Fin.val_rev,count,nsmul_eq_mul]
    push_cast
    ring
  refine ⟨row,?_⟩
  rw [← row]
  funext b
  exact congrArg (uniform m).mean (funext fun s => by simp only [inclusive_eq,Fin.rev_le_iff (i := s) (j := b)])

theorem tail_ratio (i : Fin m) :
    tailMass (uniform m).mass i / (uniform m).mass i = (m : ℝ) - 1 - i.val := by
  have ids : univ.filter (fun t => i < t) = Ioi i := by ext; simp
  rw [tailMass,ids]
  have e : (∑ t ∈ Ioi i, (uniform m).mass t) =
      (∑ _t ∈ Ioi i, (uniform m).mass i) := rfl
  rw [e,sum_const,nsmul_eq_mul,mul_div_cancel_right₀ _ (uniform m |>.pos i).ne',Fin.card_Ioi,
    Nat.cast_sub (show i.val ≤ m - 1 by omega),Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne m)),Nat.cast_one]

private theorem uniform_score (u : Fin m → ℝ)
    (step : ∀ i j : Fin m, j.val = i.val + 1 → u j - u i = 1) (i : Fin m) :
    virtual (uniform m).mass u i = u i - ((m : ℝ) - 1 - i.val) := by
  rw [virtual,mul_div_assoc,tail_ratio]
  by_cases h : i.val + 1 < m
  · let j : Fin m := ⟨i.val + 1,h⟩
    have lt : i < j := Nat.lt_succ_self _
    have eq : (nextType i).val = i.val + 1 :=
      le_antisymm (show (nextType i).val ≤ j.val from next_le lt) (lt_next lt)
    rw [step _ _ eq,one_mul]
  have last : (m : ℝ) = i.val + 1 := by exact_mod_cast (show m = i.val + 1 by omega)
  rw [show (m : ℝ) - 1 - i.val = 0 by linarith,mul_zero]

/-- On the common uniform grid from 1 to m, virtual cost is twice cost minus one, and virtual buyer value is twice value minus m. -/
theorem virtual_scores (i : Fin m) :
    virtual (uniform m).mass (-(cost m)) i = 1 - 2 * cost m i ∧
    virtual (uniform m).mass (value m) i = 2 * value m i - m := by
  constructor
  · rw [uniform_score]
    · simp only [Pi.neg_apply,cost]
      ring
    intro t j e
    simp only [Pi.neg_apply,cost,e,Nat.cast_add,Nat.cast_one]
    ring
  rw [uniform_score]
  · unfold value
    ring
  intro t j e
  simp only [value,e,Nat.cast_add,Nat.cast_one]
  ring

end
end Vohra.FiniteBargain.Grid
