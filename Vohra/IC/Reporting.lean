module

public import Vohra.IC.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Theorem 4.2.2. With the unweighted sum on page 42 one needs the
reporting matrix to preserve the uniform distribution of types. -/

namespace Vohra.IC
open Network Network.Flow Finset
attribute [local instance] Network.complete
noncomputable section
variable {T : Type} [Fintype T]

/-- Column t is the distribution of reports when the truth is t. -/
def Stochastic (x : Flow T) : Prop := 0 ≤ x ∧ ∀ t, ∑ s, x s t = 1

def Balanced (x : Flow T) : Prop := Stochastic x ∧ ∀ s, ∑ t, x s t = 1

def grossGain (U : Table T ℝ) (x : Flow T) : ℝ :=
  ∑ s, ∑ t, x s t * (U t s - U t t)

theorem gross_eq (U : Table T ℝ) (x : Flow T) :
    grossGain U x = -expense (arc U) x := by
  simp [grossGain, expense, arc, ← sum_neg_distrib, ← mul_neg]

private theorem pad_cycle (U : Table T ℝ) {i : T} (p : Route i i) (h : cost (arc U) p < 0) :
    ∃ x, Balanced x ∧ 0 < grossGain U x := by
  classical
  let y := incidence p
  let out := fun a => ∑ j, y a j
  have hn : ∀ a, 0 ≤ out a := fun a => sum_nonneg fun j _ => inc_nn p a j
  have hin (a) : ∑ j, y j a = out a := sub_eq_zero.mp (congrFun (balance_cycle p) a)
  obtain ⟨k,_,hk⟩ := exists_max_image univ out ⟨i, mem_univ _⟩
  let r := 1 / (out k + 1)
  have hd : 0 < out k + 1 := by linarith [hn k]
  have hr : 0 < r := one_div_pos.mpr hd
  have bound (a) : r * out a ≤ 1 := by
    unfold r
    rw [one_div, inv_mul_le_iff₀ hd]
    linarith [hk a (mem_univ _)]
  let d : Flow T := fun a b => if a = b then 1 - r * out a else 0
  have hd0 : 0 ≤ d := by
    intro a b
    change 0 ≤ if a = b then 1 - r * out a else 0
    split
    · exact sub_nonneg.mpr (bound _)
    exact le_rfl
  have hdex : expense (arc U) d = 0 := by
    unfold expense
    apply sum_eq_zero
    intro a _
    apply sum_eq_zero
    intro b _
    by_cases hab : a = b <;> simp [d, hab, arc]
  refine ⟨r • y + d, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro a b
    exact add_nonneg (mul_nonneg hr.le (inc_nn p a b)) (hd0 a b)
  · intro t
    simp [d, sum_add_distrib, ← mul_sum, hin]
  · intro s
    simp [d, sum_add_distrib, ← mul_sum, out]
  rw [gross_eq, expense_add, expense_smul, hdex, add_zero, expense_inc]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg hr h)

/-- For one risk-neutral agent with finitely many equally weighted private types and other reports
fixed, real charges can make honesty maximize value minus charge exactly when no random reporting
plan with nonnegative probabilities summing to one in each row and column raises total gross value
(corrected 4.2.2). -/
theorem balanced_iff (U : Table T ℝ) :
    Implementable U ↔ ¬ ∃ x, Balanced x ∧ 0 < grossGain U x := by
  constructor
  · rintro ⟨p,hp⟩ ⟨x,⟨⟨hx,hcol⟩,hrow⟩,hg⟩
    have hu := honest_iff.mp hp
    have he := weak_duality (arc U) p hx (fun i j _ => hu (i := i) (j := j) ())
    have hz : balance x = 0 := by ext; simp [balance,hrow,hcol]
    rw [gross_eq] at hg
    simp [hz] at he
    linarith
  · intro h
    apply (rochet _).mpr
    intro i p
    exact not_lt.mp fun hn => h (pad_cycle U p hn)

/-- For two equally weighted types who value the low outcome at zero and the high one at 1 and 2
respectively, prices of 0 and 3/2 make truth maximize value minus price even though both reporting
high raises total gross value by 1 (page 42). -/
theorem columns_insufficient :
    ∃ U : Table (Fin 2) ℝ, Implementable U ∧ ∃ x, Stochastic x ∧ 0 < grossGain U x := by
  let U : Table (Fin 2) ℝ := fun i j => if j = 0 then 0 else if i = 0 then 1 else 2
  let p : Fin 2 → ℝ := fun i => if i = 0 then 0 else 3/2
  let x : Flow (Fin 2) := fun i _ => if i = 0 then 0 else 1
  refine ⟨U, ⟨p, ?_⟩, x, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U, p]
  · intro i j
    fin_cases i <;> norm_num [x]
  · intro t
    norm_num [x, Fin.sum_univ_two]
  norm_num [grossGain, x, U, Fin.sum_univ_two]

end
end Vohra.IC
