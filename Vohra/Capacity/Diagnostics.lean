module

public import Vohra.Capacity.Revenue
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Small tests of the formulas and the instruction to keep filling
on pp. 156–159. The examples below are diagnostics, not book examples. -/

namespace Vohra.Capacity.Diagnostics
open Optimal Finset
noncomputable section

variable {r k : ℕ}

private theorem small (i : Fin (0 + 1)) : i = 0 := by omega

private theorem sum_one (g : Fin (0 + 1) → ℝ) : ∑ i, g i = g 0 :=
  Fin.sum_univ_one g

private theorem sum_two (g : Fin (1 + 1) → ℝ) : ∑ i, g i = g 0 + g 1 :=
  Fin.sum_univ_two g

def printed (f : Menu r k) (t : Bid r k) :=
  level t.1 - (1 - cumulative f t) / f t

private theorem unit_bound {A : Menu r k} (h : ∀ t, A t ≤ 1) : Bounded A := by
  intro t
  exact (h t).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

/-- For one bidder with unit value 1, capacity 1 or 2, payoff equal to the value of units up to
capacity minus the charge and no overstating capacity, selling one unit for 1 at capacity 1 and
nothing for zero at capacity 2 is truthful and voluntary at zero even though quantity falls with
capacity. -/
theorem falling_capacity :
    ∃ A P : Menu 0 1, (∀ t, 0 ≤ A t ∧ A t ≤ 1) ∧ Truthful A P ∧ Voluntary A P ∧
      A (0,1) < A (0,0) := by
  let A : Menu 0 1 := fun t => if t.2 = 0 then 1 else 0
  have hn (t) : 0 ≤ A t ∧ A t ≤ 1 := by unfold A; split <;> norm_num
  have ha := unit_bound (fun t => (hn t).2)
  refine ⟨A,A,hn,?_,?_,by norm_num [A]⟩
  · intro t s h
    rw [prefers_iff ha h, small t.1, level_zero, one_mul, one_mul,
        sub_self, sub_self]
  intro t
  unfold IC.table
  rw [value_eq ha le_rfl, small t.1, level_zero, one_mul, sub_self]

/-- For one risk-neutral bidder who values each unit at 1 up to a private capacity equally likely
to be 1 or 2, pays the charge and cannot overstate capacity, selling one unit for 1 at either
report is truthful and voluntary at zero and earns 1 although the printed bound using one minus
cumulative joint probability gives zero (6.5.12). -/
theorem joint_tail_failure :
    let f : Menu 0 1 := fun _ => 1/2
    let A : Menu 0 1 := fun _ => 1
    (∀ t, 0 < f t) ∧ ∑ t, f t = 1 ∧
    Truthful A (tariff A) ∧ Voluntary A (tariff A) ∧
    (∀ t, printed f t = 0 ∧ score f t = 1) ∧
    ∑ t, f t * tariff A t = 1 ∧ ∑ t, f t * printed f t * A t = 0 := by
  intro f A
  have hf (t) : 0 < f t := by norm_num [f]
  have ht := tariff_implements (A := A) (unit_bound (fun _ => le_rfl))
    (fun _ => zero_le_one) (fun _ _ _ => le_rfl)
  have he (t : Bid 0 1) : printed f t = 0 ∧ score f t = 1 := by
    obtain ⟨i,j⟩ := t
    rw [small i, printed, score_joint]
    simp only [cumulative, mass, sum_filter, sum_one]
    norm_num [f]
  refine ⟨hf,?_,ht.1,ht.2.1,he,?_,?_⟩
  · norm_num [Fintype.sum_prod_type, sum_two, sum_one, f]
  · rw [revenue_identity hf]
    norm_num [Fintype.sum_prod_type, sum_two, sum_one, fun t => (he t).2, f, A]
  · simp [fun t => (he t).1]

/-- For one risk-neutral bidder with capacity 1, private values 1 and 2 of probabilities 1/4 and
3/4, quasilinear payoffs and a zero outside option, the scores rise from −2 to 2 yet always
selling one unit at 1 earns only 1 while selling only at the high value for 2 earns 3/2, with both
rules truthful and voluntary (6.5.11). -/
theorem negative_score_failure :
    let f : Menu 1 0 := fun t => if t.1 = 0 then 1/4 else 3/4
    let all : Menu 1 0 := fun _ => 1
    let high : Menu 1 0 := fun t => if t.1 = 0 then 0 else 1
    (∀ t, 0 < f t) ∧ ∑ t, f t = 1 ∧
    score f (0,0) = -2 ∧ score f (1,0) = 2 ∧ Monotone (score f) ∧
    Truthful all (tariff all) ∧ Voluntary all (tariff all) ∧
    Truthful high (tariff high) ∧ Voluntary high (tariff high) ∧
    ∑ t, f t * tariff all t = 1 ∧ ∑ t, f t * tariff high t = 3/2 := by
  intro f all high
  have hf (t) : 0 < f t := by unfold f; split <;> norm_num
  have h1 := tariff_implements (A := all) (unit_bound (fun _ => le_rfl))
    (fun _ => zero_le_one) (fun _ _ _ => le_rfl)
  have hm : Monotone high := by
    intro s t h
    have := h.1
    unfold high
    split_ifs with hs ht ht <;> norm_num
    exact hs (le_antisymm (this.trans ht.le) (Fin.zero_le _))
  have h2 := tariff_implements (A := high)
    (unit_bound (fun _ => by unfold high; split <;> norm_num))
    (fun _ => by unfold high; split <;> norm_num) hm
  have lo : score f (0,0) = -2 := by
    norm_num [score, tailMass, sum_two, sum_filter, column, f]
  have hi : score f (1,0) = 2 := by
    norm_num [score, tailMass, sum_two, sum_filter, column, f, level]
  refine ⟨hf,?_,lo,hi,?_,h1.1,h1.2.1,h2.1,h2.2.1,?_,?_⟩
  · norm_num [Fintype.sum_prod_type, sum_two, sum_one, f]
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have hij := h.1
    rw [small j, small j']
    fin_cases i <;> fin_cases i' <;> norm_num [lo, hi] at hij <;> norm_num [lo,hi]
  · rw [revenue_identity hf]
    simp only [Fintype.sum_prod_type, sum_two, sum_one, lo, hi]
    norm_num [f, all]
  · rw [revenue_identity hf]
    simp only [Fintype.sum_prod_type, sum_two, sum_one, lo, hi]
    norm_num [f, high]

/-- Without a participation constraint, even truthful constant menus with zero quantity can exceed any proposed revenue bound for a probability law. -/
theorem unbounded (f : Menu r k) (hf : ∑ t, f t = 1) (c : ℝ) :
    ∃ P : Menu r k, Truthful (fun _ => 0) P ∧ c < ∑ t, f t * P t := by
  refine ⟨fun _ => c + 1, fun _ _ _ => le_rfl, ?_⟩
  rw [← sum_mul, hf, one_mul]
  exact lt_add_one _

end
end Vohra.Capacity.Diagnostics
