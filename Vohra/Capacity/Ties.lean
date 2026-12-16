module

public import Vohra.Capacity.Revenue
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! A diagnostic for p. 157. Two independent bidders have capacity one.
Their values 1, 2, 3 have probabilities 2/3, 2/15, 1/5. The lowest two
values tie at a positive virtual value. Give the lower value priority
within that tie and split identical reports equally. -/

namespace Vohra.Capacity.Ties
open Optimal Finset
noncomputable section

def law (t : Bid 2 0) : ℝ := if t.1 = 0 then 2/3 else if t.1 = 1 then 2/15 else 1/5

def priority (t : Bid 2 0) : ℕ := if t.1 = 2 then 2 else if t.1 = 0 then 1 else 0

def win (s t : Bid 2 0) : ℝ :=
  if priority s < priority t then 0 else if priority s = priority t then 1/2 else 1

def interim (s : Bid 2 0) := ∑ t, law t * win s t

private theorem three (g : Fin (2 + 1) → ℝ) : ∑ i, g i = g 0 + g 1 + g 2 :=
  Fin.sum_univ_three g

private theorem total (g : Menu 2 0) :
    ∑ t, g t = g (0,0) + g (1,0) + g (2,0) := by
  have one (h : Fin (0 + 1) → ℝ) : ∑ i, h i = h 0 := Fin.sum_univ_one h
  simp only [Fintype.sum_prod_type, three, one]

theorem virtual (t : Bid 2 0) : score law t = if t.1 = 2 then 3 else 1/2 := by
  obtain ⟨i,j⟩ := t
  fin_cases i <;> norm_num [score, level, law, tailMass, sum_filter, three, column]

/-- For one unit and two independent risk-neutral bidders with capacity 1, quasilinear payoffs and
private values 1, 2 and 3 of probabilities 2/3, 2/15 and 1/5, awarding the unit to the highest
score among 1/2, 1/2 and 3, splitting identical reports equally and favoring value 1 over 2 gives
those two values winning chances of 7/15 and 1/15, so no prices can make honesty optimal. -/
theorem wrong_tie :
    (∀ t, 0 < law t) ∧ ∑ t, law t = 1 ∧ Monotone (score law) ∧
    (∀ s t, 0 ≤ win s t ∧ win s t + win t s = 1 ∧ (0 < win s t → score law t ≤ score law s)) ∧
    interim (0,0) = 7/15 ∧ interim (1,0) = 1/15 ∧
    ¬∃ P, Horizontal interim P := by
  have h0 : interim (0,0) = 7/15 := by rw [interim, total]; norm_num [law,win,priority]
  have h1 : interim (1,0) = 1/15 := by rw [interim, total]; norm_num [law,win,priority]
  have pack (s t : Bid 2 0) : 0 ≤ win s t ∧ win s t + win t s = 1 := by
    rcases lt_trichotomy (priority s) (priority t) with lt | eq | gt
    · norm_num [win, lt, lt.not_gt, lt.ne']
    · norm_num [win, eq]
    · norm_num [win, gt, gt.not_gt, gt.ne']
  have mass : ∑ t, law t = 1 := by rw [total]; norm_num [law]
  have pos (t : Bid 2 0) : 0 < law t := by unfold law; split_ifs <;> norm_num
  have hb : Bounded interim := by
    intro s
    calc
      _ ≤ ∑ t, law t := sum_le_sum fun t _ => mul_le_of_le_one_right (pos t).le
        (by linarith [(pack s t).2,(pack t s).1])
      _ ≤ level s.2 := by rw [mass,level]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine ⟨pos,mass,?_,?_,h0,h1,?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have hij := h.1
    rw [virtual,virtual]
    fin_cases i <;> fin_cases i' <;> norm_num at hij <;> norm_num
  · intro s t
    refine ⟨(pack s t).1,(pack s t).2,?_⟩
    rw [virtual,virtual]
    by_cases hs : s.1 = 2
    · rw [ite_eq_left hs]
      split <;> norm_num
    by_cases ht : t.1 = 2
    · have hlt : priority s < priority t := by
        simp only [priority, ite_eq_right hs, ite_eq_left ht]
        split <;> norm_num
      rw [win, ite_eq_left hlt]
      norm_num
    rw [ite_eq_right hs, ite_eq_right ht]
    exact fun _ => le_rfl
  · intro h
    have hm := (horizontal_implementable hb).mp h 0 (Fin.zero_le 1)
    unfold column at hm
    linarith

end
end Vohra.Capacity.Ties
