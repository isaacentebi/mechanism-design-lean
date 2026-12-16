module

public import Vohra.Budget.Cutoffs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! A diagnostic for Theorem 6.3.1. Indices 0, 1, 2 represent the book's
values 1, 2, 3. Two bidders draw independently. The masses are strictly
decreasing and both the hazard and the virtual values strictly increase. -/

namespace Vohra.Budget.Three
open Finset Optimal Border
noncomputable section

abbrev T := Fin 3

def f : T → ℝ := ![2/5, 7/20, 1/4]
def v : T → ℝ := ![1, 2, 3]

theorem positive (t : T) : 0 < f t := by fin_cases t <;> norm_num [f]
theorem total : ∑ t, f t = 1 := by norm_num [Fin.sum_univ_three, f]
theorem pos (t : T) : 0 < v t := by fin_cases t <;> norm_num [v]
theorem inc : StrictMono v := by
  intro i j ij
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at ij <;> norm_num [v]
theorem dec : StrictAnti f := by
  intro i j ij
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at ij <;> norm_num [f]

theorem next0 : nextType (0 : T) = 1 := by
  have h : (0 : T) < 1 := by decide
  have a := next_le h
  have b := lt_next h
  exact (show ∀ x : T, x ≤ 1 → 0 < x → x = 1 by decide) _ a b

theorem next1 : nextType (1 : T) = 2 := by
  have h : (1 : T) < 2 := by decide
  have a := next_le h
  have b := lt_next h
  exact (show ∀ x : T, x ≤ 2 → 1 < x → x = 2 by decide) _ a b

theorem next2 : nextType (2 : T) = 2 := by
  have a := le_next (2 : T)
  exact (show ∀ x : T, 2 ≤ x → x = 2 by decide) _ a

theorem unit : UnitSteps v := by
  intro i
  fin_cases i <;> norm_num [v, next0, next1, next2, Fin.lt_def]

theorem hazard : StrictAnti (fun i => tailMass f i / f i) := by
  have e : (fun i => tailMass f i / f i) = ![3/2, 5/7, 0] := by
    funext i
    fin_cases i <;> norm_num [tailMass, sum_filter, Fin.sum_univ_three, f]
  rw [e]
  intro i j ij
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at ij <;> norm_num

/-- For values 1, 2 and 3 with probabilities 2/5, 7/20 and 1/4, virtual values increase strictly. -/
theorem regular : StrictMono (virtual f v) := hazard_regular positive inc unit hazard.antitone

theorem charges (a : T → ℝ) :
    price v a 0 = a 0 ∧ price v a 1 = 2 * a 1 - a 0 ∧
      price v a 2 = 3 * a 2 - a 0 - a 1 := by
  norm_num [price_eq, sum_filter, Fin.sum_univ_three, Fin.lt_def, v, next0, next1, next2]
  ring

theorem top (a : T → ℝ) : bill v a = 3 * a 2 - a 0 - a 1 :=
  (bill_eq v a (show ∀ i : T, i ≤ 2 by decide)).trans (charges a).2.2

theorem revenue (a : T → ℝ) :
    payoff f (virtual f v) a = -(1/5) * a 0 + 9/20 * a 1 + 3/4 * a 2 := by
  rw [payoff, ← virtual_identity positive, Fin.sum_univ_three, (charges a).1,
    (charges a).2.1, (charges a).2.2]
  norm_num [f]
  ring

theorem tails (a : T → ℝ) :
    TailBounds 2 f a ↔
      2/5 * a 0 + 7/20 * a 1 + 1/4 * a 2 ≤ 1/2 ∧
      7/20 * a 1 + 1/4 * a 2 ≤ 21/50 ∧ a 2 ≤ 7/8 := by
  have test (t : T) :
      (2 : ℝ) * mass f a (tail t) ≤ 1 - (outside f (tail t))^2 ↔
      (2 : ℝ) * mass f a (tail t) ≤ 1 - (1 - survival f t)^2 := by
    rw [outside_eq total]; rfl
  constructor
  · intro h
    have e (i : T) := (test i).mp (by simpa using h i)
    have h0 := e 0
    have h1 := e 1
    have h2 := e 2
    norm_num [mass, survival, tail, sum_filter, Fin.sum_univ_three, Fin.le_def, f] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨a0, a1, a2⟩ t
    norm_num
    apply (test t).mpr
    fin_cases t <;>
      norm_num [mass, survival, tail, sum_filter, Fin.sum_univ_three, Fin.le_def, f] <;> linarith

theorem constraints (b : ℝ) (a : T → ℝ) :
    BOPT 2 f v b a ↔
      0 ≤ a 0 ∧ a 0 ≤ a 1 ∧ a 1 ≤ a 2 ∧
      2/5 * a 0 + 7/20 * a 1 + 1/4 * a 2 ≤ 1/2 ∧
      7/20 * a 1 + 1/4 * a 2 ≤ 21/50 ∧ a 2 ≤ 7/8 ∧
      3 * a 2 - a 0 - a 1 ≤ b := by
  constructor
  · intro h
    obtain ⟨l, m, u⟩ := (tails a).mp h.relaxed.2
    have e := (bill_iff pos inc h.mono).mpr h.cap
    rw [top] at e
    exact ⟨h.relaxed.1 _, h.mono (by decide), h.mono (by decide), l, m, u, e⟩
  · rintro ⟨nn, lo, hi, l, m, u, cap⟩
    have mono : Monotone a := by
      intro i j ij
      fin_cases i <;> fin_cases j <;> norm_num [Fin.le_def] at ij <;> norm_num <;> linarith
    refine ⟨⟨fun i => nn.trans (mono (Fin.zero_le i)), (tails a).mpr ⟨l, m, u⟩⟩, mono,
      (bill_iff pos inc mono).mp ?_⟩
    rwa [top]

end
end Vohra.Budget.Three
