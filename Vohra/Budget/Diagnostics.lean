module

public import Vohra.Budget.Three

@[expose] public section

/-! Two parts of the budget range for the same regular distribution.
In the first, the bottom type is rationed. In the second, the penultimate
type shares some of the advantage of the top type. -/

namespace Vohra.Budget.Three
open Finset Optimal Border
noncomputable section

def lower (b : ℝ) : T → ℝ := ![7/5 - b, 7/10, 7/10]
def upper (b : ℝ) : T → ℝ := ![0, (126 - 25*b)/130, (42 + 35*b)/130]

theorem lower_feasible {b : ℝ} (l : 6/5 ≤ b) (u : b ≤ 7/5) : BOPT 2 f v b (lower b) := by
  rw [constraints]
  norm_num [lower]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- With two i.i.d. bidders of values 1, 2, 3 and masses 2/5, 7/20, 1/4, budgets from 6/5 to 7/5 give a unique BOPT solution with the two high chances fixed at 7/10 and the low chance equal to 7/5 minus the budget. -/
theorem lower_unique {b : ℝ} (l : 6/5 ≤ b) (u : b ≤ 7/5) (q : T → ℝ) :
    Solves 2 f v b q ↔ q = lower b := by
  have feasible := lower_feasible l u
  constructor
  · intro h
    obtain ⟨_, _, hi, _, m, _, cap⟩ := (constraints b q).mp h.1
    have e := h.2 _ feasible
    rw [revenue, revenue] at e
    norm_num [lower] at e
    funext t
    fin_cases t <;> norm_num [lower] <;> linarith
  · rintro rfl
    refine ⟨feasible, fun a ha => ?_⟩
    obtain ⟨_, _, hi, _, m, _, cap⟩ := (constraints b a).mp ha
    rw [revenue, revenue]
    norm_num [lower]
    linarith

theorem upper_feasible {b : ℝ} (l : 7/5 ≤ b) (u : b ≤ 41/20) : BOPT 2 f v b (upper b) := by
  rw [constraints]
  norm_num [upper]
  repeat' apply And.intro
  all_goals linarith

/-- For two bidders independently drawing values 1, 2 and 3 with probabilities 2/5, 7/20 and 1/4,
the unique BOPT optimum at any common budget from 7/5 through 41/20 excludes value 1 and shifts
winning chances from value 2 to value 3 as the budget grows. -/
theorem upper_unique {b : ℝ} (l : 7/5 ≤ b) (u : b ≤ 41/20) (q : T → ℝ) :
    Solves 2 f v b q ↔ q = upper b := by
  have feasible := upper_feasible l u
  constructor
  · intro h
    obtain ⟨nn, _, _, _, m, _, cap⟩ := (constraints b q).mp h.1
    have e := h.2 _ feasible
    rw [revenue, revenue] at e
    norm_num [upper] at e
    funext t
    fin_cases t <;> norm_num [upper] <;> linarith
  · rintro rfl
    refine ⟨feasible, fun a ha => ?_⟩
    obtain ⟨nn, _, _, _, m, _, cap⟩ := (constraints b a).mp ha
    rw [revenue, revenue]
    norm_num [upper]
    linarith

/-- For two bidders independently drawing values 1, 2 and 3 with probabilities 2/5, 7/20 and 1/4
and a budget of 13/10, the sole multiplier supporting winning chances 1/10, 7/10 and 7/10 is 1/5. -/
theorem rate_iff (η : ℝ) :
    Support 2 f v (13/10) η (lower (13/10)) ↔ η = 1/5 := by
  have only (z : ℝ) (s : Support 2 f v (13/10) z (lower (13/10))) : z = 1/5 := by
    have a : BOPT 2 f v (6/5) (lower (6/5)) := lower_feasible le_rfl (by norm_num)
    have c : BOPT 2 f v (7/5) (lower (7/5)) := lower_feasible (by norm_num) le_rfl
    have lo := s.best _ a.relaxed a.mono
    have hi := s.best _ c.relaxed c.mono
    simp only [adjusted, revenue, top] at lo hi
    norm_num [lower] at lo hi
    linarith
  have opt : Solves 2 f v (13/10) (lower (13/10)) :=
    (lower_unique (by norm_num) (by norm_num) _).mpr rfl
  obtain ⟨z, s⟩ := (solves_iff positive total inc pos (by norm_num)).mp opt
  exact ⟨only η, fun e => (show z = η from (only z s).trans e.symm) ▸ s⟩

/-- For two bidders independently drawing values 1, 2 and 3 with probabilities 2/5, 7/20 and 1/4 and
a common budget of 13/10, the unique one-item BOPT optimum gives value 1 a chance of 1/10, first
charges the full budget at value 2 and has sole supporting multiplier 1/5, although (6.28) gives
3/7. -/
theorem multiplier_fails :
    StrictAnti f ∧ StrictAnti (fun i => tailMass f i / f i) ∧ StrictMono (virtual f v) ∧
    (∀ q, Solves 2 f v (13/10) q ↔ q = lower (13/10)) ∧
    (∀ t, price v (lower (13/10)) t = 13/10 ↔ 1 ≤ t) ∧
    (∀ η, Support 2 f v (13/10) η (lower (13/10)) ↔ η = 1/5) ∧
    tieRate f v 0 = 3/7 ∧ ¬Support 2 f v (13/10) (tieRate f v 0) (lower (13/10)) ∧
    lower (13/10) 0 = 1/10 ∧ efficient 2 f 0 = 1/5 ∧
    ¬∃ q r, Solves 2 f v (13/10) q ∧ ∀ t, t ≤ r → q t = 0 := by
  have rate : tieRate f v 0 = 3/7 := by
    norm_num [tieRate, next0, survival, tail, sum_filter, Fin.sum_univ_three, Fin.le_def, f, v]
  have opt := lower_unique (b := 13/10) (by norm_num) (by norm_num)
  refine ⟨dec, hazard, regular, opt, ?_, rate_iff, rate, ?_, by norm_num [lower], ?_, ?_⟩
  · intro t
    obtain ⟨a, c, d⟩ := charges (lower (13/10))
    fin_cases t <;> norm_num [a, c, d, Fin.le_def] <;> norm_num [lower]
  · rw [rate_iff, rate]
    norm_num
  · norm_num [efficient, survival, tailMass, tail, sum_filter, Fin.sum_univ_three,
      Fin.le_def, f]
  · rintro ⟨q, r, h, z⟩
    have e := z 0 (Fin.zero_le r)
    rw [(opt q).mp h] at e
    norm_num [lower] at e

/-- For two bidders independently drawing values 1, 2 and 3 with probabilities 2/5, 7/20 and 1/4 and
a common budget of 83/50, the unique one-item BOPT optimum charges only value 3 the full budget and
gives value 2 a winning chance of 13/20, exceeding the efficient 23/40 even though (6.28) gives a
valid multiplier of 3/26. -/
theorem middle_fails :
    (∀ q, Solves 2 f v (83/50) q ↔ q = upper (83/50)) ∧
    (∀ t, price v (upper (83/50)) t = 83/50 ↔ t = 2) ∧
    tieRate f v 1 = 3/26 ∧ Support 2 f v (83/50) (tieRate f v 1) (upper (83/50)) ∧
    corrected f v (tieRate f v 1) 0 < 0 ∧ 0 < corrected f v (tieRate f v 1) 1 ∧
    upper (83/50) 1 = 13/20 ∧ efficient 2 f 1 = 23/40 ∧
    efficient 2 f 1 < upper (83/50) 1 := by
  have rate : tieRate f v 1 = 3/26 := by
    norm_num [tieRate, next1, survival, tail, sum_filter, Fin.sum_univ_three, Fin.le_def, f, v]
  have mid : efficient 2 f 1 = 23/40 := by
    norm_num [efficient, survival, tailMass, tail, sum_filter, Fin.sum_univ_three,
      Fin.le_def, f]
  have h : BOPT 2 f v (83/50) (upper (83/50)) := upper_feasible (by norm_num) (by norm_num)
  refine ⟨upper_unique (by norm_num) (by norm_num), ?_, rate, ?_, ?_, ?_, by norm_num [upper],
    mid, by rw [mid]; norm_num [upper]⟩
  · intro t
    obtain ⟨a, c, d⟩ := charges (upper (83/50))
    fin_cases t <;> norm_num [a, c, d] <;> norm_num [upper]
  · rw [rate]
    refine ⟨h, by norm_num, by norm_num, by rw [top]; norm_num [upper], ?_⟩
    intro q hq _
    have nn := hq.1 0
    have m := ((tails q).mp hq.2).2.1
    simp only [adjusted, revenue, top]
    norm_num [upper]
    linarith
  · rw [rate]
    norm_num [corrected, virtual, next0, f, v, tailMass, sum_filter, Fin.sum_univ_three]
  · rw [rate]
    norm_num [corrected, virtual, next1, f, v, tailMass, sum_filter, Fin.sum_univ_three]

end
end Vohra.Budget.Three
