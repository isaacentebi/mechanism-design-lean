module

public import Vohra.DiscreteCases.ZeroScore
public import Vohra.Border.Multipliers

@[expose] public section

/-! The arbitrary-score extension of Theorem 6.2.8 on page 128.
The example uses scores 1 and −3 as objective coefficients before
weighting by the two equal masses. They are not virtual values from
the sale with values 1 and 2. -/

namespace Vohra.DiscreteCases
open Finset Optimal Border
noncomputable section

def raw := vector 1 (-3)

/-- For two equal masses and raw scores 1 and −3, the unique monotone
ironing with exact pooled payoffs gives both types score −1. -/
theorem ironing_iff (w : Bool → ℝ) :
    Ironed half raw w ↔ w = fun _ => -1 := by
  constructor
  · intro iron
    have total := iron.exact_on_pools (fun _ => 1) (fun _ _ _ => rfl)
    norm_num [half, raw, vector, Fintype.sum_bool] at total
    have eq : w false = w true := by
      by_contra ne
      have pooled : Pooled w (vector 1 0) := by
        intro i j
        cases i <;> cases j <;> simp [ne, Ne.symm ne]
      have low := iron.exact_on_pools _ pooled
      norm_num [half, raw, vector, Fintype.sum_bool] at low
      linarith [iron.mono (show false ≤ true by decide)]
    funext t
    cases t <;> linarith
  · rintro rfl
    refine ⟨monotone_const, ?_, ?_⟩
    · intro q hq
      norm_num [half, raw, vector, Fintype.sum_bool]
      linarith [hq (show false ≤ true by decide)]
    · intro q hq
      norm_num [half, raw, vector, Fintype.sum_bool]
      linarith [hq false true rfl]

/-- At multiplier k on the single monotonicity constraint, these are
exactly the two coefficients after dividing out the type masses. -/
def adjusted (k : ℝ) := vector (1 - 2*k) (-3 + 2*k)

/-- For two equally likely types with scores 1 and −3, the Lagrangian for any allocation and
multipliers equals the weighted payoff with scores 1 − 2k and −3 + 2k, where k is the multiplier on
the lower type’s monotonicity constraint. -/
theorem adjusted_eq (l x : Bool → ℝ) :
    lagrangian half raw l x = payoff half (adjusted (l false)) x := by
  have high : nextType true = true :=
    le_antisymm (by cases nextType true <;> decide) (le_next _)
  norm_num [lagrangian, payoff, Fintype.sum_bool, half, raw, adjusted, vector, next_low, high]
  ring

private theorem raw_nonpos {q : Bool → ℝ} (nn : ∀ t, 0 ≤ q t) (mono : Monotone q) :
    payoff half raw q ≤ 0 := by
  norm_num [payoff, half, raw, vector, Fintype.sum_bool]
  linarith [nn false, mono (show false ≤ true by decide)]

private theorem zero_relaxed : Relaxed 2 half 0 :=
  ⟨fun _ => le_rfl, (tails _).mpr (by norm_num)⟩

/-- For one object and two bidders independently drawing two equally likely ordered types with
scores 1 and −3, withholding always is the unique way to maximize expected score among common
nonnegative nondecreasing interim chances satisfying both upper-tail bounds. -/
theorem raw_optimal_iff (a : Bool → ℝ) :
    (a ∈ Polymatroid.region 2 half ∧ ∀ x ∈ Polymatroid.region 2 half,
      payoff half raw x ≤ payoff half raw a) ↔ a = 0 := by
  constructor
  · rintro ⟨⟨h, m⟩, best⟩
    have lb := best 0 ⟨zero_relaxed, fun _ _ _ => le_rfl⟩
    norm_num [payoff, half, raw, vector, Fintype.sum_bool] at lb
    funext t
    simp only [Pi.zero_apply]
    cases t <;> linarith [h.1 false, m (show false ≤ true by decide)]
  · rintro rfl
    refine ⟨⟨zero_relaxed, fun _ _ _ => le_rfl⟩, ?_⟩
    intro x hx
    exact (raw_nonpos hx.1.1 hx.2).trans_eq (by simp [payoff])

private theorem low_relaxed : Relaxed 2 half (vector (1/2) 0) := by
  refine ⟨?_, (tails _).mpr ?_⟩
  · intro t
    cases t <;> norm_num [vector]
  · norm_num [vector]

private theorem high_relaxed : Relaxed 2 half (vector 0 (1/2)) := by
  refine ⟨?_, (tails _).mpr ?_⟩
  · intro t
    cases t <;> norm_num [vector]
  · norm_num [vector]

/-- For one object and two independent draws of equally likely ordered types with scores 1 and −3,
the optimum over common nonnegative nondecreasing interim chances satisfying both upper-tail bounds
is zero for each type, the optimal ordering multiplier ranges from 1/2 through 3/2 and the unused
top multiplier can be any nonnegative number. -/
theorem saddle_iff (l a : Bool → ℝ) :
    Saddle 2 half raw l a ↔
      a = 0 ∧ 1/2 ≤ l false ∧ l false ≤ 3/2 ∧ 0 ≤ l true := by
  constructor
  · intro h
    have nonpos := raw_nonpos h.feasible.1 h.monotone
    have lo := (h.best _ low_relaxed).trans nonpos
    have hi := (h.best _ high_relaxed).trans nonpos
    rw [adjusted_eq] at lo hi
    norm_num [payoff, half, adjusted, vector, Fintype.sum_bool] at lo hi
    refine ⟨?_, by linarith, by linarith, h.nonnegative _⟩
    exact (raw_optimal_iff a).mp ⟨⟨h.feasible, h.monotone⟩, fun _ hx => h.optimal hx.1 hx.2⟩
  · rintro ⟨rfl, lo, hi, pos⟩
    refine ⟨zero_relaxed,
      (fun _ _ _ => le_rfl), ?_, ?_, ?_, ?_⟩
    · intro t
      cases t <;> linarith
    · simp [lagrangian]
    · intro x hx
      rw [adjusted_eq]
      simp only [payoff, Pi.zero_apply, mul_zero, sum_const_zero]
      apply sum_nonpos
      intro i _
      have hn : adjusted (l false) i ≤ 0 := by
        cases i <;> norm_num [adjusted, vector] <;> linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num [half]) hn) (hx.1 _)
    · intro k _
      simp [lagrangian]

/-- For one object and two independent draws of equally likely ordered types with scores 1 and −3,
ironing gives both types −1 at multiplier 1 and every optimal multiplier for ordering the common
nonnegative interim chances subject to both upper-tail bounds leaves both scores nonpositive. -/
theorem no_positive_score :
    Ironed half raw (fun _ => -1) ∧
    penalty half raw (fun _ => -1) = vector 1 0 ∧
    adjusted 1 = (fun _ => -1) ∧ Saddle 2 half raw (vector 1 0) 0 ∧
    ∀ l a, Saddle 2 half raw l a → ¬∃ t, 0 < adjusted (l false) t := by
  refine ⟨(ironing_iff _).mpr rfl, ?_, ?_, (saddle_iff _ _).mpr ?_, ?_⟩
  · funext i
    simp only [penalty, sum_filter, Fintype.sum_bool]
    cases i <;> norm_num [half, raw, vector, show ¬true ≤ false by decide]
  · funext t
    cases t <;> norm_num [adjusted, vector]
  · norm_num [vector]
  · rintro l a h ⟨t, ht⟩
    obtain ⟨_, lo, hi, _⟩ := (saddle_iff _ _).mp h
    cases t <;> norm_num [adjusted, vector] at ht <;> linarith

end
end Vohra.DiscreteCases
