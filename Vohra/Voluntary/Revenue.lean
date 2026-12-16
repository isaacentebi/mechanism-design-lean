module

public import Vohra.Voluntary.Distances

@[expose] public section

/-! The allocation table stays fixed. Nonnegative weights need not
sum to one, so one proof covers both priors and weighted totals. -/

namespace Vohra.Checker
open IC Finset
variable {n : ℕ} {U : Input n} {q w : Fin n → ℝ} {p : Fin n → ℚ}

/-- For a fixed finite table of rational private values and any nonnegative type weights, no real
charges making honesty maximize value minus charge and leaving every type at least zero payoff
earn more weighted revenue than the computed highest charges. -/
theorem highest_revenue (hw : ∀ i, 0 ≤ w i) (hq : Honest (realTable U) q)
    (hi : IR (realTable U) q) :
    ∑ i, w i * q i ≤ ∑ i, w i * (highest U i : ℝ) :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (highest_dominates hq hi i) (hw i)

/-- For a fixed finite table of rational private values and any nonnegative type weights, real
charges that make honesty maximize value minus charge and give each type at least zero payoff earn
the maximum weighted revenue exactly when they match the highest charges on every type of positive
weight. -/
theorem highest_revenue_eq_iff (hw : ∀ i, 0 ≤ w i) (hq : Honest (realTable U) q)
    (hi : IR (realTable U) q) :
    (∑ i, w i * q i) = (∑ i, w i * (highest U i : ℝ)) ↔
      ∀ i, 0 < w i → q i = (highest U i : ℝ) := by
  rw [sum_eq_sum_iff_of_le (fun i _ =>
    mul_le_mul_of_nonneg_left (highest_dominates hq hi i) (hw i))]
  constructor
  · intro h i hp
    exact mul_left_cancel₀ hp.ne' (h i (mem_univ i))
  intro h i _
  rcases (hw i).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul]
  rw [h i hp]

/-- For a fixed finite table of rational private values with strictly positive weight on every
type, only the computed highest charges maximize weighted revenue among real charges making
honesty maximize value minus charge and leaving every type at least zero payoff. -/
theorem highest_revenue_unique (hw : ∀ i, 0 < w i) (hq : Honest (realTable U) q)
    (hi : IR (realTable U) q) :
    (∑ i, w i * q i) = (∑ i, w i * (highest U i : ℝ)) ↔
      q = fun i => (highest U i : ℝ) := by
  rw [highest_revenue_eq_iff (fun i => (hw i).le) hq hi]
  exact ⟨fun h => funext fun i => h i (hw i),fun h i _ => congrFun h i⟩

/-- When the checker returns prices for a fixed finite table of rational private values, its
highest rational charges maximize revenue for every set of nonnegative type weights among real
schedules that make honesty maximize value minus charge and leave every type at least zero payoff. -/
theorem highest_revenue_of_solve (h : solve U = .payments p) (hw : ∀ i, 0 ≤ w i) :
    IsGreatest {z : ℝ | ∃ q : Fin n → ℝ, Honest (realTable U) q ∧ IR (realTable U) q ∧
      z = ∑ i, w i * q i} (∑ i, w i * (highest U i : ℝ)) := by
  obtain ⟨hq,hi⟩ := (highest_of_solve h).2.2.1
  refine ⟨⟨_,hq,hi,rfl⟩,?_⟩
  rintro _ ⟨_,hon,vol,rfl⟩
  exact highest_revenue hw hon vol

def HighestCorrect (U : Input n) : VoluntaryAnswer n → Prop
  | .payments p best =>
      Correct U (.payments p) ∧ Honest U best ∧ IR U best ∧
      IsGreatest {q : Fin n → ℝ | Honest (realTable U) q ∧ IR (realTable U) q}
        (fun i => (best i : ℝ)) ∧
      ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ∀ q : Fin n → ℝ,
        Honest (realTable U) q → IR (realTable U) q →
        ∑ i, w i * q i ≤ ∑ i, w i * (best i : ℝ)
  | .cycle i moves weight => Correct U (.cycle i moves weight)

/-- For a fixed finite table of rational private values and payoffs equal to value minus charge,
the combined checker returns a negative cycle ruling out truthful real charges or gives truthful
baseline prices and the highest truthful prices consistent with a zero outside option, which are
rational and maximize revenue for every set of nonnegative type weights. -/
theorem solveWithHighest_correct (U : Input n) : HighestCorrect U (solveWithHighest U) := by
  rw [solveWithHighest_eq]
  have hc := solve_correct U
  cases h : solve U with
  | payments p =>
    rw [h] at hc
    obtain ⟨hh,hi,hg⟩ := highest_of_solve h
    exact ⟨hc,hh,hi,hg,fun _ hw _ => highest_revenue hw⟩
  | cycle i m w =>
    rw [h] at hc
    exact hc

end Vohra.Checker
