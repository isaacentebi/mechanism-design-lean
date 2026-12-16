module

public import Vohra.Voluntary.Distances

@[expose] public section

/-! The allocation table stays fixed. Nonnegative weights need not
sum to one, so one proof covers both priors and weighted totals. -/

namespace Vohra.Checker
open IC Finset
variable {n : ℕ} {U : Input n} {q w : Fin n → ℝ} {p : Fin n → ℚ}

/-- For any finite rational table, every truthful voluntary real payment schedule earns weakly less under any nonnegative prior than the computed highest charges for the fixed allocation. -/
theorem highest_revenue (hw : ∀ i, 0 ≤ w i) (hq : Honest (realTable U) q)
    (hi : IR (realTable U) q) :
    ∑ i, w i * q i ≤ ∑ i, w i * (highest U i : ℝ) :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (highest_dominates hq hi i) (hw i)

/-- Under a nonnegative prior on a fixed finite rational table, a truthful voluntary real schedule attains maximum revenue exactly when it agrees with the highest charges on every type of positive weight. -/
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

/-- With a strictly positive prior on a finite rational table, only the computed highest prices can maximize revenue among truthful voluntary real charges for the fixed allocation. -/
theorem highest_revenue_unique (hw : ∀ i, 0 < w i) (hq : Honest (realTable U) q)
    (hi : IR (realTable U) q) :
    (∑ i, w i * q i) = (∑ i, w i * (highest U i : ℝ)) ↔
      q = fun i => (highest U i : ℝ) := by
  rw [highest_revenue_eq_iff (fun i => (hw i).le) hq hi]
  exact ⟨fun h => funext fun i => h i (hw i),fun h i _ => congrFun h i⟩

/-- Whenever the original checker returns charges, every nonnegative prior has a greatest attainable revenue under real truthful charges and participation at zero, attained by the new rational schedule. -/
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

/-- For any finite rational table the combined checker either certifies a negative cycle excluding all real charges or returns truthful baseline prices and the greatest truthful voluntary real schedule, rational and optimal for every nonnegative prior. -/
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
