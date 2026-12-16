module

public import Vohra.BorderLimit.Error
public import Vohra.MeasureFlow.Border

@[expose] public section

/-! Page 134. Finite tests are continuous tests on unions of bins.
In the reverse direction, lift a feasible finite lottery to continuous
reports, so the resulting interim function passes all measurable tests. -/

namespace Vohra.BorderLimit
open MeasureTheory Set
open Vohra.Continuous (Law)
noncomputable section

variable {I : Type} {n : ℕ}

def embedAll (a : I → Bin n → ℝ) (i : I) := embed (a i)

def averageAll (F : I → Law 0 1) (n : ℕ) (A : I → ℝ → ℝ) (i : I) :=
  average (F i) n (A i)

variable [Fintype I] (F : I → Law 0 1)

/-- The continuous Border region with monotone probabilities for each bidder. -/
def region : Set (I → ℝ → ℝ) :=
  {A | (∀ i, Shape (A i)) ∧ ∀ S : I → Set ℝ, (∀ i, MeasurableSet (S i)) →
    (∑ i, ∫ t in S i, A i t ∂(F i).μ) ≤ 1 - ∏ i, (1 - (F i).μ.real (S i))}

/-- The finite polytope uses the same bidders with their exact bin probabilities. -/
def grid (hf : ∀ i, (F i).Positive) (n : ℕ) : Set (I → Bin n → ℝ) :=
  {a | (∀ i, Monotone (a i)) ∧ (∀ i k, 0 ≤ a i k) ∧
    Border.IndependentCuts (Continuous.Grid.prior F hf n) a}

variable {F} {hf : ∀ i, (F i).Positive} {a : I → Bin n → ℝ} {A : I → ℝ → ℝ}

section
variable [DecidableEq I]

/-- For finite independent bidders with unit-interval densities positive almost everywhere, a monotone grid schedule passes all finite Border tests exactly when one finite lottery implements it. -/
theorem grid_iff :
    a ∈ grid F hf n ↔ (∀ i, Monotone (a i)) ∧
      Border.Reduced (Continuous.Grid.prior F hf n) a := by
  rw [Border.independent_iff]
  rfl

/-- For independent unit-interval bidders, monotone probability schedules pass every continuous Border test exactly when one feasible measurable lottery implements them at every allowed report. -/
theorem region_iff :
    A ∈ region F ↔ (∀ i, Shape (A i)) ∧
      ∃ x, Continuous.Feasible 0 1 x ∧
        ∀ i, EqOn (Continuous.interim F x i) (A i) (Icc 0 1) := by
  constructor
  · rintro ⟨ha,h⟩
    have target := Continuous.border_iff F (fun i => extend (A i))
      (fun i => (ha i).extend_mono.measurable) (fun i t _ => (ha i).extend_bounds t)
    have tests : ∀ S : I → Set ℝ, (∀ i, MeasurableSet (S i)) →
        (∑ i, ∫ t in S i, extend (A i) t ∂(F i).μ) ≤ 1 - ∏ i, (1 - (F i).μ.real (S i)) := by
      intro S hS
      refine le_trans (le_of_eq ?_) (h S hS)
      refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_restrict_of_ae ?_)
      exact (F i).ae_mem.mono fun _ ht => extend_eq _ ht
    obtain ⟨x,hx,e⟩ := target.mpr tests
    exact ⟨ha,x,hx,fun i => (e i).trans (extend_eq _)⟩
  rintro ⟨ha,x,hx,e⟩
  refine ⟨ha,fun S hS => le_trans (le_of_eq ?_) (Continuous.border F hx S hS)⟩
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_restrict_of_ae ?_)
  exact (F i).ae_mem.mono fun _ ht => (e i ht).symm

end

theorem grid_bounds (h : a ∈ grid F hf n) (i : I) (k : Bin n) : a i k ∈ Icc (0 : ℝ) 1 := by
  classical
  refine ⟨h.2.1 i k,?_⟩
  obtain ⟨_,x,hx,rfl⟩ := grid_iff.mp h
  let P := Continuous.Grid.prior F hf n
  exact (Finset.sum_le_sum (s := Finset.univ) fun r _ =>
    mul_le_of_le_one_right (P.prob_pos r).le
      ((Finset.single_le_sum (f := x (Function.update r i k))
        (fun j _ => hx.1 _ j) (Finset.mem_univ i)).trans (hx.2 _))).trans_eq P.prob_sum

/-- With independent densities positive almost everywhere on the unit interval, every feasible monotone finite interim vector extends by bins to a feasible monotone vector in the continuous model. -/
theorem embed_feasible (h : a ∈ grid F hf n) : embedAll a ∈ region F := by
  classical
  have shape (i : I) := shape_embed (h.1 i) (grid_bounds h i)
  obtain ⟨_,x,hx,e⟩ := grid_iff.mp h
  refine region_iff.mpr ⟨shape,Continuous.Grid.lift x,Continuous.Grid.lift_feasible hx,?_⟩
  intro i t _
  rw [Continuous.Grid.lift_interim F hf,e]
  rfl

/-- For independent unit-interval bidders with densities positive almost everywhere, averaging each feasible monotone interim schedule on its own bins preserves all finite Border inequalities and monotonicity. -/
theorem average_feasible (hf : ∀ i, (F i).Positive) (h : A ∈ region F) (n : ℕ) :
    averageAll F n A ∈ grid F hf n := by
  have between (i : I) := between_average (F i) (hf i) (h.1 i) n
  refine ⟨fun i => (between i).mono (h.1 i),fun i k => ((between i).bounds (h.1 i) k).1,?_⟩
  intro s
  change (∑ i, Border.mass (mass (F i) n) (average (F i) n (A i)) (s i)) ≤
    1 - ∏ i, Border.outside (mass (F i) n) (s i)
  have he (i : I) := mass_average (F i) (hf i) ((h.1 i).integrable (F i)) (s i)
  simp_rw [he,outside_cells]
  exact h.2 (fun i => cells (s i)) fun i => cells_measurable _

/-- For positive unit-interval densities the finite Border polytope is exactly the image of the continuous monotone region under bidder-specific bin averaging. -/
theorem grid_image (F : I → Law 0 1) (hf : ∀ i, (F i).Positive) (n : ℕ) :
    averageAll F n '' region F = grid F hf n := by
  ext a
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact average_feasible hf hA n
  intro h
  exact ⟨embedAll a,embed_feasible h,funext fun i => average_embed (F i) (hf i) (a i)⟩

end
end Vohra.BorderLimit
