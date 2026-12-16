module

public import Vohra.BorderLimit.Sharp

@[expose] public section

/-! What happens if the book's Border inequalities are taken alone,
without monotonicity? On the upper half (by probability) of each bin
pool the upper reports, giving zero on the lower half.
Every schedule constant on these bins is then separated in L¹. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Filter Vohra.Continuous.Grid
open Vohra.Continuous (Law)
noncomputable section

variable (F : Law 0 1) (m : ℕ)

/-- Drop monotonicity but retain the probability bounds and all measurable Border tests. -/
def unrestricted := rep F '' {A | Measurable A ∧ (∀ t, A t ∈ Icc (0 : ℝ) 1) ∧
  Continuous.Cuts.Inequalities F m A}

/-- The finite common Border tests and probability bounds, without monotonicity. -/
def unrestrictedGrid (n : ℕ) := (fun a => rep F (embed a)) ''
  {a : Bin n → ℝ | (∀ k, a k ∈ Icc (0 : ℝ) 1) ∧ Border.Inequalities m (mass F n) a}

def median (n : ℕ) (k : Bin n) := (bisect F k).choose

theorem median_spec {n : ℕ} (k : Bin n) : Bisects F k (median F n k) :=
  (bisect F k).choose_spec

def height : ℝ := 2 * quota m (1/2)

def alternating (n : ℕ) (t : ℝ) := jump (height m) (embed (median F n) t) t

theorem alternating_measurable (n : ℕ) : Measurable (alternating F m n) := by
  have between : Between id (median F n) := fun k => (median_spec F k).mem
  have hm := between.mono (show Shape id from ⟨monotone_id.monotoneOn _,fun _ ht => ht⟩)
  have he : Measurable (embed (median F n)) := (hm.comp (index_mono n)).measurable
  exact Measurable.ite (measurableSet_lt he measurable_id) measurable_const measurable_const

theorem bounded_integrable {A : ℝ → ℝ} (ha : Measurable A)
    (hb : ∀ t, A t ∈ Icc (0 : ℝ) 1) : Integrable A F.μ := by
  refine (integrable_const (1 : ℝ)).mono' ha.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb t).1]
    exact (hb t).2

variable [NeZero m] (n : ℕ)

theorem half_quota_pos : 0 < quota m (1/2) := quota_pos m (by norm_num) (by norm_num)

theorem height_bounds : height m ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg zero_le_two (half_quota_pos m).le,
    by unfold height; linarith [quota_upper m (p := 1/2) (by norm_num)]⟩

theorem alternating_bounds (t : ℝ) : alternating F m n t ∈ Icc (0 : ℝ) 1 := by
  unfold alternating jump
  split
  · exact height_bounds m
  exact left_mem_Icc.mpr zero_le_one

theorem alternating_integrable : Integrable (alternating F m n) F.μ :=
  bounded_integrable F (alternating_measurable F m n) (alternating_bounds F m n)

/-- Under any common unit-interval density and positive bidder count, the L¹ distance of the alternating schedule from a step schedule sums the errors on each bin’s two equally likely halves. -/
theorem alternating_formula (a : Bin n → ℝ) :
    dist (rep F (alternating F m n)) (rep F (embed a)) =
      ∑ k, mass F n k / 2 * (|a k| + |height m - a k|) := by
  have hi := alternating_integrable F m n
  rw [dist_rep F hi (integrable_embed F _),split_error F hi]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : EqOn (fun t => |alternating F m n t - a k|)
      (fun t => |jump (height m) (median F n k) t - a k|) (cell k) := by
    intro t ht
    simp only [alternating,embed_on _ ht]
  rw [setIntegral_congr_fun (cell_measurable k) he,
    (median_spec F k).cell_error F (height_bounds m)]

/-- For m positive and any common unit-interval density, the alternating schedule gives each bidder unconditional winning probability (1 − 2⁻ᵐ)/m. -/
theorem alternating_total :
    (∫ t, alternating F m n t ∂F.μ) = quota m (1/2) := by
  have e := alternating_formula F m n (fun _ => 0)
  rw [dist_rep F (alternating_integrable F m n) (integrable_embed F _)] at e
  have nonneg (t : ℝ) := (alternating_bounds F m n t).1
  simp only [embed,Function.comp_apply,sub_zero,abs_of_nonneg (nonneg _),abs_zero,
    abs_of_nonneg (height_bounds m).1,zero_add] at e
  rw [e,← Finset.sum_mul,← Finset.sum_div,mass_total,height]
  ring

/-- Under any common unit-interval density and positive bidder count, pooling the upper probability halves of all bins and awarding zero on the lower halves satisfies every Border inequality. -/
theorem alternating_tests : Continuous.Cuts.Inequalities F m (alternating F m n) := by
  apply (Continuous.Cuts.measure_iff F m _).mpr
  intro S hS
  have hi := alternating_integrable F m n
  rw [mul_comm (m : ℝ),← le_div_iff₀ (count_pos m)]
  rcases le_total (F.μ.real S) (1/2) with h|h
  · have bound : (∫ t in S, alternating F m n t ∂F.μ) ≤ ∫ _t in S, height m ∂F.μ := by
      apply integral_mono hi.integrableOn (integrable_const _)
      intro t
      unfold alternating jump
      split
      · exact le_rfl
      exact (height_bounds m).1
    rw [setIntegral_const,smul_eq_mul] at bound
    exact bound.trans (quota_chord m measureReal_nonneg h (by norm_num)
      (by unfold height; exact le_of_eq (by ring)))
  have cmp : (∫ t in S, alternating F m n t ∂F.μ) ≤ ∫ t, alternating F m n t ∂F.μ := by
    rw [← integral_indicator hS]
    refine integral_mono (hi.indicator hS) hi fun t => ?_
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht]
    rw [indicator_of_notMem ht]
    exact (alternating_bounds F m n t).1
  rw [alternating_total] at cmp
  exact cmp.trans (quota_mono m h measureReal_le_one)

theorem alternating_mem : rep F (alternating F m n) ∈ unrestricted F m :=
  ⟨_,⟨alternating_measurable F m n,alternating_bounds F m n,alternating_tests F m n⟩,rfl⟩

/-- For a positive number of independent bidders sharing any unit-interval density, an anonymous lottery can implement the alternating example at every report, including each bin boundary. -/
theorem alternating_anonymous :
    ∃ x : Optimal.Rule (Fin m) ℝ, Continuous.Feasible 0 1 x ∧ Border.Anonymous x ∧
      ∀ i, EqOn (Continuous.interim (fun _ => F) x i) (alternating F m n) (Icc 0 1) := by
  rw [Continuous.border_iid_iff (Fin m) F _ (alternating_measurable F m n)
    (fun t _ => alternating_bounds F m n t),Fintype.card_fin]
  exact alternating_tests F m n

/-- Without monotonicity, for m positive and any common unit-interval density, the alternating feasible schedule has L¹ error at least (1 − 2⁻ᵐ)/m against every schedule constant on the same bins. -/
theorem alternating_dist (a : Bin n → ℝ) :
    quota m (1 / 2) ≤ dist (rep F (alternating F m n)) (rep F (embed a)) := by
  rw [alternating_formula]
  calc
    _ = ∑ k, mass F n k / 2 * height m := by
      rw [← Finset.sum_mul,← Finset.sum_div,mass_total,height]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left ?_ (div_nonneg measureReal_nonneg zero_le_two)
      linarith [le_abs_self (a k),le_abs_self (height m - a k)]

end
end Vohra.BorderLimit
