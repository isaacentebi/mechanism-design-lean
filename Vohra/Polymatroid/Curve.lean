module

public import Vohra.Polymatroid.Concave

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border
noncomputable section

variable {J : Type} [Fintype J] [LinearOrder J] {b r : J → ℝ} {q : ℝ}

/-- Quantity assigned to a segment when filling higher-index segments first. -/
def fill (b : J → ℝ) (q : ℝ) := drop (fun j => min q (∑ k ∈ tail j, b k))

/-- The piecewise linear return from filling segments of widths b and slopes r, highest index first.
-/
def curve (b r : J → ℝ) (q : ℝ) := score r (fill b q)

/-- For finitely many ordered segments and a nonnegative target, a segment’s fill equals the total
width at and above its index minus the width strictly above, with each total capped at the target
before subtraction. -/
theorem fill_eq (b : J → ℝ) (hq : 0 ≤ q) (j : J) :
    fill b q j =
      min q (b j + ∑ k ∈ (tail j).erase j, b k) - min q (∑ k ∈ (tail j).erase j, b k) := by
  rw [fill, drop, ← add_sum_erase (tail j) b (mem_tail.mpr le_rfl), erase_tail]
  split <;> simp [hq]

/-- For finitely many ordered segments with nonnegative widths and a nonnegative target, filling
higher indices first assigns each segment an amount between zero and its width. -/
theorem fill_bounds (nn : ∀ j, 0 ≤ b j) (hq : 0 ≤ q) (j : J) :
    0 ≤ fill b q j ∧ fill b q j ≤ b j := by
  rw [fill_eq b hq]
  refine ⟨sub_nonneg.mpr (min_le_min le_rfl (le_add_of_nonneg_left (nn _))), ?_⟩
  rw [sub_le_iff_le_add, ← min_add_add_left]
  exact min_le_min (le_add_of_nonneg_left (nn _)) le_rfl

variable [Nonempty J]

/-- On a nonempty finite ordered set of segments, the amounts given by the descending fill formula
sum to the target whenever it does not exceed the sum of the widths. -/
theorem fill_total (b : J → ℝ) (hq : q ≤ ∑ j, b j) : ∑ j, fill b q j = q := by
  let m := (univ : Finset J).min' univ_nonempty
  have full : tail m = univ := by
    ext j
    exact iff_of_true (mem_tail.mpr (min'_le _ _ (mem_univ j))) (mem_univ j)
  have e := drop_total (fun j => min q (∑ k ∈ tail j, b k)) m
  rw [full, min_eq_left hq] at e
  exact e

/-- Among amounts between zero and the given widths with fixed total, filling the largest rates
first maximizes the sum of rates times amounts, including negative rates. -/
theorem fill_best (mono : Monotone r) {y : J → ℝ}
    (nn : ∀ j, 0 ≤ y j) (cap : ∀ j, y j ≤ b j) :
    score r y ≤ curve b r (∑ j, y j) := by
  let q := ∑ j, y j
  let m := (univ : Finset J).min' univ_nonempty
  let w (j : J) := r j - r m
  have hw : Monotone w := fun _ _ h => sub_le_sub_right (mono h) _
  have nonneg (j : J) : 0 ≤ w j := sub_nonneg.mpr (mono (min'_le _ _ (mem_univ j)))
  have dom (j : J) : ∑ k ∈ tail j, y k ≤ ∑ k ∈ tail j, fill b q k := by
    rw [fill, drop_total]
    exact le_min (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => nn k))
      (sum_le_sum fun k _ => cap k)
  have cmp := compare_scores hw nn (fun j lt => ((nonneg j).not_gt lt).elim)
    (fun j _ => dom j)
  have total : ∑ j, fill b q j = q := fill_total b (sum_le_sum fun j _ => cap j)
  simp only [w, sub_mul, sum_sub_distrib, ← mul_sum, total] at cmp
  exact (sub_le_sub_iff_right _).mp cmp

/-- For nonnegative widths and arbitrary real rates on finitely many segments, filling in decreasing
order of rates defines a concave piecewise linear return. -/
theorem curve_concave (nn : ∀ j, 0 ≤ b j) (mono : Monotone r) :
    ConcaveOn ℝ (Set.Icc 0 (∑ j, b j)) (curve b r) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a c ha hc one
  let z := a • fill b x + c • fill b y
  have low (j : J) : 0 ≤ z j := add_nonneg
    (mul_nonneg ha (fill_bounds nn hx.1 j).1) (mul_nonneg hc (fill_bounds nn hy.1 j).1)
  have high (j : J) : z j ≤ b j := weighted_bound ha hc one
    (fill_bounds nn hx.1 j).2 (fill_bounds nn hy.1 j).2
  have eq : score r z = a * curve b r x + c * curve b r y := by
    simp only [curve, score, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have bound := fill_best mono low high
  rw [eq, show ∑ j, z j = a * x + c * y by
    unfold z
    rw [sum_mix, fill_total b hx.2, fill_total b hy.2]] at bound
  exact bound

end
end Vohra.Polymatroid
