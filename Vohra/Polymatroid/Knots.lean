module

public import Vohra.Polymatroid.Curve

@[expose] public section

namespace Vohra.Polymatroid.Grid
open Finset Border Optimal
noncomputable section

variable {J : Type} [Fintype J] [LinearOrder J] {d q : ℝ}

/-- The endpoints of the interval used by segment j on a uniform grid, highest segment first. -/
def right (d : ℝ) (j : J) := ∑ _ ∈ tail j, d
def left (d : ℝ) (j : J) := ∑ _ ∈ (tail j).erase j, d

def rate (d : ℝ) (u : ℝ → ℝ) (j : J) := (u (right d j) - u (left d j)) / d

/-- On a finite uniform grid, each right endpoint equals the left endpoint plus the step size. -/
theorem step (d : ℝ) (j : J) : right d j = d + left d j :=
  (add_sum_erase (tail j) (fun _ => d) (mem_tail.mpr le_rfl)).symm

/-- On a finite uniform grid filled in descending index order, a segment starts at the end of the
next higher index or at zero if its index is highest. -/
theorem previous (d : ℝ) (j : J) :
    left d j = if j < nextType j then right d (nextType j) else 0 := by
  rw [left, erase_tail]
  split <;> simp [right]

/-- For two distinct indices on a finite uniform grid with nonnegative step size, the higher index’s
right endpoint is at most the lower index’s left endpoint. -/
theorem precedes (hd : 0 ≤ d) {i j : J} (lt : i < j) : right d j ≤ left d i := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hd)
  intro k hk
  have e := lt.trans_le (mem_tail.mp hk)
  exact mem_erase.mpr ⟨e.ne', mem_tail.mpr e.le⟩

/-- On a finite uniform grid with nonnegative step size, each segment’s left endpoint lies between
zero and its right endpoint, which is at most the grid’s total width. -/
theorem endpoints (hd : 0 ≤ d) (j : J) :
    0 ≤ left d j ∧ left d j ≤ right d j ∧ right d j ≤ ∑ _ : J, d := by
  exact ⟨sum_nonneg fun _ _ => hd, by rw [step]; linarith,
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hd)⟩

/-- On a nonempty finite uniform grid, every quantity between zero and the total width lies between
the endpoints of at least one segment. -/
theorem bracket [Nonempty J] (hq : 0 ≤ q) (cap : q ≤ ∑ _ : J, d) :
    ∃ j : J, left d j ≤ q ∧ q ≤ right d j := by
  let m := (univ : Finset J).min' univ_nonempty
  have full : tail m = univ := by
    ext j
    exact iff_of_true (mem_tail.mpr (min'_le _ _ (mem_univ j))) (mem_univ j)
  have ne : (univ.filter fun j : J => q ≤ right d j).Nonempty :=
    ⟨m, mem_filter.mpr ⟨mem_univ _, by rwa [right, full]⟩⟩
  obtain ⟨j, hj, top⟩ := exists_max_image _ id ne
  refine ⟨j, ?_, (mem_filter.mp hj).2⟩
  rw [previous]
  split
  · rename_i h
    exact le_of_not_gt fun e => h.not_ge (top _ (mem_filter.mpr ⟨mem_univ _, e.le⟩))
  · exact hq

/-- On a positive uniform grid, using each interval's chord slope gives its linear interpolation up
to the constant value at zero. -/
theorem interpolate (hd : 0 < d) (hq : 0 ≤ q) (u : ℝ → ℝ) {j : J}
    (low : left d j ≤ q) (high : q ≤ right d j) :
    curve (fun _ : J => d) (rate d u) q + u 0 =
      u (left d j) + rate d u j * (q - left d j) := by
  let b := fun _ : J => d
  let v (k : J) := u (right d k) - u 0
  have completed (k : J) : rate d u k * d = drop v k := by
    rw [rate, div_mul_cancel₀ _ hd.ne', drop, previous]
    unfold v
    split <;> ring
  have endSum : ∑ k ∈ tail j, rate d u k * d = v j :=
    (sum_congr rfl fun k _ => completed k).trans (drop_total v j)
  have amounts (k : J) : fill b q k = min q (right d k) - min q (left d k) := by
    rw [step]
    exact fill_eq b hq k
  have active : fill b q j = q - left d j := by
    rw [amounts, min_eq_left high, min_eq_right low]
  have early (k : J) (e : k < j) : fill b q k = 0 := by
    have le := high.trans (precedes hd.le e)
    rw [amounts, min_eq_left (le.trans (endpoints hd.le k).2.1), min_eq_left le, sub_self]
  have late (k : J) (e : j < k) : fill b q k = d := by
    have le := (precedes hd.le e).trans low
    have cap := (endpoints hd.le k).2.1.trans le
    rw [amounts, min_eq_right le, min_eq_right cap, step, add_sub_cancel_right]
  have rest : ∑ k ∈ (tail j).erase j, rate d u k * fill b q k = u (left d j) - u 0 := by
    have same : ∑ k ∈ (tail j).erase j, rate d u k * fill b q k =
        ∑ k ∈ (tail j).erase j, rate d u k * d := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨ne, mem⟩ := mem_erase.mp hk
      rw [late k ((mem_tail.mp mem).lt_of_ne (Ne.symm ne))]
    rw [same]
    rw [← add_sum_erase _ _ (show j ∈ tail j from mem_tail.mpr le_rfl), rate, div_mul_cancel₀ _ hd.ne'] at endSum
    unfold v at endSum
    linarith
  have sub : ∑ k ∈ tail j, rate d u k * fill b q k = curve b (rate d u) q :=
    sum_subset (subset_univ _) fun k _ hk => by rw [early k (lt_of_not_ge (mt mem_tail.mpr hk)), mul_zero]
  change curve b (rate d u) q + u 0 = _
  rw [← sub, ← add_sum_erase _ _ (show j ∈ tail j from mem_tail.mpr le_rfl), active, rest]
  ring

end
end Vohra.Polymatroid.Grid
