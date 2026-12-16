module

public import Vohra.Border.Tails

@[expose] public section

/-! Theorem 6.2.7 and the triangular program P. Rather than moving
possibly unavailable mass out of a neighboring type, we construct a
solution and certify it by summation by parts. -/

namespace Vohra.Border
open Finset Optimal
noncomputable section

variable {T : Type} [LinearOrder T] [Fintype T]

@[simp] theorem mem_tail {i t : T} : t ∈ tail i ↔ i ≤ t := by simp [tail]

/-- Difference from the next higher type, or the full last entry. -/
def drop (b : T → ℝ) (i : T) := b i - if i < nextType i then b (nextType i) else 0

theorem drop_nonneg {b : T → ℝ} (nn : ∀ i, 0 ≤ b i) (dec : Antitone b) (i : T) :
    0 ≤ drop b i := by
  unfold drop
  split
  · exact sub_nonneg.mpr (dec (le_next i))
  · simpa using nn i

/-- On a finite ordered set, summing each entry minus its successor over an upper tail recovers the
first entry of the tail when the last entry is followed by zero. -/
theorem drop_total (b : T → ℝ) (i : T) : ∑ j ∈ tail i, drop b j = b i := by
  suffices ∀ n : ℕ, ∀ i : T, (tail i).card ≤ n → ∑ j ∈ tail i, drop b j = b i from
    this _ i le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hi
    have mem : i ∈ tail i := mem_tail.mpr le_rfl
    rw [← add_sum_erase _ _ mem, drop]
    split
    · rename_i k
      have e : (tail i).erase i = tail (nextType i) := by
        ext t
        rw [mem_erase, mem_tail, mem_tail]
        exact ⟨fun h => next_le (lt_of_le_of_ne h.2 (Ne.symm h.1)),
          fun h => ⟨(k.trans_le h).ne', k.le.trans h⟩⟩
      have lt : (tail (nextType i)).card < n := by
        rw [← e]
        exact (card_erase_lt_of_mem mem).trans_le hi
      rw [e, ih _ lt _ le_rfl]
      ring
    · rename_i k
      have e : (tail i).erase i = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        have h := mem_erase.mp hj
        exact k (lt_next (lt_of_le_of_ne (mem_tail.mp h.2) (Ne.symm h.1)))
      simp [e]

def rise (b : T → ℝ) : T → ℝ := drop (T := Tᵒᵈ) b

/-- For two real sequences on a finite ordered set, their dot product equals the sum over indices of
the first sequence’s change from the preceding entry, initially zero, times the second sequence’s
upper-tail total. -/
theorem parts (w x : T → ℝ) :
    ∑ i, w i * x i = ∑ r, rise w r * ∑ i ∈ tail r, x i := by
  simp only [tail, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have e : ∑ r with r ≤ i, rise w r = w i := drop_total (T := Tᵒᵈ) w i
  rw [← sum_filter, ← sum_mul, e]

def Jump (w : T → ℝ) (r : T) := 0 < w r ∧ ∀ j, j < r → w j < w r

theorem rise_positive {w : T → ℝ} (mono : Monotone w) {i : T}
    (h : 0 < rise (fun t => max (w t) 0) i) : Jump w i := by
  let k : T := nextType (T := Tᵒᵈ) i
  change 0 < max (w i) 0 - (if k < i then max (w k) 0 else 0) at h
  have pos : 0 < w i := by
    by_contra! e
    rw [max_eq_right e] at h
    split at h
    · linarith [le_max_right (w k) 0]
    · linarith
  refine ⟨pos, fun j e => ?_⟩
  have l : k < i := lt_next (T := Tᵒᵈ) e
  have m : j ≤ k := next_le (T := Tᵒᵈ) e
  rw [ite_eq_left l, max_eq_left pos.le] at h
  exact (mono m).trans_lt ((le_max_left _ _).trans_lt (sub_pos.mp h))

/-- For nondecreasing scores, a vector dominates every
nonnegative rival in total score if it assigns zero at negative scores
and its upper-tail totals dominate at every strictly positive score jump. -/
theorem compare_scores {w x y : T → ℝ} (mono : Monotone w) (nx : ∀ i, 0 ≤ x i)
    (zero : ∀ i, w i < 0 → y i = 0)
    (bind : ∀ r, Jump w r → ∑ i ∈ tail r, x i ≤ ∑ i ∈ tail r, y i) :
    ∑ i, w i * x i ≤ ∑ i, w i * y i := by
  let u := fun t => max (w t) 0
  have nn (i : T) : 0 ≤ rise u i := drop_nonneg (T := Tᵒᵈ)
    (fun _ => le_max_right _ _) (fun _ _ h => max_le_max (mono h) le_rfl) i
  calc
    _ ≤ ∑ i, u i * x i := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (le_max_left _ _) (nx _)
    _ ≤ ∑ i, u i * y i := by
      rw [parts u x, parts u y]
      apply sum_le_sum
      intro r _
      rcases (nn r).eq_or_lt with e | e
      · rw [← e, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (bind r (rise_positive mono e)) e.le
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rcases lt_or_ge (w i) 0 with k | k
      · rw [zero i k, mul_zero, mul_zero]
      · simp [u, max_eq_left k]

def Chain (a b x : T → ℝ) :=
  (∀ i, 0 ≤ x i) ∧ ∀ r, ∑ i ∈ tail r, a i * x i ≤ b r

def greedy (a b c : T → ℝ) (i : T) :=
  if 0 < c i then drop b i / a i else 0

/-- For finitely many ordered nonnegative variables with positive weights, nonnegative nonincreasing
upper bounds on weighted tails and nondecreasing objective coefficients per unit of weight, an
optimum fills each tail starting at a positive coefficient by taking successive bound differences
divided by weight, using zero after the last bound and setting variables with nonpositive
coefficients to zero (6.2.7). -/
theorem triangular {a b c : T → ℝ} (ha : ∀ i, 0 < a i) (bn : ∀ i, 0 ≤ b i)
    (dec : Antitone b) (mono : Monotone (fun i => c i / a i)) :
    Chain a b (greedy a b c) ∧
    (∀ i, c i ≤ 0 → greedy a b c i = 0) ∧
    (∀ r, 0 < c r → ∑ i ∈ tail r, a i * greedy a b c i = b r) ∧
    (∀ x, Chain a b x → ∑ i, c i * x i ≤ ∑ i, c i * greedy a b c i) := by
  let w := fun i => c i / a i
  have ww (i : T) : 0 < w i ↔ 0 < c i := div_pos_iff_of_pos_right (ha i)
  have dn := drop_nonneg bn dec
  have yes (i : T) (hi : 0 < c i) : a i * greedy a b c i = drop b i := by
    rw [greedy, ite_eq_left hi, mul_div_cancel₀ _ (ha i).ne']
  have no (i : T) (hi : c i ≤ 0) : greedy a b c i = 0 := by simp [greedy, not_lt.mpr hi]
  have tight (r : T) (hr : 0 < c r) : ∑ i ∈ tail r, a i * greedy a b c i = b r := by
    rw [← drop_total b r]
    exact sum_congr rfl fun i hi => yes i ((ww i).mp (((ww r).mpr hr).trans_le (mono (mem_tail.mp hi))))
  refine ⟨⟨?_, ?_⟩, no, tight, ?_⟩
  · intro i
    unfold greedy
    split
    · exact div_nonneg (dn _) (ha _).le
    · exact le_rfl
  · intro r
    rw [← drop_total b r]
    apply sum_le_sum
    intro i _
    rcases lt_or_ge 0 (c i) with h | h
    · exact (yes i h).le
    · simpa [no i h] using dn i
  · intro x hx
    let y := fun i => a i * greedy a b c i
    have zero (i : T) (k : w i < 0) : y i = 0 := by
      have l : c i ≤ 0 := le_of_not_gt fun h => k.not_ge ((ww i).mpr h).le
      simp [y, no i l]
    have bind (r : T) (k : Jump w r) : ∑ i ∈ tail r, a i * x i ≤ ∑ i ∈ tail r, y i :=
      (hx.2 r).trans_eq (tight _ ((ww r).mp k.1)).symm
    have cmp := compare_scores (w := w) (x := fun i => a i * x i)
      mono (fun i => mul_nonneg (ha i).le (hx.1 i)) zero bind
    have mul (i : T) (z : ℝ) : w i * (a i * z) = c i * z := by
      rw [← mul_assoc, show w i = c i / a i from rfl, div_mul_cancel₀ _ (ha i).ne']
    simpa only [y, mul] using cmp

end
end Vohra.Border
