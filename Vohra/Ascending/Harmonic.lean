module

public import Vohra.Ascending.Descent

@[expose] public section

/-! A concrete vanishing but nonsummable step schedule for the
two-buyer example on page 103. -/

namespace Vohra.Ascending.Lagrange
open Finset Filter Topology
noncomputable section

def harmonic (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem harmonic_pos (n : ℕ) : 0 < harmonic n := by unfold harmonic; positivity

theorem harmonic_anti : Antitone harmonic := by
  intro i j ij
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right ij 1)

private theorem half_block (n : ℕ) (pos : 0 < n) :
    (1:ℝ) / 2 ≤ ∑ j ∈ range n, harmonic (n+j) := by
  have real : (0 : ℝ) < n := by exact_mod_cast pos
  calc
    (1:ℝ) / 2 = ∑ _ ∈ range n, 1 / ((n:ℝ) + n) := by
      rw [sum_const, nsmul_eq_mul, card_range]
      have h : (n : ℝ) + n ≠ 0 := (by positivity : 0 < (n : ℝ) + n).ne'
      field_simp
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have le : n+j+1 ≤ n+n := Nat.add_le_add_left (mem_range.mp hj) _
      unfold harmonic
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le)

private theorem dyadic (k : ℕ) :
    (k:ℝ) / 2 ≤ ∑ j ∈ range (2 ^ k), harmonic j := by
  induction k with
  | zero => norm_num [harmonic]
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add, Nat.cast_succ]
    linarith [half_block (2^k) (by positivity)]

/-- The reciprocal sequence 1/(n+1) satisfies both step-size conditions
on page 100. Every doubling of the number of terms adds at least one half. -/
theorem harmonic_steps : Steps harmonic := by
  refine ⟨harmonic_pos, tendsto_order.mpr ⟨?_, ?_⟩, tendsto_atTop.mpr ?_⟩
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans (harmonic_pos n)
  · intro a ha
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / a)
    filter_upwards [eventually_ge_atTop k] with n hn
    refine lt_of_le_of_lt (harmonic_anti hn) ?_
    unfold harmonic
    apply (div_lt_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr
    linarith [(div_lt_iff₀ ha).mp hk]
  · intro a
    obtain ⟨k, hk⟩ := exists_nat_gt (2*a)
    filter_upwards [eventually_ge_atTop (2^k)] with n hn
    have le : a ≤ ∑ j ∈ range (2^k), harmonic j := by linarith [dyadic k]
    exact le.trans (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun j _ _ => (harmonic_pos j).le))

end
end Vohra.Ascending.Lagrange
