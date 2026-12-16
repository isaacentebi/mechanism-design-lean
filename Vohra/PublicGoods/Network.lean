module

public import Vohra.PublicGoods.Profiles
public import Vohra.AffineLemmas.Arcs

@[expose] public section

/-! The two arcs compare full provision with no provision. The finite
witnesses use only values 0, 1 and 3. The unrestricted size of a report
also makes the return arc unbounded below. -/

namespace Vohra.PublicGoods
open Finset IC Roberts Network
attribute [local instance] Network.complete
noncomputable section

variable {B : Set ℝ} {w : Bool → ℝ}

private theorem forward (z : 0 ∈ B) (w : Bool → ℝ) :
    (∑ i, w i) ∈ differences (aggregate (value (B := B)) w) choose ∅ univ := by
  refine ⟨_, both z, ?_⟩
  simp only [aggregate, value, pair_value, pair_empty, ite_self, Nat.cast_one, mul_one,
    mul_zero, sum_const_zero, sub_zero]

private theorem back (z : 0 ∈ B) (w : Bool → ℝ) (i : Bool) (n : ℕ) :
    -(w i * n) ∈ differences (aggregate (value (B := B)) w) choose univ ∅ := by
  cases i
  · refine ⟨_, first_only z n, ?_⟩
    simp only [aggregate, value, Fintype.sum_bool, pair_value, pair_empty]
    simp
  · refine ⟨_, second_only z n, ?_⟩
    simp only [aggregate, value, Fintype.sum_bool, pair_value, pair_empty]
    simp

private theorem heavier (pos : 0 < ∑ i, w i) :
    ∃ i, 0 < w i ∧ (∑ j, w j) < w i * 3 := by
  rw [Fintype.sum_bool] at pos
  simp only [Fintype.sum_bool]
  rcases le_total (w false) (w true) with h | h
  · exact ⟨true, by linarith, by linarith⟩
  · exact ⟨false, by linarith, by linarith⟩

/-- For any weights with positive sum and any allowed baselines including zero,
the profiles with gains (1,1) and either (3,0) or (0,3) give a strictly
negative weighted round trip between no provision and both goods. -/
theorem negative_round_trip (z : 0 ∈ B) (pos : 0 < ∑ i, w i) :
    ∃ x ∈ differences (aggregate (value (B := B)) w) choose ∅ univ,
    ∃ y ∈ differences (aggregate (value (B := B)) w) choose univ ∅, x + y < 0 := by
  obtain ⟨i, _, high⟩ := heavier pos
  refine ⟨_, forward z w, _, back z w i 3, ?_⟩
  rw [add_neg_lt_iff_lt_add, zero_add]
  exact_mod_cast high

/-- For any weights with positive sum on the two-agent monotone domain
allowing zero baselines, the book's extended-real arc infima from empty
to full and back have strictly negative sum. -/
theorem negative_cycle (z : 0 ∈ B) (pos : 0 < ∑ i, w i) :
    arcInf (value (B := B)) choose w ∅ univ +
      arcInf (value (B := B)) choose w univ ∅ < 0 := by
  obtain ⟨x, hx, y, hy, neg⟩ := negative_round_trip z pos
  rw [weighted_differences] at hx hy
  obtain ⟨_, u, rfl⟩ := hx
  obtain ⟨_, v, rfl⟩ := hy
  apply lt_of_le_of_lt (add_le_add (arcInf_le u) (arcInf_le v))
  rwa [← EReal.coe_add, EReal.coe_neg']

/-- For two agents with all nonnegative weakly monotone values and any
allowed baselines including zero, no fixed bundle prices explain the rule
for any real weights whose sum is positive. -/
theorem no_menu (z : 0 ∈ B) (pos : 0 < ∑ i, w i) (D : Bundle → ℝ) :
    ¬ Menu (aggregate (value (B := B)) w) choose D := by
  intro best
  obtain ⟨x, hx, y, hy, neg⟩ := negative_round_trip z pos
  linarith [best.bounds ∅ univ x hx, best.bounds univ ∅ y hy]

/-- On the two-agent monotone domain allowing zero baselines, even charges
depending on the entire report cannot implement the rule for a single
quasilinear agent whose value is the aggregate with positive-sum weights. -/
theorem no_aggregate_charges (z : 0 ∈ B) (pos : 0 < ∑ i, w i) :
    ¬ Implementable (table (aggregate (value (B := B)) w) choose) := by
  rintro ⟨_, honest⟩
  obtain ⟨D, _, best⟩ := menu_of_honest (onto z) honest
  exact no_menu z pos D best

/-- For two agents with all nonnegative weakly monotone values and any
allowed baselines including zero, even signed real weights supporting a
fixed price menu for this rule must both vanish. -/
theorem weights_zero (z : 0 ∈ B) {D : Bundle → ℝ}
    (best : Menu (aggregate (value (B := B)) w) choose D) : w = 0 := by
  have f := best.bounds ∅ univ _ (forward z w)
  have a := best.bounds univ ∅ _ (back z w false 3)
  have b := best.bounds univ ∅ _ (back z w true 3)
  have c := best.bounds univ ∅ _ (back z w false 0)
  norm_num [Fintype.sum_bool] at f a b c
  funext i
  cases i <;> simp only [Pi.zero_apply] <;> linarith

/-- On the two-agent domain of all nonnegative weakly monotone values with
any allowed baselines including zero, no affine maximizer represents this
rule, even when maximizers can be chosen arbitrarily at ties. -/
theorem not_affine (z : 0 ∈ B) : ¬ AffineMaximizer (value (B := B)) choose := by
  rintro ⟨w, D, _, one, best⟩
  exact no_menu z (one ▸ zero_lt_one : 0 < ∑ i, w i) D best

/-- With two agents, all nonnegative weakly monotone bundle values and any
allowed baselines including zero, every positive-sum weighting leaves the
full-to-empty arc without a real lower bound. -/
theorem unbounded_return (z : 0 ∈ B) (pos : 0 < ∑ i, w i) :
    ¬ BddBelow (differences (aggregate (value (B := B)) w) choose univ ∅) := by
  rintro ⟨L, lower⟩
  obtain ⟨i, hi, _⟩ := heavier pos
  obtain ⟨n, hn⟩ := exists_nat_gt (-L / w i)
  have lt := (div_lt_iff₀ hi).mp hn
  linarith [lower (back z w i n)]

/-- With two agents, nonnegative weakly monotone values and any allowed
baselines including zero, the weighted network conclusion of Theorem 4.2.15
fails for the public goods rule. -/
theorem no_weighted_network (z : 0 ∈ B) :
    ¬ ∃ w : Bool → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ a b, BddBelow (differences (aggregate (value (B := B)) w) choose a b)) ∧
      NoNegative (outcomeArc (aggregate (value (B := B)) w) choose) := by
  rintro ⟨w, _, one, network⟩
  exact no_aggregate_charges z (one ▸ zero_lt_one : 0 < ∑ i, w i)
    ((outcome_iff (onto z)).mpr network)

end
end Vohra.PublicGoods
