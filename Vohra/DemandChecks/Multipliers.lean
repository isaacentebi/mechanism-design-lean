module

public import Vohra.Rationality.Demand

@[expose] public section

/-! Pages 161–162. The utility in the inequalities here is the buyer's original utility. -/

namespace Vohra.Rationality
noncomputable section

variable {I K : Type} [Fintype K] {p x : I → Bundle K} {B : I → ℝ} {u : Bundle K → ℝ}

private theorem Demand.better_bundle (h : Demand p x B u) (hn : Nonsatiated u) (i : I) :
    ∃ z, 0 ≤ z ∧ u (x i) < u z ∧ B i < spend (p i) z := by
  obtain ⟨z, _, hz, better⟩ := hn (x i) (h.feasible i).1 _ Filter.univ_mem
  exact ⟨z, hz, better, lt_of_not_ge fun le => better.not_ge (h.best i z hz le)⟩

/-- For finitely many divisible goods, if a purchase maximizes a locally nonsatiated utility
over affordable nonnegative bundles and also maximizes that utility minus a multiple of cost
over all nonnegative bundles, the multiplier must be strictly positive. -/
theorem Demand.multiplier_pos (h : Demand p x B u) (hn : Nonsatiated u) (i : I) {s : ℝ}
    (support : ∀ z, 0 ≤ z → u z + s * (B i - spend (p i) z) ≤
      u (x i) + s * (B i - spend (p i) (x i))) : 0 < s := by
  obtain ⟨z, hz, better, above⟩ := h.better_bundle hn i
  have gap := sub_pos.mpr ((h.feasible i).2.trans_lt above)
  exact pos_of_mul_pos_left (by linarith [support z hz] :
    0 < s * (spend (p i) z - spend (p i) (x i))) gap.le

-- Mix an expensive bundle with a cheap one to spend exactly the budget.
private theorem Demand.slope_bound (h : Demand p x B u)
    (hc : ConcaveOn ℝ (Set.Ici (0 : Bundle K)) u) (i : I) {z w : Bundle K}
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hi : B i < spend (p i) z) (lo : spend (p i) w < B i) :
    (u z - u (x i)) / (spend (p i) z - B i) ≤
      (u (x i) - u w) / (B i - spend (p i) w) := by
  let a := B i - spend (p i) w
  let b := spend (p i) z - B i
  have ha : 0 < a := sub_pos.mpr lo
  have hb : 0 < b := sub_pos.mpr hi
  have ht := add_pos ha hb
  have ra := (div_pos ha ht).le
  have rb := (div_pos hb ht).le
  have one : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self ht.ne']
  have budget : spend (p i) ((a / (a + b)) • z + (b / (a + b)) • w) ≤ B i := by
    rw [spend_mix, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ ht]
    unfold a b
    exact le_of_eq (by ring)
  have mix := (hc.2 hz hw ra rb one).trans (h.best i _ (nonneg_mix hz hw ra rb) budget)
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← add_div, div_le_iff₀ ht] at mix
  rw [div_le_div_iff₀ hb ha]
  unfold a b at mix
  linarith

/-- For finitely many divisible goods, if a purchase maximizes a concave locally nonsatiated
utility over affordable nonnegative bundles and some nonnegative bundle costs strictly less
than the budget, the purchase also maximizes that utility minus a positive multiple of cost
over all nonnegative bundles. -/
theorem Demand.multiplier_of_cheaper (h : Demand p x B u)
    (hc : ConcaveOn ℝ (Set.Ici (0 : Bundle K)) u) (hn : Nonsatiated u) (i : I)
    (cheap : ∃ w, 0 ≤ w ∧ spend (p i) w < B i) :
    ∃ s : ℝ, 0 < s ∧ ∀ z, 0 ≤ z →
      u z - u (x i) ≤ s * (spend (p i) z - spend (p i) (x i)) := by
  let slopes := {r : ℝ | ∃ w, 0 ≤ w ∧ spend (p i) w < B i ∧
    r = (u (x i) - u w) / (B i - spend (p i) w)}
  obtain ⟨w, hw, lo⟩ := cheap
  have ne : slopes.Nonempty := ⟨_, w, hw, lo, rfl⟩
  have lower (z : Bundle K) (hz : 0 ≤ z) (hi : B i < spend (p i) z) :
      (u z - u (x i)) / (spend (p i) z - B i) ∈ lowerBounds slopes := by
    rintro _ ⟨v, hv, low, rfl⟩
    exact h.slope_bound hc i hz hv hi low
  obtain ⟨y, hy, better, above⟩ := h.better_bundle hn i
  have bounded : BddBelow slopes := ⟨_, lower y hy above⟩
  refine ⟨sInf slopes, (div_pos (sub_pos.mpr better) (sub_pos.mpr above)).trans_le
    (le_csInf ne (lower y hy above)), ?_⟩
  intro z hz
  rw [h.exhaust hn i]
  rcases lt_trichotomy (spend (p i) z) (B i) with lt | eq | gt
  · have bound := csInf_le bounded (show (u (x i) - u z) / (B i - spend (p i) z) ∈
        slopes from ⟨z, hz, lt, rfl⟩)
    linarith [(le_div_iff₀ (sub_pos.mpr lt)).mp bound]
  · rw [eq, sub_self, mul_zero]
    exact sub_nonpos.mpr (h.best i z hz eq.le)
  · exact (div_le_iff₀ (sub_pos.mpr gt)).mp (le_csInf ne (lower z hz gt))

/-- If purchases of finitely many divisible goods maximize one concave locally nonsatiated
utility over nonnegative bundles within strictly positive budgets, each purchase maximizes
that utility minus a positive multiple of cost over all nonnegative bundles and these
multipliers satisfy Afriat’s inequalities for the actual utility values. -/
theorem Demand.multipliers (h : Demand p x B u)
    (hc : ConcaveOn ℝ (Set.Ici (0 : Bundle K)) u) (hn : Nonsatiated u) (hb : ∀ i, 0 < B i) :
    ∃ s, Afriat (costGap p x) (fun i => u (x i)) s ∧ ∀ i z, 0 ≤ z →
      u z + s i * (B i - spend (p i) z) ≤ u (x i) + s i * (B i - spend (p i) (x i)) := by
  choose s hs support using fun i => h.multiplier_of_cheaper hc hn i
    ⟨0, le_rfl, by simpa [spend] using hb i⟩
  refine ⟨s, ⟨hs, fun i j => support i _ (h.feasible j).1⟩, ?_⟩
  intro i z hz
  linarith [support i z hz]

/-- If finitely many purchases of finitely many divisible goods maximize one concave locally
nonsatiated utility over affordable nonnegative bundles, every change in observed utility is
at most the cost change at starting prices times a positive factor per starting observation,
even at zero budgets. -/
theorem Demand.afriat [Finite I] (h : Demand p x B u)
    (hc : ConcaveOn ℝ (Set.Ici (0 : Bundle K)) u) (hn : Nonsatiated u) :
    ∃ s, Afriat (costGap p x) (fun i => u (x i)) s := by
  suffices ∀ i, ∃ t : ℝ, 0 < t ∧ ∀ j, u (x j) - u (x i) ≤ t * costGap p x i j by
    choose s hs support using this
    exact ⟨s, hs, support⟩
  intro i
  by_cases cheap : ∃ w, 0 ≤ w ∧ spend (p i) w < B i
  · obtain ⟨s, hs, sup⟩ := h.multiplier_of_cheaper hc hn i cheap
    exact ⟨s, hs, fun j => sup _ (h.feasible j).1⟩
  obtain ⟨L, bound⟩ := (Set.finite_range fun j =>
    (u (x j) - u (x i)) / costGap p x i j).bddAbove
  refine ⟨max 1 L, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro j
  have le : B i ≤ spend (p i) (x j) :=
    le_of_not_gt fun lt => cheap ⟨_, (h.feasible j).1, lt⟩
  rcases le.eq_or_lt with eq | lt
  · rw [costGap, h.exhaust hn i, eq, sub_self, mul_zero]
    exact sub_nonpos.mpr (h.best i _ (h.feasible j).1 eq.ge)
  · have pos : 0 < costGap p x i j := sub_pos.mpr ((h.feasible i).2.trans_lt lt)
    exact (div_le_iff₀ pos).mp ((bound (Set.mem_range_self j)).trans (le_max_right _ _))

end
end Vohra.Rationality
