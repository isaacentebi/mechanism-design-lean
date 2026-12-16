module

public import Vohra.DemandChecks.Multipliers
public import Vohra.Rationality.Support

@[expose] public section

/-! Pages 161–162. The assigned values at the purchases are part of the conclusion. -/

namespace Vohra.Rationality
noncomputable section

variable {I K : Type} [Fintype K] [Fintype I] [Nonempty I]
  {p x : I → Bundle K} {B y : I → ℝ}

/-- For finitely many goods and a finite nonempty sample of affordable nonnegative
purchases, concave quasilinear demand without borrowing realizes prescribed gross
utilities exactly when every pair satisfies the scaled inequalities with factors at
least one and equal to one wherever the purchase leaves change. -/
theorem quasi_levels_iff (hx : ∀ i, 0 ≤ x i ∧ spend (p i) (x i) ≤ B i) :
    (∃ u, QuasiDemand p x B u ∧ ∀ i, u (x i) = y i) ↔
      ∃ s, Marginal p x B s ∧ ∀ i j, y j - y i ≤ s i * costGap p x i j := by
  constructor
  · rintro ⟨u, h, levels⟩
    exact ⟨_, h.marginal, fun i j => by simpa only [levels] using h.supports i j⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨utility p x y s, ⟨utility_concave _ _ _ _, hx, ?_⟩, utility_interpolates h⟩
    intro i z _ affordable
    rw [utility_interpolates h i]
    have bound := utility_le p x y s i z
    unfold plane at bound
    rcases (hx i).2.eq_or_lt with tight | slack
    · have diff := sub_nonpos.mpr (affordable.trans_eq tight.symm)
      linarith [mul_le_mul_of_nonpos_right (hs.1 i) diff]
    · rw [hs.2 i slack] at bound
      linarith

/-- For a finite nonempty sample of nonnegative bundles of finitely many goods with
all cross-purchases affordable, any levels satisfying (7.1) are realized by a concave
quasilinear utility explaining the choices without borrowing. -/
theorem affordable_levels (hx : ∀ i, 0 ≤ x i) (all : ∀ i j, spend (p i) (x j) ≤ B i)
    (levels : ∀ i j, spend (p i) (x j) ≤ B i → y j - y i ≤ costGap p x i j) :
    ∃ u, QuasiDemand p x B u ∧ ∀ i, u (x i) = y i := by
  apply (quasi_levels_iff fun i => ⟨hx i, all i i⟩).mpr
  exact ⟨fun _ => 1, ⟨fun _ => le_rfl, fun _ _ => rfl⟩,
    fun i j => by simpa only [one_mul] using levels i j (all i j)⟩

/-- For a finite nonempty sample of nonnegative bundles of finitely many goods, if
every price sum is positive and each purchase exhausts its budget, any Afriat solution
gives a concave locally nonsatiated minimum of planes realizing its levels and making
the purchases optimal both on budget and under its own positive multipliers. -/
theorem Afriat.realizes {s : I → ℝ} (h : Afriat (costGap p x) y s)
    (hx : ∀ i, 0 ≤ x i) (ex : ∀ i, spend (p i) (x i) = B i) (pos : ∀ i, 0 < ∑ k, p i k) :
    let v := utility p x y s
    ConcaveOn ℝ (Set.Ici (0 : Bundle K)) v ∧ Nonsatiated v ∧ Demand p x B v ∧
      (∀ i, v (x i) = y i) ∧ ∀ i z, 0 ≤ z →
      v z + s i * (B i - spend (p i) z) ≤ v (x i) + s i * (B i - spend (p i) (x i)) := by
  have levels := utility_interpolates h.2
  refine ⟨utility_concave _ _ _ _, utility_nonsatiated pos h.1,
    ⟨fun i => ⟨hx i, (ex i).le⟩, ?_⟩, levels, ?_⟩
  · intro i z _ affordable
    rw [levels i]
    apply (utility_le p x y s i z).trans
    unfold plane
    rw [ex i]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (h.1 i).le
      (sub_nonpos.mpr affordable))
  · intro i z _
    rw [levels i]
    have bound := utility_le p x y s i z
    unfold plane at bound
    linarith

/-- For finitely many goods and a finite nonempty sample with nonnegative prices
and purchases, a locally nonsatiated concave utility realizes prescribed values and
explains demand exactly when those values satisfy Afriat's inequalities with positive
factors, all budgets are spent and each price vector has a positive component. -/
theorem demand_levels_iff (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) :
    (∃ u, ConcaveOn ℝ (Set.Ici (0 : Bundle K)) u ∧ Nonsatiated u ∧
      Demand p x B u ∧ ∀ i, u (x i) = y i) ↔
      (∃ s, Afriat (costGap p x) y s) ∧ (∀ i, spend (p i) (x i) = B i) ∧
        ∀ i, 0 < ∑ k, p i k := by
  constructor
  · rintro ⟨u, hc, hn, h, levels⟩
    rw [← show (fun i => u (x i)) = y from funext levels]
    exact ⟨h.afriat hc hn, h.exhaust hn, h.positive hn hp⟩
  · rintro ⟨⟨s, h⟩, ex, pos⟩
    obtain ⟨hc, hn, hd, levels, _⟩ := h.realizes hx ex pos
    exact ⟨_, hc, hn, hd, levels⟩

/-- For a finite nonempty demand sample with finitely many goods and nonnegative
prices, every concave locally nonsatiated explanation admits a monotone concave
locally nonsatiated explanation preserving all observed values and having positive
global price multipliers even at zero budgets. -/
theorem Demand.supporting_utility {u : Bundle K → ℝ} (h : Demand p x B u)
    (hc : ConcaveOn ℝ (Set.Ici (0 : Bundle K)) u) (hn : Nonsatiated u) (hp : ∀ i, 0 ≤ p i) :
    ∃ (v : Bundle K → ℝ) (s : I → ℝ), Monotone v ∧
      ConcaveOn ℝ (Set.Ici (0 : Bundle K)) v ∧ Nonsatiated v ∧ Demand p x B v ∧
      (∀ i, v (x i) = u (x i)) ∧ (∀ i, 0 < s i) ∧ ∀ i z, 0 ≤ z →
      v z + s i * (B i - spend (p i) z) ≤ v (x i) + s i * (B i - spend (p i) (x i)) := by
  obtain ⟨s, hs⟩ := h.afriat hc hn
  obtain ⟨conc, ns, hd, levels, support⟩ := hs.realizes (fun i => (h.feasible i).1)
    (h.exhaust hn) (h.positive hn hp)
  exact ⟨_, s, utility_mono hp (fun i => (hs.1 i).le), conc, ns, hd, levels, hs.1, support⟩

end
end Vohra.Rationality
