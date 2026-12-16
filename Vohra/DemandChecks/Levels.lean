module

public import Vohra.DemandChecks.Multipliers
public import Vohra.Rationality.Support

@[expose] public section

/-! Pages 161–162. The assigned values at the purchases are part of the conclusion. -/

namespace Vohra.Rationality
noncomputable section

variable {I K : Type} [Fintype K] [Fintype I] [Nonempty I]
  {p x : I → Bundle K} {B y : I → ℝ}

/-- For a finite nonempty sample of affordable nonnegative purchases of finitely many
divisible goods at given budgets, a concave utility with prescribed values explains demand
with change and no borrowing exactly when each value change, even for an unaffordable switch,
is at most the cost change at starting prices times a factor per starting observation of at
least 1, fixed at 1 where money remains. -/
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

/-- For a finite nonempty sample of nonnegative purchases of finitely many divisible goods
with every observed bundle affordable everywhere, if no assigned value change exceeds the cost
change at starting prices, a concave utility taking those values explains demand with change
and no borrowing. -/
theorem affordable_levels (hx : ∀ i, 0 ≤ x i) (all : ∀ i j, spend (p i) (x j) ≤ B i)
    (levels : ∀ i j, spend (p i) (x j) ≤ B i → y j - y i ≤ costGap p x i j) :
    ∃ u, QuasiDemand p x B u ∧ ∀ i, u (x i) = y i := by
  apply (quasi_levels_iff fun i => ⟨hx i, all i i⟩).mpr
  exact ⟨fun _ => 1, ⟨fun _ => le_rfl, fun _ _ => rfl⟩,
    fun i j => by simpa only [one_mul] using levels i j (all i j)⟩

/-- For a finite nonempty sample of nonnegative purchases of finitely many divisible goods
that spend each budget at prices with positive sum, if each value change is at most the cost
change at starting prices times a positive factor per starting observation, the minimum of the
supporting planes defines a concave locally nonsatiated utility with those values under which
each purchase maximizes both utility within budget and utility minus scaled cost over all
nonnegative bundles. -/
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

/-- For a finite nonempty sample of nonnegative prices and quantities of finitely many
divisible goods, a locally nonsatiated concave utility taking prescribed values explains
demand exactly when each purchase spends its budget, each observation has a positive price and
every value change is at most the cost change at starting prices times a positive factor per
starting observation. -/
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

/-- If a finite nonempty sample of purchases of finitely many divisible goods at nonnegative
prices maximizes one concave locally nonsatiated utility over affordable nonnegative bundles,
a nondecreasing concave locally nonsatiated utility preserves those choices and values and
makes each purchase maximize utility minus a positive multiple of cost over all nonnegative
bundles, even at zero budgets. -/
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
