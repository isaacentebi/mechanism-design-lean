module

public import Vohra.Rationality.Bundles

@[expose] public section

namespace Vohra.Rationality
open Finset Filter Topology
noncomputable section

variable {I K : Type} [Fintype K]

/-- At each observation the chosen bundle is affordable and maximizes a single
utility over all nonnegative bundles in that budget. -/
structure Demand (p x : I → Bundle K) (B : I → ℝ) (u : Bundle K → ℝ) : Prop where
  feasible : ∀ i, 0 ≤ x i ∧ spend (p i) (x i) ≤ B i
  best : ∀ i z, 0 ≤ z → spend (p i) z ≤ B i → u z ≤ u (x i)

def Rational (p x : I → Bundle K) (B : I → ℝ) : Prop :=
  ∃ u, ConcaveOn ℝ (Set.Ici (0 : Bundle K)) u ∧ Nonsatiated u ∧ Demand p x B u

variable {p x : I → Bundle K} {B : I → ℝ} {u : Bundle K → ℝ}

theorem Demand.strict (h : Demand p x B u) (hn : Nonsatiated u)
    (i : I) (z : Bundle K) (hz : 0 ≤ z) (cheap : spend (p i) z < B i) :
    u z < u (x i) := by
  have nb : {w | spend (p i) w < B i} ∈ 𝓝 z :=
    (isOpen_lt (spend_continuous (p i)) continuous_const).mem_nhds cheap
  obtain ⟨w, hw, hw', imp⟩ := hn z hz _ nb
  exact imp.trans_le (h.best i w hw' (le_of_lt hw))

/-- If purchases of finitely many divisible goods maximize one locally nonsatiated utility
over all affordable nonnegative bundles, every purchase spends its full budget. -/
theorem Demand.exhaust (h : Demand p x B u) (hn : Nonsatiated u) (i : I) :
    spend (p i) (x i) = B i := by
  apply (h.feasible i).2.eq_or_lt.resolve_right
  intro k
  exact (lt_irrefl _) (h.strict hn i _ (h.feasible i).1 k)

theorem Demand.positive (h : Demand p x B u) (hn : Nonsatiated u) (hp : ∀ i, 0 ≤ p i)
    (i : I) : 0 < ∑ k, p i k := by
  by_contra! h0
  have e := (sum_eq_zero_iff_of_nonneg (s := univ) (f := p i) (fun k _ => hp i k)).mp
    (le_antisymm h0 (sum_nonneg fun k _ => hp i k))
  have free (z : Bundle K) : spend (p i) z = 0 := by
    exact sum_eq_zero fun k hk => by rw [e k hk, zero_mul]
  obtain ⟨w, _, hw, imp⟩ := hn (x i) (h.feasible i).1 _ (Filter.univ_mem)
  apply imp.not_ge (h.best i w hw _)
  rw [← h.exhaust hn i, free, free]

theorem Demand.garp (h : Demand p x B u) (hn : Nonsatiated u) :
    GARP (costGap p x) := by
  apply Respects.garp (u := fun i => u (x i))
  refine ⟨fun i j k => h.best i _ (h.feasible j).1 ?_,
    fun i j k => h.strict hn i _ (h.feasible j).1 ?_⟩
  · exact (sub_nonpos.mp k).trans (h.feasible i).2
  · exact (sub_neg.mp k).trans_le (h.feasible i).2

variable [Fintype I] [Nonempty I]

/-- For a finite nonempty sample of nonnegative prices and quantities of finitely many
divisible goods, one locally nonsatiated concave utility explains demand at the given budgets
exactly when every budget is spent, each observation has a positive price and no cycle of
switches at the successive starting prices lowers some costs without raising any. -/
theorem demand_iff (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) :
    Rational p x B ↔ GARP (costGap p x) ∧ (∀ i, spend (p i) (x i) = B i) ∧
      (∀ i, 0 < ∑ k, p i k) := by
  constructor
  · rintro ⟨u, _, hn, h⟩
    exact ⟨h.garp hn, h.exhaust hn, h.positive hn hp⟩
  · rintro ⟨g, ex, pos⟩
    obtain ⟨y, s, hs, h⟩ := afriat_iff.mpr g
    refine ⟨utility p x y s, utility_concave _ _ _ _, utility_nonsatiated pos hs,
      fun i => ⟨hx i, (ex i).le⟩, ?_⟩
    intro i z _ affordable
    rw [utility_interpolates h i]
    apply (utility_le p x y s i z).trans
    unfold plane
    rw [ex i]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hs i).le
      (sub_nonpos.mpr affordable))

/-- For a finite nonempty sample of nonnegative prices and quantities of finitely many
divisible goods with a positive price at each observation, a common budget and one locally
nonsatiated concave utility explain demand exactly when all bills are equal and no cycle of
switches at the successive starting prices lowers some costs without raising any. -/
theorem common_budget_iff (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i)
    (pos : ∀ i, 0 < ∑ k, p i k) :
    (∃ b : ℝ, Rational p x (fun _ => b)) ↔
      GARP (costGap p x) ∧ ∀ i j, spend (p i) (x i) = spend (p j) (x j) := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨g, h, _⟩ := (demand_iff hp hx).mp hb
    exact ⟨g, fun i j => (h i).trans (h j).symm⟩
  · rintro ⟨g, h⟩
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨spend (p i) (x i), (demand_iff hp hx).mpr ⟨g, fun j => h j i, pos⟩⟩

end
end Vohra.Rationality
