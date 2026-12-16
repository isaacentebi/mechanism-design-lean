module

public import Vohra.ContinuousValues.Prices

@[expose] public section

/-! Section 4.2.3. Risk neutrality lets us check the hypotheses on pure
outcomes. The argument uses nonnegative weights, even without normalization. -/

namespace Vohra.IC.Geometry
open Set Finset
noncomputable section

variable {E A : Type} [AddCommGroup E] [Module ℝ E] [Fintype A]
    {S : Set E} {v : E → A → ℝ} {g : E → A → ℝ}

/-- For finite nonnegative lotteries over convex private values on a convex domain, expected values meet the endpoint condition if each positively weighted outcome is lower semicontinuous along segments at the assigning report. -/
theorem ConvexValues.of_lotteries (hS : Convex ℝ S) (hg : ∀ s ∈ S, ∀ z, 0 ≤ g s z)
    (hc : ∀ z, ConvexOn ℝ S (fun x => v x z))
    (hl : ∀ s ∈ S, ∀ t ∈ S, ∀ z, 0 < g s z →
      LowerSemicontinuousWithinAt (fun r => v (line s t r) z) (Icc 0 1) 0) :
    ConvexValues S (fun x p => ∑ z, p z * v x z) g := by
  constructor
  · intro s hs
    refine ⟨hS, ?_⟩
    intro x hx y hy a b ha hb e
    simp only [smul_eq_mul, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have h : v (a • x + b • y) z ≤ a * v x z + b * v y z := (hc z).2 hx hy ha hb e
    exact (mul_le_mul_of_nonneg_left h (hg s hs z)).trans_eq (by ring)
  · intro s hs t ht
    apply lowerSemicontinuousWithinAt_sum (f := fun z r => g s z * v (line s t r) z)
    intro z _
    rcases (hg s hs z).eq_or_lt with h | h
    · simp only [← h, zero_mul]
      exact lowerSemicontinuousWithinAt_const
    · exact (continuous_const_mul (g s z)).continuousAt.comp_lowerSemicontinuousWithinAt
        (hl s hs t ht z h) (fun _ _ hle => mul_le_mul_of_nonneg_left hle h.le)

/-- For one risk-neutral quasilinear agent on a convex set in a real vector space, if finitely many
pure outcomes have convex private values continuous on every closed segment and the rule assigns
nonnegative weights to them, truthful real prices are unique up to a constant and exist exactly when
every triangle admits its own, including triangles that collapse to a segment or point. -/
theorem lottery_prices (hS : Convex ℝ S) (hg : ∀ s ∈ S, ∀ z, 0 ≤ g s z)
    (hc : ∀ z, ConvexOn ℝ S (fun x => v x z))
    (h : ∀ s ∈ S, ∀ t ∈ S, ∀ z, ContinuousOn (fun r => v (line s t r) z) (Icc 0 1)) :
    RevenueEquivalent (restricted S (fun x p => ∑ z, p z * v x z) g) ∧
    (Implementable (restricted S (fun x p => ∑ z, p z * v x z) g) ↔
      OnTriangles S (fun x p => ∑ z, p z * v x z) g) := by
  have hv := ConvexValues.of_lotteries hS hg hc (fun s hs t ht z _ =>
    (h s hs t ht z 0 (left_mem_Icc.mpr zero_le_one)).lowerSemicontinuousWithinAt)
  exact ⟨hv.revenue hS, hv.triangles hS⟩

end
end Vohra.IC.Geometry
