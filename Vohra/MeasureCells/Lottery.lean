module

public import Vohra.MeasureCells.Partition

@[expose] public section

/-! A flow on finite cells gives a measurable lottery constant on each
cell. Division in the reals assigns zero on a cell of zero supply. -/

namespace Vohra.MeasureFlow.Cells
open MeasureTheory Finset LP
noncomputable section

variable {Ω I W : Type} [MeasurableSpace Ω]

def split (μ : Measure Ω) (p : Ω → W) (z : W × I → ℝ) (ω : Ω) (i : I) :=
  z (p ω,i) / supply μ p (p ω)

variable [Fintype I] {μ : Measure Ω} {p : Ω → W} {z : W × I → ℝ}

/-- Under a nonnegative transport satisfying the supply bounds, a cell of
zero measure carries zero flow to every bidder. -/
theorem null_flow (hz : Transport.Within (supply μ p) z)
    (w : W) (h : supply μ p w = 0) (i : I) : z (w,i) = 0 := by
  have le : z (w,i) ≤ ∑ j, z (w,j) :=
    single_le_sum (f := fun j => z (w,j)) (fun j _ => hz.1 _) (mem_univ i)
  exact (le.trans ((hz.2 w).trans_eq h)).antisymm (hz.1 _)

variable [MeasurableSpace W] [MeasurableSingletonClass W]

/-- For any finite measurable partition and nonnegative flow within its cell
supplies, dividing the flow by the cell mass gives a measurable one-object
lottery at every profile, even on null cells. -/
theorem lottery [Fintype W] (hp : Measurable p) (hz : Transport.Within (supply μ p) z) :
    Lottery (split μ p z) where
  meas i := (measurable_of_countable fun w => z (w,i) / supply μ p w).comp hp
  nn ω i := div_nonneg (hz.1 _) measureReal_nonneg
  cap ω := by
    simp only [split, ← Finset.sum_div]
    rcases (show 0 ≤ supply μ p (p ω) from measureReal_nonneg).eq_or_lt with h | h
    · simp [← h]
    · exact (div_le_one h).mpr (hz.2 _)

/-- For a finite profile measure and a measurable finite partition, integrating
the normalized lottery on any union of cells gives exactly the sum of that
bidder's nonnegative flow within the supply constraints on those cells. -/
theorem trace_group [IsFiniteMeasure μ] (hp : Measurable p)
    (hz : Transport.Within (supply μ p) z) (i : I) (B : Finset W) :
    trace μ (split μ p z) i (p ⁻¹' (B : Set W)) = ∑ w ∈ B, z (w,i) := by
  let a (w : W) := z (w,i) / supply μ p w
  have hm (w : W) := (measurableSet_singleton w).preimage hp
  have he (w : W) : Set.EqOn (fun ω => split μ p z ω i) (fun _ => a w) (p ⁻¹' {w}) := by
    intro ω h
    exact congrArg a (show p ω = w from h)
  have hi (w : W) : IntegrableOn (fun ω => split μ p z ω i) (p ⁻¹' {w}) μ :=
    (integrableOn_const (C := a w) (μ := μ) (s := p ⁻¹' {w})).congr_fun (he w).symm (hm w)
  rw [trace, ← Set.biUnion_preimage_singleton]
  simp only [Finset.mem_coe]
  rw [integral_biUnion_finset B
    (fun w _ => hm w) (Set.pairwiseDisjoint_fiber p B) (fun w _ => hi w)]
  apply sum_congr rfl
  intro w _
  rw [setIntegral_congr_fun (hm w) (he w), setIntegral_const, smul_eq_mul]
  change supply μ p w * (z (w,i) / supply μ p w) = _
  by_cases h : supply μ p w = 0
  · rw [null_flow hz w h i, zero_div, mul_zero]
  · exact mul_div_cancel₀ _ h

end
end Vohra.MeasureFlow.Cells
