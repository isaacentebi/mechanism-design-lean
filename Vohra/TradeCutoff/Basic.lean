module

public import Vohra.Bargain.All

@[expose] public section

/-! Pages 3 and 140–141, independent uniform values.
Each rule uses the buyer's value first and the seller's cost second. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set Vohra.Continuous
noncomputable section

abbrev U := uniform
abbrev joint := U.μ.prod U.μ

def cutoff (k : ℝ) : Rule := fun r => if r.2 + k ≤ r.1 then 1 else 0
def price : Rule := fun r => ((r.1 + r.2) / 3 + 1 / 6) * cutoff (1 / 4) r
def virtualGain (x : Rule) : ℝ := ∫ r, (2 * (r.1 - r.2) - 1) * x r ∂joint

/-- At every real cutoff, trading whenever value exceeds cost by at
least the cutoff gives a measurable probability on the unit square. -/
theorem feasible (k : ℝ) : Feasible 0 1 0 1 (cutoff k) := by
  refine ⟨Measurable.ite (measurableSet_le (measurable_snd.add measurable_const) measurable_fst)
    measurable_const measurable_const, ?_⟩
  intro r _
  unfold cutoff
  split <;> simp

end
end Vohra.Bargain.UnitMarket
