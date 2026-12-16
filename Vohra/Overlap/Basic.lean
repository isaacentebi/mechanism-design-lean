module

public import Vohra.Continuous.Product

@[expose] public section

/-! Chapter 1, p. 3.  The buyer's value is the first coordinate and the
seller's cost the second. -/

namespace Vohra.Bargain
open MeasureTheory Set Vohra.Continuous
noncomputable section

/-- The gap is the length of the interval of profitable trade prices between the buyer's lower endpoint and the seller's upper endpoint. -/
def gap (a d : ℝ) (r : ℝ × ℝ) : ℝ := max 0 (min d r.1 - max a r.2)

end
end Vohra.Bargain
