module

public import Vohra.Regret.Report
public import Vohra.ProfileCheck.All

@[expose] public section

/-! Section 5.4. The maximum-gain report and the corrected payment
table for the same two legal rounds as the ascending auction example. -/

namespace Vohra.ProfileFour
open Profiles Regret

def largestGain : Option (Fin 4 × List (Fin 2) × Fin 2 × ℚ × ℚ) :=
  (Full.grade market charges).lie.map fun (i,r,s) =>
    (i, List.ofFn r, s, payoff market charges i r (r i), payoff market charges i r s)

set_option maxHeartbeats 4500000 in
/-- In the four-buyer two-good binary auction assigning the first good to
buyer 3 at their bid and the second to buyer 1 at price one, the largest
unilateral gain is 1, earned by buyer 3 reporting zero at (0,0,0,1). -/
theorem largest_lie :
    largestGain = some (3,[0,0,0,1],0,0,1) ∧
    profileGain market charges (worstProfile market charges) = 1 := by
  decide +kernel

/-- For the same four-buyer table, charging buyer 1 one unit and everyone
else zero gives the highest truthful and voluntary charges, matches VCG
and passes all three checks on all 16 profiles and 25 placements. -/
theorem fixed_prices :
    Full.assess market = none ∧
    Full.readPrices (Full.store market 0) = repaired ∧
    repaired = Profiles.pivot market ∧
    (Full.grade market repaired).passes = true := by
  have h := checks.2.2.2
  have he := (Full.assess_none_iff market).mpr (obstruction_none_iff_dsic.mp h)
  refine ⟨he,(Full.assessed_prices market he).1.trans
    (same_repair.1.trans computed_pivot),computed_pivot.symm,?_⟩
  rw [Full.grade_correct, ← Profiles.grade_correct]
  exact same_repair.2

end Vohra.ProfileFour
