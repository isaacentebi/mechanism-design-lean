module

public import Vohra.Profiles.All
public import Vohra.ProfileFour.All

@[expose] public section

/-! Running the verified full-market checker on the legal ascending
auction runs in the counterexample to 5.4.5–6. -/

namespace Vohra.ProfileFour
open Profiles

def firstGain : Option (Fin 4 × List (Fin 2) × Fin 2 × ℚ × ℚ) :=
  (grade market charges).lie.map fun (i,r,s) =>
    (i, List.ofFn r, s, payoff market charges i r (r i), payoff market charges i r s)

set_option maxHeartbeats 1000000 in
/-- If four buyers report zero or one and two rounds from zero give the first good to buyer 3 at
their reported value and the second to buyer 1 for one unit with losers paying zero, the first
profitable lie is buyer 3 bidding zero at (0,0,0,1) and raising value minus charge from zero to
one. -/
theorem first_lie : firstGain = some (3,[0,0,0,1],0,0,1) := by
  decide +kernel

/-- If buyer 0 needs both goods and buyers 1 and 2 need the second for value one, buyer 3 needs
the first for their binary value and failure pays zero, giving 3 the first good at their bid and
1 the second for one unit is efficient and voluntary at zero across 16 profiles and 25
placements, yet a lie pays and changing charges can fix it. -/
theorem checks :
    (grade market charges).exit = none ∧ (grade market charges).improvement = none ∧
    (grade market charges).passes = false ∧ obstruction market = none := by
  have he := (inefficient_iff market).mpr efficient
  refine ⟨(refusal_iff _ _).mpr participates, he, ?_, efficient_prices market he⟩
  exact Bool.eq_false_iff.mpr fun h => not_dsic ((grade_correct market charges).mp h).1

def repaired : Profiles.Charges 4 2 := fun i _ => if i = 1 then 1 else 0

/-- If buyer 0 needs both goods and buyers 1 and 2 need the second for value one, buyer 3 needs
the first for their binary value and failure pays zero, for the split giving 3 the first good
and 1 the second, the checker compares all 25 placements and charges only buyer 1 a pivot fee of
one at every binary profile. -/
theorem computed_pivot : Profiles.pivot market = repaired := by
  symm
  apply (pivot_iff market _).mpr
  refine ⟨benchmark, pivot, ?_⟩
  funext i r
  by_cases h : i = 1 <;> simp [pivot_charges,realCharges,repaired,h]

set_option maxHeartbeats 1000000 in
private theorem prices : ∀ i : Fin 4, ∀ t : Fin 2,
    Checker.highest (market.input i (fun _ => 0)) t = (if i = 1 then 1 else 0) := by
  decide +kernel

/-- If buyer 0 needs both goods and buyers 1 and 2 need the second for value one, buyer 3 needs
the first for their binary value and failure pays zero, the split giving 3 the first good and 1
the second passes all three checks across 16 profiles and 25 placements at VCG charges, which
are also the highest truthful charges allowing participation at zero. -/
theorem same_repair :
    highest market = Profiles.pivot market ∧ (grade market repaired).passes = true := by
  have eq : highest market = repaired := by
    funext i r
    exact prices i (r i)
  exact ⟨eq.trans computed_pivot.symm, by rw [← eq, highest_passes_iff]; exact efficient⟩

end Vohra.ProfileFour
