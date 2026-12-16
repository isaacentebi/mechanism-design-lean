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
/-- For four quasilinear buyers and the two-round ascending prices, the
checker first finds buyer 3 at (0,0,0,1) gaining one by reporting zero. -/
theorem first_lie : firstGain = some (3,[0,0,0,1],0,0,1) := by
  decide +kernel

/-- At the final quotes every buyer can participate and welfare is
maximal at all sixteen profiles, but truth fails and the rule is repairable. -/
theorem checks :
    (grade market charges).exit = none ∧ (grade market charges).improvement = none ∧
    (grade market charges).passes = false ∧ obstruction market = none := by
  have he := (inefficient_iff market).mpr efficient
  refine ⟨(refusal_iff _ _).mpr participates, he, ?_, efficient_prices market he⟩
  exact Bool.eq_false_iff.mpr fun h => not_dsic ((grade_correct market charges).mp h).1

def repaired : Profiles.Charges 4 2 := fun i _ => if i = 1 then 1 else 0

/-- The executable pivot formula charges buyer 1 one unit and everyone
else zero at every profile of this four-buyer auction. -/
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

/-- Here the highest truthful voluntary charges agree with VCG at all
sixteen profiles and pass the three checks against all 25 placements. -/
theorem same_repair :
    highest market = Profiles.pivot market ∧ (grade market repaired).passes = true := by
  have eq : highest market = repaired := by
    funext i r
    exact prices i (r i)
  exact ⟨eq.trans computed_pivot.symm, by rw [← eq, highest_passes_iff]; exact efficient⟩

end Vohra.ProfileFour
