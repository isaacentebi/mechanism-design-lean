module

public import Vohra.Boundary.Planes
public import Vohra.Examples

@[expose] public section

namespace Vohra.Boundary
open IC Checker

/-- Types a, b, c and d are exceptional corners. The last row represents
every type that gets the default allocation. -/
def checkerTable : Input 5 := fun i j => (row i j : ℚ)

/-- When the first four unit reports in five dimensions get distinct outcomes worth 2 each and value
the next at 3 cyclically, all other reports get a fifth outcome and all remaining values are zero,
the five rational rows indexed by assigned outcomes give the exact gross value for every true type
and report. -/
theorem checker_value (t s : E) :
    (checkerTable (give t) (give s) : ℝ) = value t (give s) := by
  simp [checkerTable, value]

/-- At the five corners, the checker uses exactly the values from the
convex counterexample to Theorem 4.2.12. -/
theorem checker_corner (i j : A) :
    (checkerTable i j : ℝ) = value (corner i) (give (corner j)) := by
  simpa only [given_corner] using checker_value (corner i) (corner j)

set_option maxHeartbeats 1800000 in
/-- For the five rational rows representing [0,1]⁵, where unit types a, b, c and d each value their
own outcome at 2 and the next cyclically at 3 and all other values are zero, the checker returns the
lies d → a → b → c → d with cost −4, a total gain of 4 under any quasilinear charges. -/
theorem checker_cycle : Examples.signature (solve checkerTable) =
    .inr ([(3,0),(0,1),(1,2),(2,3)],-4) := by decide +kernel

/-- At zero prices in the five-row table for [0,1]⁵, where unit types a, b, c and d each value their
own outcome at 2 and the next cyclically at 3 and all other values are zero, the first profitable
lie the checker finds on d → a → b → c → d is d claiming a for a gain of 1. -/
theorem checker_lie :
    findLie checkerTable (fun _ => 0) [(3,0),(0,1),(1,2),(2,3)] = some (3,0) ∧
    checkerTable 3 3 = 2 ∧ checkerTable 3 0 = 3 ∧ gain checkerTable (fun _ => 0) 3 0 = 1 :=
  by decide +kernel

end Vohra.Boundary
