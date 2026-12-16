module

public import Vohra.Boundary.Planes
public import Vohra.Examples

@[expose] public section

namespace Vohra.Boundary
open IC Checker

/-- Types a, b, c and d are exceptional corners. The last row represents
every type that gets the default allocation. -/
def checkerTable : Input 5 := fun i j => (row i j : ℚ)

/-- For every pair of reports in the entire cube, reading the row and
column for their assigned outcomes gives exactly the true gross value
from that report, with no numerical approximation. -/
theorem checker_value (t s : E) :
    (checkerTable (give t) (give s) : ℝ) = value t (give s) := by
  simp [checkerTable, value]

/-- At the five corners, the checker uses exactly the values from the
convex counterexample to Theorem 4.2.12. -/
theorem checker_corner (i j : A) :
    (checkerTable i j : ℝ) = value (corner i) (give (corner j)) := by
  simpa only [given_corner] using checker_value (corner i) (corner j)

set_option maxHeartbeats 1800000 in
/-- On the five representative reports of this convex rule the checker
returns the four lies d to a to b to c to d, of total gain four. -/
theorem checker_cycle : Examples.signature (solve checkerTable) =
    .inr ([(3,0),(0,1),(1,2),(2,3)],-4) := by decide +kernel

/-- At zero prices the first displayed move is from d to a, which
raises this type's payoff from two to three. -/
theorem checker_lie :
    findLie checkerTable (fun _ => 0) [(3,0),(0,1),(1,2),(2,3)] = some (3,0) ∧
    checkerTable 3 3 = 2 ∧ checkerTable 3 0 = 3 ∧ gain checkerTable (fun _ => 0) 3 0 = 1 :=
  by decide +kernel

end Vohra.Boundary
