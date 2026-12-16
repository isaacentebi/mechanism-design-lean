module

public import Vohra.Voluntary.Prices

@[expose] public section

/-! Compute Floyd's matrix only once for both price vectors and the
impossibility certificate. The ordinary checker is the first projection. -/

namespace Vohra.Checker
open IC Floyd
variable {n : ℕ}

inductive VoluntaryAnswer (n : ℕ) where
  | payments (baseline best : Fin n → ℚ)
  | cycle (start : Fin n) (moves : List (Move n)) (weight : ℚ)

/-- Return both the original charges and the highest voluntary charges,
or the same negative cycle as the original checker. -/
def solveWithHighest (U : Input n) : VoluntaryAnswer n :=
  let M := paths (arc U)
  match (List.finRange n).find? (fun i => decide ((M i i).weight < 0)) with
  | some i => .cycle i (M i i).moves (M i i).weight
  | none => .payments (price M) (highestFrom U M)

/-- For every finite table of rational private values, the combined checker returns the original
negative cycle on failure or the original charges plus the highest charges keeping honesty optimal
and value minus charge at least zero on success. -/
theorem solveWithHighest_eq (U : Input n) :
    solveWithHighest U =
      match solve U with
      | .payments p => VoluntaryAnswer.payments p (highest U)
      | .cycle i m w => VoluntaryAnswer.cycle i m w := by
  unfold solveWithHighest solve
  dsimp only
  split <;> rename_i h <;> rw [h]
  rfl

end Vohra.Checker
