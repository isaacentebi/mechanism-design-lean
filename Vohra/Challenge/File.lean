module

import all Init.Data.String.Defs
import all Init.Data.Repr
import all Init.Data.Int.Repr

public import Vohra.Challenge.Welfare
public import Vohra.InputTables.Format
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! The three-agent directed cycle A → C → B → A when A holds the seat. -/

namespace Vohra.Challenge.Cycle
open Profiles Regret

def edges : Edges 3 := fun i j =>
  (i == 0 && j == 2) || (i == 2 && j == 1) || (i == 1 && j == 0)

def grid : Fin 3 → ℚ := ![1,3,6]

def contest := market edges 0 grid
def dues := charges edges 0 grid

/-- With A holding the seat on the cycle A → C → B → A, values 1, 3 or 6 and the eligible
runner-up price, Lean's submitted values and outcomes and charges for all 27 profiles
reproduce the example file exactly. -/
theorem file :
    InputTables.full !["A","B","C"] !["1","3","6"] !["o0","o1","o2"] contest dues =
      (include_str "../../examples/challenge.txt") := by
  decide +kernel

/-- For A holding the seat on A → C → B → A with private values 1, 3 or 6, the eligible
runner-up price, value minus price payoffs and free exit, the checker finds no profitable
lie or exit and first improves the allocation by selecting C at values (1, 1, 3). -/
theorem verdict :
    (Full.grade contest dues).lie = none ∧ (Full.grade contest dues).exit = none ∧
    (Full.grade contest dues).improvement = some (![0,0,1],2) ∧
    contest.give ![0,0,1] = 0 ∧ total contest ![0,0,1] 0 = 1 ∧
    total contest ![0,0,1] 2 = 3 ∧ dues 0 ![0,0,1] = 1 := by
  have hv : ∀ t, 0 ≤ grid t := by decide +kernel
  exact ⟨honest edges 0 grid hv, voluntary edges 0 grid hv, by decide +kernel⟩

/-- With A holding the seat on A → C → B → A and values 1, 3 or 6, C can be worth five
more than the selected agent and no alternative at any profile gains more total value. -/
theorem max_loss :
    total contest ![0,0,2] 2 - total contest ![0,0,2] (contest.give ![0,0,2]) = 5 ∧
    ∀ r i, total contest r i - total contest r (contest.give r) ≤ 5 := by
  refine ⟨by decide +kernel,fun r i => ?_⟩
  have range : ∀ t, 1 ≤ grid t ∧ grid t ≤ 6 := by decide +kernel
  unfold contest
  rw [total_eq,total_eq]
  exact (sub_le_sub (range _).2 (range _).1).trans (by norm_num)

/-- At the same three values with the eligible runner-up price, value minus price payoffs
and free exit, adding C → A to A → C → B → A makes every check pass when A holds the seat. -/
theorem repair :
    let E : Edges 3 := fun i j => edges i j || (i == 2 && j == 0)
    (Full.grade (market E 0 grid) (charges E 0 grid)).passes = true := by
  intro E
  have hv : ∀ t, 0 ≤ grid t := by decide +kernel
  have rich : ∃ a b, grid a < grid b := ⟨0,1,by decide +kernel⟩
  have all : ∀ i, i ≠ (0 : Fin 3) → E i 0 := by
    unfold E
    decide +kernel
  simp only [Report.passes, honest E 0 grid hv, voluntary E 0 grid hv,
    (efficient_iff E 0 grid rich).mpr all]
  rfl

end Vohra.Challenge.Cycle
