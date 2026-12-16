module

public import Vohra.InterimProgram.Bills
public import Vohra.Correlated.Example13
public import Vohra.Regret.Runs

@[expose] public section

/-! Example 13. Evaluate the interim price comparison in the executable
checker and connect its rational rows to the actual two-bidder auction. -/

namespace Vohra.InterimProgram.Example
open IC Correlated.Example13
open Checker (Input realTable optOut audit)
noncomputable section

def rows : Input 3 := ![![0,0,0], ![0,1/4,3/4], ![0,1/2,3/2]]
def full : Fin 3 → ℚ := ![0,1/4,3/2]
def voluntary : Fin 3 → ℚ := ![0,1/4,5/4]

/-- With two risk-neutral bidders independently worth one or two with equal chances, a free
exit report and the highest positive report winning one object with fair ties, the rational
table gives every true type's exact expected gross value for each report. -/
theorem expected : realTable rows = U := by
  rw [table_values]
  funext t r
  fin_cases t <;> fin_cases r <;> norm_num [realTable, rows]

/-- For the fixed allocation in Example 13 the full-information prices charge the expected
gross values, while the voluntary prices are exactly the highest truthful interim bills. -/
theorem schedules :
    (∀ i, (full i : ℝ) = U i i) ∧ (∀ i, (voluntary i : ℝ) = price i) ∧
      bill U = price := by
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [full, table_values]
  · intro i
    fin_cases i <;> norm_num [voluntary, price]
  · have g := greatest ((rochet U).mp ⟨_,truthful.1⟩)
    have hz : bill U 0 = 0 := by
      have l := g.2 ⟨truthful.1,truthful.2.1⟩ 0
      have h := sub_nonneg.mp (g.1.2 0)
      rw [show U 0 0 = 0 by rw [table_values]; rfl] at h
      exact le_antisymm h (truthful.2.2.symm.le.trans l)
    exact le_antisymm (Correlated.Example13.greatest g.1.1 hz)
      (g.2 ⟨truthful.1,truthful.2.1⟩)

set_option maxHeartbeats 6000000

/-- On Example 13's interim table, charging each type its full expected gross value leaves
everyone willing to participate at zero but lets type two gain a quarter by claiming one,
which is the largest possible gain in expected value minus charge. -/
theorem deviation :
    optOut rows full = none ∧ audit rows full = some (2,1) ∧
    Regret.worst rows full = (2,1) ∧ rows 2 2 - full 2 = 0 ∧
    rows 2 1 - full 1 = 1/4 ∧ gain rows full 2 1 = 1/4 := by decide +kernel

/-- On the three reports in Example 13 the checker returns charges zero, one quarter and
five quarters as both its baseline and its highest truthful voluntary schedule, finding no
profitable lie or exit at those expected charges. -/
theorem repair :
    Regret.summary rows = .inl ([0,1/4,5/4],[0,1/4,5/4]) ∧
    audit rows voluntary = none ∧ optOut rows voluntary = none ∧
    gain rows voluntary 2 1 = 0 := by decide +kernel

end
end Vohra.InterimProgram.Example
