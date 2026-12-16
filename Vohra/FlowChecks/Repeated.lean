module

public import Vohra.FlowChecks.Cycles
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Pages 25–26 allow a cycle to be a closed walk. Page 29 counts each arc once. -/

namespace Vohra.FlowChecks
open Network Network.Flow Quiver
attribute [local instance] complete
noncomputable section

/-- The closed walk a → b → a → b → c → a, with a = 0, b = 1 and c = 2. -/
def repeated : Route (0 : Fin 3) 0 :=
  let ab : Route (0 : Fin 3) 1 := .cons .nil ()
  let aba : Route (0 : Fin 3) 0 := .cons ab ()
  let abab : Route (0 : Fin 3) 1 := .cons aba ()
  let ababc : Route (0 : Fin 3) 2 := .cons abab ()
  .cons ababc ()

private theorem missing_copy :
    arcIndicator repeated = incidence repeated - pulse 0 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [arcIndicator, repeated, pulse]

/-- With zero initial flow, demands and lower bounds and capacities equal to traversal
counts on a→b→a→b→c→a, adding one unit per distinct arc respects capacities but leaves net
inflows of 1 at a and −1 at b, while counting both a→b traversals preserves feasibility. -/
theorem repeated_arc_counterexample :
    let upper := incidence repeated
    let x := (0 : Flow (Fin 3)) + (1 : ℝ) • arcIndicator repeated
    repeated.vertices = [0, 1, 0, 1, 2, 0] ∧ upper 0 1 = 2 ∧ x 0 1 = 1 ∧
      Feasible 0 0 0 upper ∧ 0 ≤ x ∧ x ≤ upper ∧
      balance x 0 = 1 ∧ balance x 1 = -1 ∧ ¬ Feasible x 0 0 upper ∧
      Feasible upper 0 0 upper := by
  simp only [one_smul, zero_add]
  have hn : 0 ≤ incidence repeated := fun i j => inc_nn _ i j
  have hb : balance (arcIndicator repeated) = -demand 0 1 := by
    rw [missing_copy, balance_sub, balance_cycle, balance_pulse, zero_sub]
  have ha : balance (arcIndicator repeated) 0 = 1 := by norm_num [hb, demand]
  have hab : incidence repeated 0 1 = 2 := by norm_num [repeated, pulse]
  refine ⟨rfl, hab, by norm_num [arcIndicator, hab], ⟨balance_zero, le_rfl, hn⟩, ?_, ?_,
    ha, by norm_num [hb, demand], ?_, ⟨balance_cycle _, hn, le_rfl⟩⟩
  · intro i j
    unfold arcIndicator
    split <;> simp
  · rw [missing_copy]
    intro i j
    change incidence repeated i j - pulse 0 1 i j ≤ incidence repeated i j
    apply sub_le_self
    unfold pulse
    split <;> simp
  · intro hf
    simp [hf.1] at ha

end
end Vohra.FlowChecks
