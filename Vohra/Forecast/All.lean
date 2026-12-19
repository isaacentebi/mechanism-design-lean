module

public import Vohra.Forecast.Charges

@[expose] public section

/-! A common forecast grid. A fixed type and report pair earns different
amounts under different rules, and the most profitable pair can change too. -/

namespace Vohra.Forecast
open Profiles Regret

def grid : Fin 3 → ℚ := ![1/5, 3/5, 4/5]

/-- With one risk-neutral forecaster, a fixed external event, zero entry and exit
payoffs and the 20%, 60%, 80% grid, Brier scoring passes all three checks and
reporting 80% instead of 60% lowers expected points from 19/25 to 18/25. -/
theorem brier_example :
    let M := market .brier grid 0
    (Full.grade M (entry 0)).passes = true ∧
    payoff M (entry 0) 0 ![1] 1 = 19/25 ∧
    payoff M (entry 0) 0 ![1] 2 = 18/25 := by
  decide +kernel

/-- With one risk-neutral forecaster, a fixed external event, zero entry and exit
payoffs and the 20%, 60%, 80% grid, linear scoring allows participation but the
largest lie raises expected points from 13/25 to 14/25 by reporting 80% instead of 60%. -/
theorem linear_example :
    let M := market .linear grid 0
    (Full.grade M (entry 0)).lie = some (0, ![1], 2) ∧
    (Full.grade M (entry 0)).exit = none ∧
    (Full.grade M (entry 0)).improvement = some (![1], 2) ∧
    payoff M (entry 0) 0 ![1] 1 = 13/25 ∧
    payoff M (entry 0) 0 ![1] 2 = 14/25 ∧
    profileGain M (entry 0) (worstProfile M (entry 0)) = 1/25 := by
  decide +kernel

/-- With one risk-neutral forecaster, zero entry and exit payoffs and the 20%,
60%, 80% grid, confidence-only scoring allows participation but the largest lie
raises the reward from 1/5 to 4/5 by reporting 80% instead of 20%. -/
theorem confidence_example :
    let M := market .confidence grid 0
    (Full.grade M (entry 0)).lie = some (0, ![0], 2) ∧
    (Full.grade M (entry 0)).exit = none ∧
    (Full.grade M (entry 0)).improvement = some (![0], 2) ∧
    payoff M (entry 0) 0 ![0] 0 = 1/5 ∧
    payoff M (entry 0) 0 ![0] 2 = 4/5 ∧
    profileGain M (entry 0) (worstProfile M (entry 0)) = 3/5 := by
  decide +kernel

end Vohra.Forecast
