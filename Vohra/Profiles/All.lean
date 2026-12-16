module

public import Vohra.ProfilePrices.All
public import Vohra.ProfileWelfare.All

@[expose] public section

/-! Chapters 4 and 5. The three checks concern the mechanism as submitted.
The cycle search asks a separate question about *all* charge schedules
for that same allocation. -/

namespace Vohra.Profiles
variable {m n k : ℕ}

structure Report (m n k : ℕ) where
  lie : Option (Fin m × Profile m n × Fin n)
  exit : Option (Fin m × Profile m n)
  improvement : Option (Profile m n × Fin k)

def grade (M : Market m n k) (p : Charges m n) : Report m n k :=
  ⟨profitable M p, refusal M p, inefficient M⟩

def Report.passes (R : Report m n k) : Bool :=
  R.lie.isNone && R.exit.isNone && R.improvement.isNone

variable (M : Market m n k) (p : Charges m n)

/-- For a finite table listing every combination of a shared report set and all feasible
outcomes, with rational private values and charges, payoff equal to value minus charge and a
zero outside option, all three checks pass exactly when honesty is weakly dominant, truthful
participation is voluntary and total value excluding transfers is maximized at every profile. -/
theorem grade_correct :
    (grade M p).passes = true ↔ IC.DSIC M.realValue M.give (realCharges p) ∧
      Participates M (realCharges p) ∧ Efficiency.Efficient M.realValue M.give := by
  simp [grade, Report.passes, profitable_iff, refusal_iff, inefficient_iff, and_assoc]

/-- Every efficient finite rational private-value rule passes the cycle
test, even with negative values, because the pivot schedule is truthful. -/
theorem efficient_prices (h : inefficient M = none) : obstruction M = none :=
  obstruction_none_of_dsic (pivot_truthful M h)

/-- For a finite table listing all combinations of a shared report set and all feasible
outcomes, with rational private values, payoff equal to value minus charge and a zero outside
option, the computed charges allowing subsidies pass all three checks exactly when the submitted
rule already maximizes total value at every profile. -/
theorem highest_passes_iff :
    (grade M (highest M)).passes = true ↔ Efficiency.Efficient M.realValue M.give := by
  rw [grade_correct]
  exact ⟨fun h => h.2.2, fun he => ⟨highest_dsic (efficient_prices M
    ((inefficient_iff M).mpr he)), highest_participates M, he⟩⟩

/-- For a finite table listing all combinations of a shared report set and all feasible
outcomes, with rational private values, payoff equal to value minus charge and a zero outside
option, the computed charges pass all three checks exactly when some real charges or subsidies
make the same allocation truthful, voluntary and efficient. -/
theorem repair_iff :
    (∃ q, IC.DSIC M.realValue M.give q ∧ Participates M q ∧
      Efficiency.Efficient M.realValue M.give) ↔ (grade M (highest M)).passes = true := by
  constructor
  · rintro ⟨_,_,_,he⟩
    exact (highest_passes_iff M).mpr he
  exact fun h => ⟨_,(grade_correct M _).mp h⟩

/-- For a finite table listing all combinations of a shared report set and all feasible
outcomes, with rational private values and payoff equal to value minus charge, the checker
secures efficiency, weakly dominant truth and voluntary participation at zero by replacing only
inefficient choices with welfare maximizers and applying the highest truthful voluntary charges,
allowing subsidies. -/
theorem repaired_passes :
    let E := efficientMarket M
    (grade E (highest E)).passes = true := by
  intro E
  have he : inefficient E = none := efficientMarket_ok M
  exact (grade_correct _ _).mpr ⟨highest_dsic (efficient_prices E he),
    highest_participates E, (inefficient_iff _).mp he⟩

end Vohra.Profiles
