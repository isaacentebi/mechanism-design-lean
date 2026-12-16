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

/-- With finite rational private values and charges, quasilinear utility
and a zero outside option, all three checks pass exactly when honesty is
weakly dominant, truthful participation is voluntary at every profile
and total value is maximized over the declared outcomes at every profile. -/
theorem grade_correct :
    (grade M p).passes = true ↔ IC.DSIC M.realValue M.give (realCharges p) ∧
      Participates M (realCharges p) ∧ Efficiency.Efficient M.realValue M.give := by
  simp [grade, Report.passes, profitable_iff, refusal_iff, inefficient_iff, and_assoc]

/-- Every efficient finite rational private-value rule passes the cycle
test, even with negative values, because the pivot schedule is truthful. -/
theorem efficient_prices (h : inefficient M = none) : obstruction M = none :=
  obstruction_none_of_dsic (pivot_truthful M h)

/-- On a finite rational private-value table a rule passes all three
checks at its highest truthful voluntary charges exactly when it already
maximizes total value, with signed transfers and a zero outside option. -/
theorem highest_passes_iff :
    (grade M (highest M)).passes = true ↔ Efficiency.Efficient M.realValue M.give := by
  rw [grade_correct]
  exact ⟨fun h => h.2.2, fun he => ⟨highest_dsic (efficient_prices M
    ((inefficient_iff M).mpr he)), highest_participates M, he⟩⟩

/-- With finite rational private values and quasilinear utility, some
unrestricted real schedule makes truth dominant and voluntary at every
profile with efficient outcomes exactly when the computed highest
charges pass all three checks for that fixed rule. -/
theorem repair_iff :
    (∃ q, IC.DSIC M.realValue M.give q ∧ Participates M q ∧
      Efficiency.Efficient M.realValue M.give) ↔ (grade M (highest M)).passes = true := by
  constructor
  · rintro ⟨_,_,_,he⟩
    exact (highest_passes_iff M).mpr he
  exact fun h => ⟨_,(grade_correct M _).mp h⟩

/-- For any finite rational private values, retaining efficient choices,
correcting the others and using the highest truthful voluntary charges
passes the three checks at a zero outside option, allowing subsidies. -/
theorem repaired_passes :
    let E := efficientMarket M
    (grade E (highest E)).passes = true := by
  intro E
  have he : inefficient E = none := efficientMarket_ok M
  exact (grade_correct _ _).mpr ⟨highest_dsic (efficient_prices E he),
    highest_participates E, (inefficient_iff _).mp he⟩

end Vohra.Profiles
