module

public import Vohra.ProfileWelfare.Pivot
public import Vohra.Profiles.Incentives

@[expose] public section

/-! Running the efficiency, deviation and participation checks on a
computed VCG mechanism. -/

namespace Vohra.Profiles
variable {m n k : ℕ} (M : Market m n k)

/-- Replace inefficient choices while keeping the market's submitted values. -/
def efficientMarket : Market m n k := { M with give := efficientRule M }

/-- Replacing the rule in any finite rational market by its computed welfare
maximizer passes the exhaustive efficiency check. -/
theorem efficientMarket_ok : inefficient (efficientMarket M) = none :=
  (inefficient_iff _).mpr (efficientRule_efficient M)

/-- For a finite table listing all feasible outcomes and all combinations of a shared report set
for bidders with rational private values of either sign, if the efficiency check passes,
computed Clarke pivot charges are nonnegative and no bidder can increase value minus charge by
changing their report alone. -/
theorem pivot_audit (h : inefficient M = none) :
    profitable M (pivot M) = none ∧ ∀ i r, 0 ≤ pivot M i r :=
  ⟨(profitable_iff _ _).mpr (pivot_truthful M h), pivot_nonnegative M⟩

/-- For a finite table listing all feasible outcomes and all combinations of a shared report set
for bidders with nonnegative rational private values, the computed welfare maximizer and Clarke
pivot charges maximize total value, make truth weakly dominant, charge no negative amounts and
give every truthful bidder value minus charge at least zero at every profile. -/
theorem efficientMarket_vcg (hv : ∀ i t a, 0 ≤ M.value i t a) :
    let E := efficientMarket M
    inefficient E = none ∧ profitable E (pivot E) = none ∧
      refusal E (pivot E) = none ∧ ∀ i r, 0 ≤ pivot E i r := by
  intro E
  have ok : inefficient E = none := efficientMarket_ok M
  obtain ⟨truth, nn⟩ := pivot_audit E ok
  exact ⟨ok, truth, (refusal_iff E _).mpr (pivot_participates E ok hv), nn⟩

end Vohra.Profiles
