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

/-- For finite rational private values and quasilinear payoffs, a successful
efficiency check guarantees no profitable deviation under the computed pivot
charges, which are nonnegative even for signed values. -/
theorem pivot_audit (h : inefficient M = none) :
    profitable M (pivot M) = none ∧ ∀ i r, 0 ≤ pivot M i r :=
  ⟨(profitable_iff _ _).mpr (pivot_truthful M h), pivot_nonnegative M⟩

/-- With finite nonnegative rational private values and quasilinear bidders
whose outside option is zero, the computed allocation and pivot charges
pass all three checks and never subsidize a bidder. -/
theorem efficientMarket_vcg (hv : ∀ i t a, 0 ≤ M.value i t a) :
    let E := efficientMarket M
    inefficient E = none ∧ profitable E (pivot E) = none ∧
      refusal E (pivot E) = none ∧ ∀ i r, 0 ≤ pivot E i r := by
  intro E
  have ok : inefficient E = none := efficientMarket_ok M
  obtain ⟨truth, nn⟩ := pivot_audit E ok
  exact ⟨ok, truth, (refusal_iff E _).mpr (pivot_participates E ok hv), nn⟩

end Vohra.Profiles
