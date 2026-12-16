module

public import Vohra.ProfilePrices.Obstruction
public import Vohra.Profiles.Incentives

@[expose] public section

/-! Relate the rule-level decision to the direct enumeration of deviations
and exits at given prices. -/

namespace Vohra.Profiles
open Function
variable {m n k : ℕ} {M : Market m n k}

/-- For a fixed finite rational market the cycle scan succeeds exactly when the highest prices pass the exhaustive checks for profitable lies and gains from opting out for zero. -/
theorem obstruction_none_iff_highest_audit :
    obstruction M = none ↔ profitable M (highest M) = none ∧ refusal M (highest M) = none := by
  rw [profitable_iff,refusal_iff]
  exact ⟨fun h => (highest_greatest h).1,fun h => obstruction_none_of_dsic h.1⟩

/-- On a finite rational market the scan succeeds exactly when some rational schedule passes every deviation and participation check. -/
theorem obstruction_none_iff_audit :
    obstruction M = none ↔ ∃ p, profitable M p = none ∧ refusal M p = none := by
  constructor
  · exact fun h => ⟨_,obstruction_none_iff_highest_audit.mp h⟩
  rintro ⟨p,hp,_⟩
  exact obstruction_none_of_dsic ((profitable_iff M p).mp hp)

/-- For a fixed allocation on all combinations of a shared finite report set, with finitely many
bidders and rational private values and charges, the search on a returned cycle identifies a
listed unilateral change that strictly increases the named bidder’s value minus charge at the
indicated opposing reports. -/
theorem obstruction_findLie_payoff {i : Fin m} {r : Profile m n} {a : Fin n}
    {moves : List (Floyd.Move n)} {w : ℚ}
    (h : obstruction M = some (i,r,a,moves,w)) (p : Charges m n) :
    ∃ b, Checker.findLie (M.input i r) (schedule p i r) moves = some b ∧ b ∈ moves ∧
      payoff M p i (update r i b.1) b.1 < payoff M p i (update r i b.1) b.2 := by
  obtain ⟨b,hb,hm,hg⟩ := obstruction_findLie h p
  exact ⟨b,hb,hm,by simpa only [payoff,update_self,update_idem] using hg⟩

end Vohra.Profiles
