module

public import Vohra.Regret.Worst
public import Vohra.ProfileIndex.All
public import Vohra.Profiles.Incentives

@[expose] public section

/-! Pages 40–42. Scan the full product of reports one profile at a time.
At each profile, maximize each bidder's payoff before comparing the gains
across bidders. The initial choice of no deviation is worth zero. -/

namespace Vohra.Regret
open Profiles
variable {m n k : ℕ} (M : Market m n k) (p : Charges m n)

/-- An absent deviation earns the same zero gain as an honest report. -/
def profileGain : Option (Fin m × Profile m n × Fin n) → ℚ
  | none => 0
  | some (i,r,s) => payoff M p i r s - payoff M p i r (r i)

/-- Find a bidder and report with the greatest positive gain at the given profile. -/
def bestAtProfile (r : Profile m n) : Option (Fin m × Profile m n × Fin n) :=
  selectBest (profileGain M p) none fun i =>
    some (i, r, selectBest (payoff M p i r) (r i) id)

/-- Return a bidder, profile and report with the largest strictly positive gain,
breaking ties by profile index, then bidder, then report. -/
def worstProfile : Option (Fin m × Profile m n × Fin n) :=
  selectBest (profileGain M p) none fun j : Fin (n ^ m) => bestAtProfile M p (decode j)

/-- The gain from every unilateral change is bounded by the computed maximum,
counting a missing witness as zero. -/
theorem le_worstProfile (i : Fin m) (r : Profile m n) (s : Fin n) :
    payoff M p i r s - payoff M p i r (r i) ≤ profileGain M p (worstProfile M p) := by
  have hr := (selectBest_spec (profileGain M p) none
    (fun j : Fin (n ^ m) => bestAtProfile M p (decode j))).2.1 (encode r)
  rw [decode_encode] at hr
  have hi := (selectBest_spec (profileGain M p) none
    (fun a => some (a, r, selectBest (payoff M p a r) (r a) id))).2.1 i
  have hs := (selectBest_spec (payoff M p i r) (r i) id).2.1 s
  exact (sub_le_sub hs le_rfl).trans (hi.trans hr)

private theorem keep_none (h : profileGain M p (worstProfile M p) ≤ 0) :
    worstProfile M p = none :=
  (selectBest_spec (profileGain M p) none
    (fun j : Fin (n ^ m) => bestAtProfile M p (decode j))).2.2 h

/-- In a finite private-value market with rational charges, the reported deviation raises
the bidder's payoff by at least as much as any unilateral change at any profile. -/
theorem worstProfile_spec {i : Fin m} {r : Profile m n} {s : Fin n}
    (h : worstProfile M p = some (i,r,s)) :
    payoff M p i r (r i) < payoff M p i r s ∧
      ∀ j q t, payoff M p j q t - payoff M p j q (q j) ≤
        payoff M p i r s - payoff M p i r (r i) := by
  have pos : 0 < profileGain M p (worstProfile M p) :=
    lt_of_not_ge fun hn => Option.some_ne_none _ (h.symm.trans (keep_none M p hn))
  rw [h] at pos
  refine ⟨sub_pos.mp pos, fun j q t => ?_⟩
  have le := le_worstProfile M p j q t
  rw [h] at le
  exact le

/-- The market scan returns no witness exactly when no bidder can increase their payoff
by changing their report alone, including markets with no bidders or no types. -/
theorem worstProfile_none_iff :
    worstProfile M p = none ↔ ∀ i r s, payoff M p i r s ≤ payoff M p i r (r i) := by
  constructor
  · intro h i r s
    have le := le_worstProfile M p i r s
    rw [h] at le
    exact sub_nonpos.mp le
  intro h
  cases he : worstProfile M p with
  | none => rfl
  | some w =>
    obtain ⟨i,r,s⟩ := w
    exact ((worstProfile_spec M p he).1.not_ge (h i r s)).elim

/-- In any finite rational private-value market, the scan returns no witness exactly
when truthful reporting is a weakly dominant strategy for every bidder. -/
theorem worstProfile_iff :
    worstProfile M p = none ↔ IC.DSIC M.realValue M.give (realCharges p) := by
  rw [worstProfile_none_iff, ← profitable_iff, profitable, List.find?_eq_none]
  simp

/-- The largest gain in a finite rational private-value market is zero exactly when
truthful reporting is weakly dominant, even if there are no bidders or no types. -/
theorem worstProfile_zero_iff :
    profileGain M p (worstProfile M p) = 0 ↔ IC.DSIC M.realValue M.give (realCharges p) := by
  rw [← worstProfile_iff]
  exact ⟨fun h => keep_none M p h.le, fun h => by rw [h]; rfl⟩

end Vohra.Regret
