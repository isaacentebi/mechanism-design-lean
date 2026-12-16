module

public import Vohra.Profiles.Basic

@[expose] public section

/-! Section 4.2. The table for one bidder depends only on the opponents'
reports, so it suffices to check profiles where that bidder reports index
zero. A failing check returns the profile with the cycle's first type. -/

namespace Vohra.Profiles
open Function
variable {m n k : ℕ}

/-- The greatest voluntary charges for a fixed rule when every local check succeeds. -/
def highest (M : Market m n k) : Charges m n :=
  fun i r => Checker.highest (M.input i r) (r i)

namespace PriceSearch

def check (M : Market m n k) (i : Fin m) (r : Profile m n) :
    Option (Fin m × Profile m n × Fin n × List (Floyd.Move n) × ℚ) :=
  if (r i).val = 0 then
    match Checker.solve (M.input i r) with
    | .payments _ => none
    | .cycle a moves w => some (i, update r i a, a, moves, w)
  else none

end PriceSearch

/-- Return a bidder, profile, starting type, cycle of reports and weight if a fixed-opponent check fails. -/
def obstruction (M : Market m n k) :
    Option (Fin m × Profile m n × Fin n × List (Floyd.Move n) × ℚ) :=
  let rows := profiles m n
  (List.finRange m).findSome? fun i => rows.findSome? (PriceSearch.check M i)

variable {M : Market m n k}

/-- For a fixed allocation on all combinations of a shared finite report set, with finitely many
bidders and rational private values, the full scan finds no negative cycle exactly when the
single-bidder checker returns charges for every bidder at every fixed combination of opposing
reports. -/
theorem obstruction_none_iff_payments :
    obstruction M = none ↔ ∀ i r, ∃ p, Checker.solve (M.input i r) = .payments p := by
  simp only [obstruction,List.findSome?_eq_none_iff,List.mem_finRange,mem_profiles,
    forall_const]
  constructor
  · intro h i r
    let z : Fin n := ⟨0,Nat.zero_lt_of_lt (r i).isLt⟩
    have e := h i (update r i z)
    simp only [PriceSearch.check,update_self,Market.input_update,show z.val = 0 from rfl,
      ite_true] at e
    cases hs : Checker.solve (M.input i r) with
    | payments p => exact ⟨p,rfl⟩
    | cycle a moves w => simp [hs] at e
  intro h i r
  obtain ⟨p,hp⟩ := h i r
  simp [PriceSearch.check,hp]

/-- Every obstruction for a finite market starts at the reported bidder's displayed type and is exactly the negative-cycle answer on that fixed-opponent table. -/
theorem obstruction_start {i : Fin m} {r : Profile m n} {a : Fin n}
    {moves : List (Floyd.Move n)} {w : ℚ}
    (h : obstruction M = some (i,r,a,moves,w)) :
    r i = a ∧ Checker.solve (M.input i r) = .cycle a moves w := by
  obtain ⟨j,_,hj⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨s,_,hs⟩ := List.exists_of_findSome?_eq_some hj
  unfold PriceSearch.check at hs
  split at hs
  · cases e : Checker.solve (M.input j s) with
    | payments p => simp [e] at hs
    | cycle b ms v =>
      simp only [e,Option.some.injEq,Prod.mk.injEq] at hs
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hs
      simp [e]
  contradiction

end Vohra.Profiles
