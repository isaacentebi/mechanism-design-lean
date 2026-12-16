module

public import Vohra.Regret.Market

@[expose] public section

/-! Chapters 3–4. Retain the first bidder and opposing reports at which
the sharp market bound is positive and attained. Index zero represents
the bidder's own report because the table depends only on the opponents. -/

namespace Vohra.Regret.Full
open Profiles
variable {m n k : ℕ} (M : Market m n k)

abbrev Selection (m n : ℕ) := Option (Fin m × Profile m n × Regret.Result n)

/-- Read the stored bound, counting no selected table as zero. -/
def caseLimit : Selection m n → ℚ
  | none => 0
  | some (_,_,a) => a.limit

/-- Compute one table per bidder and combination of opposing reports,
replacing the stored result only for a strictly larger bound. -/
def consider (best : Selection m n) (u : Fin m × Profile m n) : Selection m n :=
  if (u.2 u.1).val = 0 then
    let a := Regret.compute (M.input u.1 u.2)
    if caseLimit best < a.limit then some (u.1,u.2,a) else best
  else best

/-- Return the first bidder and profile attaining the highest positive bound
together with the result for that table, or nothing if the limit is zero. -/
def criticalCase : Option (Fin m × Profile m n × Regret.Result n) :=
  (Profiles.cases m n).foldl (consider M) none

private theorem consider_limit (best : Selection m n) (u : Fin m × Profile m n) :
    caseLimit (consider M best u) = scan M (caseLimit best) u := by
  unfold consider scan
  split
  · dsimp only
    split
    · next h => exact (max_eq_right h.le).symm
    · next h => exact (max_eq_left (le_of_not_gt h)).symm
  rfl

/-- On a complete finite rational private-value table, taking the selected
bidder’s computed bound or zero if none was selected always gives the least
nonnegative bound on unilateral gains attainable with real charges and payoffs
equal to value minus charge. -/
theorem criticalCase_limit : caseLimit (criticalCase M) = limit M := by
  have fold (l : List (Fin m × Profile m n)) (best : Selection m n) :
      caseLimit (l.foldl (consider M) best) = l.foldl (scan M) (caseLimit best) := by
    induction l generalizing best with
    | nil => rfl
    | cons u l ih => rw [List.foldl_cons, List.foldl_cons, ih, consider_limit]
  exact fold _ none

-- If the winner did not come from the initial selection, it strictly beat it
-- and all the earlier tables that were checked.
private theorem record {i : Fin m} {r : Profile m n} {a : Regret.Result n}
    (l : List (Fin m × Profile m n)) (best : Selection m n)
    (h : l.foldl (consider M) best = some (i,r,a)) :
    best = some (i,r,a) ∨
      caseLimit best < a.limit ∧ a = Regret.compute (M.input i r) ∧ (r i).val = 0 ∧
      ∃ s t, l = s ++ (i,r) :: t ∧
        ∀ u ∈ s, (u.2 u.1).val = 0 → (Regret.compute (M.input u.1 u.2)).limit < a.limit := by
  induction l generalizing best with
  | nil => exact .inl h
  | cons u l ih =>
    rw [List.foldl_cons] at h
    rcases ih _ h with hs | ⟨hlt,ha,hr,s,t,he,earlier⟩
    · obtain ⟨j,q⟩ := u
      by_cases hz : (q j).val = 0
      · by_cases gt : caseLimit best < (Regret.compute (M.input j q)).limit
        · simp only [consider, hz, ite_true, gt, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl,rfl,rfl⟩ := hs
          exact .inr ⟨gt,rfl,hz,[],l,rfl,by simp⟩
        exact .inl (by simpa [consider,hz,gt] using hs)
      exact .inl (by simpa [consider,hz] using hs)
    rw [consider_limit] at hlt
    have low : caseLimit best < a.limit := by
      unfold scan at hlt
      split at hlt
      · exact (le_max_left _ _).trans_lt hlt
      exact hlt
    refine .inr ⟨low,ha,hr,u :: s,t,by rw [he]; rfl,?_⟩
    intro w hw hz
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [scan, ite_eq_left hz] at hlt
      exact (le_max_right _ _).trans_lt hlt
    exact earlier w hw hz

/-- In a complete finite rational private-value market, any selected result is
exactly the computation for that bidder and opposing reports, and its least
attainable bound on gains in value minus charge equals the positive market limit. -/
theorem criticalCase_some_spec {i : Fin m} {r : Profile m n} {a : Regret.Result n}
    (h : criticalCase M = some (i,r,a)) :
    a = Regret.compute (M.input i r) ∧ a.limit = limit M ∧ 0 < a.limit := by
  obtain ⟨pos,ha,_⟩ := (record M (Profiles.cases m n) none h).resolve_left (by simp)
  have he := criticalCase_limit M
  rw [h] at he
  exact ⟨ha,he,pos⟩

/-- On a complete finite rational private-value table, the scan breaks ties
by profile order and then by bidder order, checking only profiles with the
bidder’s own report at index zero. -/
theorem criticalCase_first {i : Fin m} {r : Profile m n} {a : Regret.Result n}
    (h : criticalCase M = some (i,r,a)) :
    (r i).val = 0 ∧ ∃ s t, Profiles.cases m n = s ++ (i,r) :: t ∧
      ∀ u ∈ s, (u.2 u.1).val = 0 → (Regret.compute (M.input u.1 u.2)).limit < a.limit :=
  ((record M (Profiles.cases m n) none h).resolve_left (by simp)).2.2

/-- For a fixed allocation on a complete finite rational private-value table,
the scan returns no bidder exactly when the minimum possible worst gain in
value minus charge is zero, including markets with no bidders or no types. -/
theorem criticalCase_none_iff : criticalCase M = none ↔ limit M = 0 := by
  constructor
  · intro h
    rw [← criticalCase_limit M, h]
    rfl
  intro he
  cases h : criticalCase M with
  | none => rfl
  | some u =>
    obtain ⟨i,r,a⟩ := u
    obtain ⟨_,ha,pos⟩ := criticalCase_some_spec M h
    exact (pos.ne' (ha.trans he)).elim

/-- On a complete finite rational private-value table, the scan selects no
bidder exactly when the negative-cycle search finds no obstruction to making
truth weakly dominant with real charges and payoff equal to value minus charge. -/
theorem criticalCase_none_iff_obstruction :
    criticalCase M = none ↔ obstruction M = none :=
  (criticalCase_none_iff M).trans (zero_iff_obstruction M)

end Vohra.Regret.Full
