module

public import Vohra.Profiles.Basic

@[expose] public section

namespace Vohra.Profiles
open Function
variable {m n k : ℕ} (M : Market m n k) (p : Charges m n)

/-- At the profile r, everyone else stays fixed and i submits s. -/
def payoff (i : Fin m) (r : Profile m n) (s : Fin n) : ℚ :=
  M.value i (r i) (M.give (update r i s)) - p i (update r i s)

/-- In a finite market with rational private values and charges, reporting one’s true type
against any fixed reports by the others yields the value of the selected outcome minus that
agent’s charge at the same profile. -/
theorem payoff_self (i : Fin m) (r : Profile m n) :
    payoff M p i r (r i) = M.value i (r i) (M.give r) - p i r := by
  simp [payoff]

def cases (m n : ℕ) := (profiles m n).flatMap fun r =>
  (List.finRange m).map fun i => (i,r)

@[simp] theorem mem_cases (i : Fin m) (r : Profile m n) : (i,r) ∈ cases m n := by
  exact List.mem_flatMap.mpr ⟨r, mem_profiles _,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩

def reports (m n : ℕ) := (cases m n).flatMap fun (i,r) =>
  (List.finRange n).map fun s => (i,r,s)

@[simp] theorem mem_reports (i : Fin m) (r : Profile m n) (s : Fin n) :
    (i,r,s) ∈ reports m n := by
  exact List.mem_flatMap.mpr ⟨(i,r),mem_cases i r,List.mem_map.mpr ⟨s,List.mem_finRange _,rfl⟩⟩

def profitable : Option (Fin m × Profile m n × Fin n) :=
  (reports m n).find? fun (i,r,s) => decide (payoff M p i r (r i) < payoff M p i r s)

def refusal : Option (Fin m × Profile m n) :=
  (cases m n).find? fun (i,r) => decide (payoff M p i r (r i) < 0)

/-- For a fixed allocation on all combinations of a shared finite report set, with finitely many
bidders and rational private values and charges, any lie the search reports strictly increases
that bidder’s value minus charge at the reported profile with all other reports fixed. -/
theorem profitable_sound {i : Fin m} {r : Profile m n} {s : Fin n}
    (h : profitable M p = some (i,r,s)) : payoff M p i r (r i) < payoff M p i r s := by
  unfold profitable at h
  have found := List.find?_some h
  exact of_decide_eq_true found

/-- For a fixed allocation on all combinations of a shared finite report set, with finitely many
bidders and rational private values and charges, a bidder flagged at a profile earns strictly
more by exiting for zero than by reporting truthfully and receiving value minus charge. -/
theorem refusal_sound {i : Fin m} {r : Profile m n}
    (h : refusal M p = some (i,r)) : payoff M p i r (r i) < 0 := by
  unfold refusal at h
  have found := List.find?_some h
  exact of_decide_eq_true found

/-- For a fixed allocation on all combinations of a shared finite report set, with finitely many
bidders and rational private values and charges, the search finds no profitable unilateral
change exactly when honesty weakly maximizes value minus charge for each bidder whatever the
others report. -/
theorem profitable_iff :
    profitable M p = none ↔ IC.DSIC M.realValue M.give (realCharges p) := by
  rw [profitable,List.find?_eq_none]
  constructor
  · intro hn i r t s
    have le : payoff M p i (update r i t) s ≤
        payoff M p i (update r i t) ((update r i t) i) :=
      not_lt.mp fun lt => hn _ (mem_reports i (update r i t) s) (decide_eq_true lt)
    simpa [IC.slice,IC.table,Market.realValue,realCharges,payoff] using
      (Rat.cast_le (K := ℝ)).mpr le
  rintro h ⟨i,r,s⟩ _ e
  have le : payoff M p i r s ≤ payoff M p i r (r i) := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa [IC.slice,IC.table,Market.realValue,realCharges,payoff] using h i r (r i) s
  exact (not_lt.mpr le) (of_decide_eq_true e)

/-- For a fixed allocation on all combinations of a shared finite report set, with finitely many
bidders and rational private values and charges, the search finds no beneficial exit exactly
when each bidder’s truthful value minus charge is at least the outside option of zero at every
profile. -/
theorem refusal_iff : refusal M p = none ↔ Participates M (realCharges p) := by
  rw [refusal,List.find?_eq_none]
  constructor
  · intro hn i r
    have le : 0 ≤ payoff M p i r (r i) :=
      not_lt.mp fun lt => hn _ (mem_cases i r) (decide_eq_true lt)
    simpa [payoff_self,Market.realValue,realCharges] using (Rat.cast_nonneg (K := ℝ)).mpr le
  rintro h ⟨i,r⟩ _ e
  have le : 0 ≤ payoff M p i r (r i) := by
    apply (Rat.cast_nonneg (K := ℝ)).mp
    simpa [payoff_self,Market.realValue,realCharges] using h i r
  exact (not_lt.mpr le) (of_decide_eq_true e)

end Vohra.Profiles
