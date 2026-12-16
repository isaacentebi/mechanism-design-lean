module

public import Vohra.Profiles.Basic

@[expose] public section

namespace Vohra.Profiles
open Function
variable {m n k : ℕ} (M : Market m n k) (p : Charges m n)

/-- At the profile r, everyone else stays fixed and i submits s. -/
def payoff (i : Fin m) (r : Profile m n) (s : Fin n) : ℚ :=
  M.value i (r i) (M.give (update r i s)) - p i (update r i s)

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

/-- At the returned profile, this bidder gains strictly by making exactly
the reported change while everyone else keeps their submitted reports. -/
theorem profitable_sound {i : Fin m} {r : Profile m n} {s : Fin n}
    (h : profitable M p = some (i,r,s)) : payoff M p i r (r i) < payoff M p i r s := by
  unfold profitable at h
  have found := List.find?_some h
  exact of_decide_eq_true found

/-- With rational private values and charges and a zero outside option,
the reported bidder at the returned profile gains by opting out. -/
theorem refusal_sound {i : Fin m} {r : Profile m n}
    (h : refusal M p = some (i,r)) : payoff M p i r (r i) < 0 := by
  unfold refusal at h
  have found := List.find?_some h
  exact of_decide_eq_true found

/-- For finite private rational values and charges, checking every
bidder, type profile and unilateral deviation finds no gain exactly when
honesty is a weakly dominant strategy under quasilinear payoffs. -/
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

/-- For finite rational private values and charges, the participation
check finds no exit exactly when truthful payoff is nonnegative for each
bidder at each profile, with a zero outside option. -/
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
