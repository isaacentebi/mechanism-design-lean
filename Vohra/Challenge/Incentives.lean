module

public import Vohra.Challenge.Seat

@[expose] public section

/-! Incentives and participation for the one-round contest. -/

namespace Vohra.Challenge
open Regret Profiles Function
variable {m n : ℕ} (E : Edges m) (h : Fin m) (v : Fin n → ℚ)

/-- All agents are physically possible winners of the seat, including those excluded by the rule. -/
def market : Market m n m where
  value i t a := if a = i then v t else 0
  give := winner E h v

/-- Only the winner pays, at the largest eligible rival report or zero, whichever is greater. -/
def charges : Charges m n :=
  fun i r => if winner E h v r = i then threshold E h v r i else 0

/-- With fixed rights and a finite rational value grid, whatever one agent reports,
a win pays the true seat value minus the fixed rival price and a loss pays zero. -/
theorem report_payoff (i : Fin m) (r : Profile m n) (s : Fin n) :
    payoff (market E h v) (charges E h v) i r s =
      if winner E h v (update r i s) = i then v (r i) - threshold E h v r i else 0 := by
  simp only [payoff, market, charges, threshold_update]
  split <;> simp

/-- On a finite nonnegative rational value grid with fixed challenge rights and the eligible
runner-up price, truth earns an eligible agent the positive part of value minus that price
and an excluded agent zero. -/
theorem truthful_payoff (hv : ∀ t, 0 ≤ v t) (i : Fin m) (r : Profile m n) :
    payoff (market E h v) (charges E h v) i r (r i) =
      if eligible E h i then max (v (r i) - threshold E h v r i) 0 else 0 := by
  rw [report_payoff, update_eq_self]
  obtain ⟨eligible_w, highest, _⟩ := winner_spec E h v r
  by_cases win : winner E h v r = i
  · rw [win] at eligible_w highest
    have le : threshold E h v r i ≤ v (r i) :=
      (threshold_le_iff E h v r i _).mpr ⟨hv _,fun j hj _ => highest j hj⟩
    rw [ite_eq_left win, ite_eq_left eligible_w, max_eq_left (sub_nonneg.mpr le)]
  · rw [ite_eq_right win]
    by_cases allow : eligible E h i
    · have le := (threshold_le_iff E h v r i _).mp le_rfl
      have bound := (highest i allow).trans (le.2 _ eligible_w win)
      rw [ite_eq_left allow, max_eq_right (sub_nonpos.mpr bound)]
    · rw [ite_eq_right allow]

/-- With fixed challenge rights, finite nonnegative rational private values and the eligible
runner-up charge, the checker finds no unilateral lie improving value minus charge. -/
theorem honest (hv : ∀ t, 0 ≤ v t) :
    (Full.grade (market E h v) (charges E h v)).lie = none := by
  rw [Full.grade, worstProfile_none_iff]
  intro i r s
  rw [truthful_payoff E h v hv, report_payoff]
  by_cases win : winner E h v (update r i s) = i
  · have allow := (winner_spec E h v (update r i s)).1
    rw [win] at allow
    rw [ite_eq_left win, ite_eq_left allow]
    exact le_max_left _ _
  · rw [ite_eq_right win]
    split
    · exact le_max_right _ _
    · exact le_rfl

/-- With fixed challenge rights, finite nonnegative rational private values, zero outside payoff
and the eligible runner-up charge, the checker finds no truthful agent who gains by leaving. -/
theorem voluntary (hv : ∀ t, 0 ≤ v t) :
    (Full.grade (market E h v) (charges E h v)).exit = none := by
  rw [Full.grade, refusal, List.find?_eq_none]
  rintro ⟨i,r⟩ _
  have weak : 0 ≤ payoff (market E h v) (charges E h v) i r (r i) := by
    rw [truthful_payoff E h v hv]
    split
    · exact le_max_right _ _
    · exact le_rfl
  exact fun lt => weak.not_gt (of_decide_eq_true lt)

end Vohra.Challenge
