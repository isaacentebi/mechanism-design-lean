module

public import Vohra.IrregularBudget.Lottery

@[expose] public section

/-! A one-bidder rule of the prescribed form is a single posted price.
Every feasible pair of cutoffs loses to the same lottery. -/

namespace Vohra.BudgetLimit.Irregular
open MeasureTheory Set intervalIntegral
noncomputable section

variable {F : Law} {r c b u : ℝ}

/-- For one bidder drawn from any unit-interval density, the rule (6.30) with its stated cutoffs satisfies LR exactly when the cutoffs are ordered in the interval and the lower cutoff equals the budget. -/
theorem candidate_LR_iff :
    LR F 1 b r c (chance F 1 r c) ↔ 0 ≤ r ∧ r ≤ c ∧ c ≤ 1 ∧ r = b := by
  constructor
  · intro h
    exact ⟨h.low,h.le,h.high,(top_one F h.low h.le h.high).2.symm.trans h.top_eq⟩
  rintro ⟨hr,hrc,hc,rfl⟩
  rw [chance_one]
  have hm := (posted_honest r).monotone
  have bounds (t : ℝ) : posted r t ∈ unit := by unfold posted; split <;> norm_num [unit]
  refine ⟨hr,hrc,hc,hm,fun t _ => (bounds t).1,fun t ht => ite_eq_left ht.2,?_,?_,?_⟩
  · intro t ht
    simp [posted,not_lt.mpr hrc,not_lt.mpr (hrc.trans ht.1)]
  · have eq : EqOn (posted r) (fun _ => 1) (Ioo r c) :=
      fun _ ht => ite_eq_right (not_lt.mpr ht.1.le)
    rw [integral_congr_Ioo_of_le hrc eq,intervalIntegral.integral_const,smul_eq_mul]
    simp [posted,not_lt.mpr hrc]
  exact fun s hs => one_tail F hm (fun t _ => (bounds t).2) s ⟨hr.trans hs.1,hs.2⟩

/-- For one bidder drawn from a unit-interval density positive almost everywhere, the objective at any ordered (6.30) cutoffs equals the posted-price revenue at the lower cutoff. -/
theorem candidate_objective (hf : F.Positive) (hr : 0 ≤ r) (hrc : r ≤ c) (hc : c ≤ 1) :
    objective F r c (chance F 1 r c) = r * (1 - F.cdf r) := by
  have h : LR F 1 r r c (chance F 1 r c) := candidate_LR_iff.mpr ⟨hr,hrc,hc,rfl⟩
  rw [← revenue_eq_objective hf h,chance_one,posted_revenue hf ⟨hr,hrc.trans hc⟩]

theorem budget_mem : budget ∈ unit := by norm_num [budget,unit]

theorem budget_revenue : budget * (1 - law.cdf budget) = 357/4096 := by
  rw [cdf budget_mem]
  norm_num [budget]

/-- For one bidder with value t drawn on [0,1] from density 1/2 + 16 max(1/4 − t, 0) and budget
7/32, every rule of form (6.30) with ordered cutoffs in [0,1] meeting the LR constraints, including
a binding top charge, sets a reserve of 7/32 and earns 357/4096. -/
theorem binding_value (h : LR law 1 budget r c (chance law 1 r c)) :
    r = budget ∧ objective law r c (chance law 1 r c) = 357/4096 := by
  have hr := (candidate_LR_iff.mp h).2.2.2
  exact ⟨hr,by rw [candidate_objective positive h.low h.le h.high,hr,budget_revenue]⟩

private theorem factor (hr : r ∈ unit) (h : r ≤ budget) :
    357/4096 - r * (1 - law.cdf r) =
      (budget - r) * (8 * (r - 11/64)^2 + 83/512) := by
  have hr' : r ≤ 1/4 := h.trans (by norm_num [budget])
  rw [cdf hr,ite_eq_left hr']
  unfold budget
  ring

/-- For one bidder with value t drawn on [0,1] from density 1/2 + 16 max(1/4 − t, 0), a posted price
in [0,1] no greater than 7/32 plus a nonnegative subsidy earns at most 357/4096 after paying that
subsidy to every type, with equality exactly at price 7/32 and zero subsidy. -/
theorem posted_bound (hr : r ∈ unit) (hu : 0 ≤ u) (hb : r ≤ budget + u) :
    r * (1 - law.cdf r) - u ≤ 357/4096 ∧
      (r * (1 - law.cdf r) - u = 357/4096 ↔ r = budget ∧ u = 0) := by
  rcases lt_trichotomy r budget with h|rfl|h
  · have hp : 0 < 357/4096 - r * (1 - law.cdf r) := by
      rw [factor hr h.le]
      exact mul_pos (sub_pos.mpr h) (by positivity)
    exact ⟨by linarith,by simp [h.ne,show r * (1 - law.cdf r) - u ≠ 357/4096 by linarith]⟩
  · rw [budget_revenue]
    simp [hu]
  have hp : 0 < law.cdf budget := by rw [cdf budget_mem]; norm_num [budget]
  have hm := PoolFeasible.cdf_mono law budget_mem hr h.le
  have lt : r * (1 - law.cdf r) - u < 357/4096 := by
    linarith only [budget_revenue,hb,mul_pos (sub_pos.mpr h) hp,
      mul_le_mul_of_nonneg_left hm hr.1]
  exact ⟨lt.le,by simp [lt.ne,h.ne']⟩

/-- For one bidder with value t drawn on [0,1] from density 1/2 + 16 max(1/4 − t, 0) and budget
7/32, any feasible rule of form (6.30) with ordered cutoffs in [0,1] earns at most 357/4096 even
with unused budget, below the 360/4096 earned by the equal lottery over thresholds 3/16 and 1/4. -/
theorem slack_bound (hr : 0 ≤ r) (hrc : r ≤ c) (hc : c ≤ 1)
    (h : Feasible law 1 budget (chance law 1 r c)) :
    objective law r c (chance law 1 r c) ≤ 357/4096 ∧
    objective law r c (chance law 1 r c) < objective law (3/16) (1/4) lottery := by
  have hb : r ≤ budget := (top_one law hr hrc hc).2.symm.trans_le h.budget
  have hv := (posted_bound ⟨hr,hrc.trans hc⟩ (u := 0) le_rfl (by simpa using hb)).1
  rw [sub_zero] at hv
  rw [candidate_objective positive hr hrc hc,lottery_objective]
  exact ⟨hv,hv.trans_lt (by norm_num)⟩

/-- For one bidder with value t drawn on [0,1] from density 1/2 + 16 max(1/4 − t, 0) and budget
7/32, no choice of ordered cutoffs in [0,1] makes (6.30) optimal in the one-item LR program with a
binding top charge. -/
theorem conjecture_fails :
    ¬∃ r c, LR law 1 budget r c (chance law 1 r c) ∧
      ∀ r' c' B, LR law 1 budget r' c' B →
        objective law r' c' B ≤ objective law r c (chance law 1 r c) := by
  rintro ⟨r,c,h,best⟩
  exact (slack_bound h.low h.le h.high h.feasible).2.not_ge (best _ _ _ lottery_LR)

end
end Vohra.BudgetLimit.Irregular
