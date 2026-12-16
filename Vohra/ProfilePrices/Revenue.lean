module

public import Vohra.ProfilePrices.Payments

@[expose] public section

/-! The allocation stays fixed. The prior weights complete profiles, so
independence and full support are unnecessary for revenue maximality. -/

namespace Vohra.Profiles
open Finset
variable {m n k : ℕ} {M : Market m n k} {q : Fin m → Profile m n → ℝ}
  {w : Profile m n → ℝ}

/-- On a finite rational market every truthful voluntary real schedule earns at most the computed total at each profile. -/
theorem highest_revenue_at (hq : IC.DSIC M.realValue M.give q) (hv : Participates M q)
    (r : Profile m n) :
    ∑ i, q i r ≤ ∑ i, realCharges (highest M) i r :=
  sum_le_sum fun i _ => highest_dominates hq hv i r

/-- For a fixed rule on all combinations of a shared finite report set, with finitely many
bidders maximizing rational private value minus charge, no real charges or subsidies that make
truth weakly dominant and every truthful payoff nonnegative earn more than the computed charges
under any nonnegative profile weights. -/
theorem highest_revenue (hw : ∀ r, 0 ≤ w r) (hq : IC.DSIC M.realValue M.give q)
    (hv : Participates M q) :
    ∑ r, w r * ∑ i, q i r ≤ ∑ r, w r * ∑ i, realCharges (highest M) i r :=
  sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (highest_revenue_at hq hv r) (hw r)

/-- For a fixed rule on all combinations of a shared finite report set, with finitely many
bidders maximizing rational private value minus charge and nonnegative profile weights, real
charges or subsidies making truth weakly dominant and every truthful payoff nonnegative tie the
computed revenue exactly when they match every bidder’s computed charge at each positive-weight
profile. -/
theorem highest_revenue_eq_iff (hw : ∀ r, 0 ≤ w r) (hq : IC.DSIC M.realValue M.give q)
    (hv : Participates M q) :
    (∑ r, w r * ∑ i, q i r) = (∑ r, w r * ∑ i, realCharges (highest M) i r) ↔
      ∀ r, 0 < w r → ∀ i, q i r = realCharges (highest M) i r := by
  rw [sum_eq_sum_iff_of_le (fun r _ =>
    mul_le_mul_of_nonneg_left (highest_revenue_at hq hv r) (hw r))]
  constructor
  · intro h r hr i
    have e := mul_left_cancel₀ hr.ne' (h r (mem_univ r))
    exact (sum_eq_sum_iff_of_le (fun j _ => highest_dominates hq hv j r)).mp e i (mem_univ i)
  intro h r _
  rcases (hw r).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul]
  exact congrArg (w r * ·) (sum_congr rfl fun i _ => h r hp i)

/-- For a fixed rule on all combinations of a shared finite report set, with finitely many
bidders maximizing rational private value minus charge and positive weight on every profile,
real charges or subsidies making truth weakly dominant and every truthful payoff nonnegative tie
the computed revenue exactly when they equal the computed schedule. -/
theorem highest_revenue_unique (hw : ∀ r, 0 < w r) (hq : IC.DSIC M.realValue M.give q)
    (hv : Participates M q) :
    (∑ r, w r * ∑ i, q i r) = (∑ r, w r * ∑ i, realCharges (highest M) i r) ↔
      q = realCharges (highest M) := by
  rw [highest_revenue_eq_iff (fun r => (hw r).le) hq hv]
  exact ⟨fun h => funext fun i => funext fun r => h r (hw r) i,fun e _ _ _ => by rw [e]⟩

/-- For finitely many bidders maximizing rational private value minus charge, if a fixed rule on
all combinations of a shared finite report set passes the negative-cycle scan, the computed
charges maximize revenue under any nonnegative profile weights among all real charges and
subsidies making truth weakly dominant and every truthful payoff nonnegative. -/
theorem highest_revenue_greatest (h : obstruction M = none) (hw : ∀ r, 0 ≤ w r) :
    IsGreatest {z : ℝ | ∃ q, IC.DSIC M.realValue M.give q ∧ Participates M q ∧
      z = ∑ r, w r * ∑ i, q i r} (∑ r, w r * ∑ i, realCharges (highest M) i r) := by
  refine ⟨⟨_,highest_dsic h,highest_participates M,rfl⟩,?_⟩
  rintro _ ⟨_,hq,hv,rfl⟩
  exact highest_revenue hw hq hv

end Vohra.Profiles
