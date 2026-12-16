module

public import Vohra.ProfilePrices.Search

@[expose] public section

/-! Each successful fixed-opponent calculation gives a schedule for one
bidder. The bidder's own report selects an entry without changing the table.
This makes the schedules fit together on the full product. -/

namespace Vohra.Profiles
open Function
attribute [local instance] Network.complete
variable {m n k : ℕ} {M : Market m n k} {q : Fin m → Profile m n → ℝ}

/-- (Theorem 4.2.1) For a fixed allocation on all combinations of a shared finite report set,
with finitely many bidders and rational private values, the scan succeeds exactly when each
bidder’s graph of reports has no negative cycle for every fixed combination of opposing reports. -/
theorem obstruction_none_iff_cycles :
    obstruction M = none ↔
      ∀ i r, Network.NoNegative (IC.arc (IC.slice M.realValue M.give i r)) := by
  rw [obstruction_none_iff_payments]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro r
  rw [← Checker.regular_iff_payments,Checker.regular_iff_implementable,M.real_input,IC.rochet]

/-- Every dominant-strategy truthful real schedule on a finite rational market makes the full scan succeed. -/
theorem obstruction_none_of_dsic (hq : IC.DSIC M.realValue M.give q) :
    obstruction M = none :=
  obstruction_none_iff_cycles.mpr fun i r => (IC.rochet _).mp ⟨_,hq i r⟩

/-- At every bidder and fixed opponents, the profile prices recover the entire finite table's computed schedule. -/
theorem highest_schedule (M : Market m n k) (i : Fin m) (r : Profile m n) :
    schedule (highest M) i r = Checker.highest (M.input i r) := by
  funext t
  simp [schedule,highest]

/-- For finite rational private values, a successful full scan makes the computed charges dominant-strategy truthful under quasilinear payoffs. -/
theorem highest_dsic (h : obstruction M = none) :
    IC.DSIC M.realValue M.give (realCharges (highest M)) := by
  intro i r
  obtain ⟨p,hp⟩ := obstruction_none_iff_payments.mp h i r
  change IC.Honest (Checker.realTable (M.input i r)) (fun s => (schedule (highest M) i r s : ℝ))
  rw [highest_schedule]
  exact (Checker.highest_of_solve hp).2.2.1.1

/-- On every finite rational market the computed prices give each truthful bidder nonnegative utility at every profile. -/
theorem highest_participates (M : Market m n k) :
    Participates M (realCharges (highest M)) := by
  intro i r
  have hv := Checker.real_ir (Checker.highest_ir (M.input i r)) (r i)
  rw [M.real_input] at hv
  simpa only [IC.slice,IC.table,update_eq_self,realCharges,highest] using hv

namespace PriceSearch

theorem voluntary_slice (hv : Participates M q) (i : Fin m) (r : Profile m n) :
    IC.IR (Checker.realTable (M.input i r)) (fun s => q i (update r i s)) := by
  rw [M.real_input]
  intro s
  simpa only [IC.slice,IC.table,update_self] using hv i (update r i s)

end PriceSearch

/-- Every real dominant-strategy truthful schedule with ex-post participation at zero on a fixed finite rational market charges each bidder at each profile at most the computed price. -/
theorem highest_dominates (hq : IC.DSIC M.realValue M.give q) (hv : Participates M q) :
    q ≤ realCharges (highest M) := by
  intro i r
  have he := Checker.highest_dominates (U := M.input i r) (hq i r) (PriceSearch.voluntary_slice hv i r) (r i)
  rw [update_eq_self] at he
  exact he

/-- For a fixed allocation on all combinations of a shared finite report set, with finitely many
bidders, rational private values and payoff equal to value minus charge, if the scan finds no
negative cycle, the computed charges are the greatest for every bidder at every profile among
all real charges and subsidies that make honesty weakly dominant and every truthful payoff
nonnegative. -/
theorem highest_greatest (h : obstruction M = none) :
    IsGreatest {q | IC.DSIC M.realValue M.give q ∧ Participates M q}
      (realCharges (highest M)) :=
  ⟨⟨highest_dsic h,highest_participates M⟩,fun _ hq => highest_dominates hq.1 hq.2⟩

/-- For a fixed allocation on all combinations of a shared finite report set, with finitely many
bidders, rational private values and payoff equal to value minus charge, the scan finds no
negative cycle exactly when some unrestricted real charges or subsidies make honesty weakly
dominant. -/
theorem obstruction_none_iff_dsic :
    obstruction M = none ↔ ∃ q, IC.DSIC M.realValue M.give q :=
  ⟨fun h => ⟨_,highest_dsic h⟩,fun ⟨_,hq⟩ => obstruction_none_of_dsic hq⟩

/-- For a fixed allocation on all combinations of a shared finite report set, with finitely many
bidders, rational private values and payoff equal to value minus charge, the scan finds no
negative cycle exactly when some real charges or subsidies make honesty weakly dominant and
every truthful payoff nonnegative. -/
theorem obstruction_none_iff_voluntary :
    obstruction M = none ↔ ∃ q, IC.DSIC M.realValue M.give q ∧ Participates M q :=
  ⟨fun h => ⟨_,(highest_greatest h).1⟩,fun ⟨_,hq,_⟩ => obstruction_none_of_dsic hq⟩

end Vohra.Profiles
