module

public import Vohra.IC.Rationing
public import Vohra.Efficiency.Groves

@[expose] public section

/-! Section 4.3.1. Retailers incur one unit of loss per unmet unit of
private demand. A negative charge is a reimbursement from the supplier. -/

namespace Vohra.FullRationing
open IC Function Finset
open IC.Rationing (D)
open Efficiency (Independent)
attribute [local instance] Network.complete
noncomputable section

abbrev Profile (I : Type) := I → D
abbrev Rule (I : Type) := Profile I → I → ℝ
abbrev Charges (I : Type) := I → Profile I → ℝ

variable {I : Type}

def values (i : I) (t : D) (q : I → ℝ) : ℝ := Rationing.value t (q i)

structure Feasible [Fintype I] (g : Rule I) : Prop where
  legal : ∀ r i, g r i ∈ Set.Icc (0 : ℝ) 1
  supply : ∀ r, ∑ i, g r i ≤ 1

/-- For finitely many retailers reporting demands in (0,1], any rule assigning nonnegative
quantities totaling at most one at every profile also gives each retailer at most one and is
feasible. -/
theorem feasible_of_sum [Fintype I] {g : Rule I}
    (hn : ∀ r i, 0 ≤ g r i) (hs : ∀ r, ∑ i, g r i ≤ 1) : Feasible g :=
  ⟨fun r i => ⟨hn r i, (single_le_sum (fun j _ => hn r j) (mem_univ i)).trans (hs r)⟩, hs⟩

variable [DecidableEq I] {g : Rule I} {P Q : Charges I}

def own (g : Rule I) (i : I) (r : Profile I) (t : D) := g (update r i t) i

/-- Each retailer's price difference may depend on all the other reports. -/
def UniquePrices (g : Rule I) : Prop :=
  ∀ P Q, DSIC values g P → DSIC values g Q → ∃ C, Independent C ∧ P = Q + C

/-- For retailers with demands in (0,1] minimizing unmet demand plus charge, if truthful
prices at every fixed set of other reports differ only by a constant, any two schedules
making truth dominant differ for each retailer only by an amount depending on the others’
reports. -/
theorem unique_of_slices (h : ∀ i r, RevenueEquivalent (slice values g i r)) :
    UniquePrices g := by
  intro P Q hp hq
  refine ⟨P - Q, ?_, by abel⟩
  intro i r t
  obtain ⟨c, hc⟩ := h i r _ _ (hp i r) (hq i r)
  have a := hc (r i)
  simp only [update_eq_self] at a
  simp only [Pi.sub_apply, hc t, a, add_sub_cancel_left]

/-- For retailers with demands in (0,1] minimizing unmet demand plus charge, adding any
amount independent of each charged retailer’s own report to a schedule making truth weakly
dominant preserves that property. -/
theorem add_independent (hp : DSIC values g P) (hq : Independent Q) :
    DSIC values g (P + Q) := by
  intro i r t s
  simp only [Pi.add_apply, hq i r]
  linarith [hp i r t s]

/-- With unique quasilinear prices and one truthful schedule, precisely the
shifts independent of each retailer's own report preserve truthfulness. -/
theorem prices_iff (hu : UniquePrices g) (hp : DSIC values g P) (Q : Charges I) :
    DSIC values g Q ↔ ∃ C, Independent C ∧ Q = P + C := by
  refine ⟨fun hq => hu Q P hq hp, ?_⟩
  rintro ⟨C, hC, rfl⟩
  exact add_independent hp hC

def fromReport (g : Rule I) (s : D) (i : I) (r : Profile I) : ℝ :=
  Network.dist (arc (slice values g i r)) s (r i)

/-- For retailers with demands in (0,1] minimizing unmet demand plus charge, if truthful
prices exist for each retailer at every fixed set of other reports, charging the shortest
incentive-graph distance from any fixed demand to the actual report makes truth weakly
dominant. -/
theorem fromReport_dsic (h : ∀ i r, Implementable (slice values g i r)) (a : D) :
    DSIC values g (fromReport g a) := by
  intro i r
  have hn := (rochet _).mp (h i r)
  simpa only [fromReport, slice, update_idem, update_self] using
    honest_iff.mpr (hn.dist_potential (Network.connected_complete D) a)

/-- For a truthful quasilinear rationing rule, prices are unique up to other
reports exactly when every directed distance equals the change in charge. -/
theorem unique_iff_dist (hp : DSIC values g P) :
    UniquePrices g ↔ ∀ i r s t, Network.dist (arc (slice values g i r)) s t =
      P i (update r i t) - P i (update r i s) := by
  have hi (i : I) (r : Profile I) : Implementable (slice values g i r) := ⟨_, hp i r⟩
  constructor
  · intro hu i r s t
    obtain ⟨C, hC, e⟩ := hu _ _ hp (fromReport_dsic hi s)
    have eq (x : D) : P i (update r i x) =
        Network.dist (arc (slice values g i r)) s x + C i r := by
      rw [e]
      simp only [Pi.add_apply, fromReport, slice, update_idem, update_self, hC i r]
    rw [eq, eq, Network.dist_self ((rochet _).mp (hi i r))]
    abel
  · intro he
    apply unique_of_slices
    intro i r
    apply (revenue_types (hi i r)).mpr
    intro s t
    rw [he, he]
    abel

def unitDemand : D := ⟨1, zero_lt_one, le_rfl⟩

/-- Normalize the shortest-distance price so that at demand one the
supplier covers exactly the retailer's loss. -/
def normalized (g : Rule I) (i : I) (r : Profile I) : ℝ :=
  fromReport g unitDemand i r + values i unitDemand (g (update r i unitDemand))

/-- For retailers with demands in (0,1] minimizing unmet demand plus charge, if each retailer
admits truthful prices at every fixed set of other reports, charging the shortest
incentive-graph distance from demand one minus the shortfall at demand one makes truth weakly
dominant. -/
theorem normalized_dsic (h : ∀ i r, Implementable (slice values g i r)) :
    DSIC values g (normalized g) := by
  exact add_independent (fromReport_dsic h unitDemand)
    (Q := fun i r => values i unitDemand (g (update r i unitDemand)))
    (fun i r t => by simp only [update_idem])

/-- For retailers with demands in (0,1] minimizing unmet demand plus charge, if the
normalized distance charges make truth weakly dominant, the refund at reported demand one
exactly covers that retailer’s shortfall at that report for every combination of other
reports. -/
theorem normalized_at_one (hp : DSIC values g (normalized g)) (i : I) (r : Profile I) :
    normalized g i (update r i unitDemand) = values i unitDemand (g (update r i unitDemand)) := by
  have hn := (rochet _).mp ⟨_, hp i r⟩
  have eq : slice values g i (update r i unitDemand) = slice values g i r := by
    simp only [slice, update_idem]
  rw [normalized, fromReport, eq, update_self, Network.dist_self hn, zero_add, update_idem]

/-- For finitely many retailers with private demands in (0,1] sharing at most one unit in
nonnegative quantities, truthful refunds that exactly cover unmet demand at demand one reimburse
at least the shortfall and at most one minus the assigned quantity when retailers maximize refund
minus shortfall. -/
theorem normalized_bounds [Fintype I] (hf : Feasible g) (hp : DSIC values g (normalized g))
    (i : I) (r : Profile I) :
    g r i - 1 ≤ normalized g i r ∧ normalized g i r ≤ values i (r i) (g r) := by
  have one (z : Profile I) : values i unitDemand (g z) = g z i - 1 :=
    min_eq_right (sub_nonpos.mpr (hf.legal z i).2)
  have low := hp i r unitDemand (r i)
  have high := hp i r (r i) unitDemand
  simp only [slice, table, update_eq_self, normalized_at_one hp, one] at low high
  have le : g (update r i unitDemand) i - 1 ≤ values i (r i) (g (update r i unitDemand)) :=
    le_min (sub_nonpos.mpr (hf.legal _ _).2) (sub_le_sub_left (r i).property.2 _)
  constructor <;> linarith

/-- For finitely many retailers with private demands in (0,1] sharing at most one unit in
nonnegative quantities, refunds making truth maximize refund minus shortfall exist and are unique
up to other reports if each quantity at fixed other reports varies continuously and stays strictly
below demand, stays strictly above until equality at 1, or is nondecreasing with one crossing from
above to below (4.3.5). -/
theorem three_cases [Fintype I] (hf : Feasible g)
    (h : ∀ i r, Continuous (own g i r) ∧ Rationing.Regime (own g i r)) :
    DSIC values g (normalized g) ∧ UniquePrices g ∧
      ∀ i r, g r i - 1 ≤ normalized g i r ∧ normalized g i r ≤ values i (r i) (g r) := by
  have hs (i : I) (r : Profile I) : Implementable (slice values g i r) ∧
      RevenueEquivalent (slice values g i r) :=
    Rationing.three_cases (h i r).1 (fun t => hf.legal (update r i t) i) (h i r).2
  have hp := normalized_dsic fun i r => (hs i r).1
  exact ⟨hp, unique_of_slices (fun i r => (hs i r).2), normalized_bounds hf hp⟩

end
end Vohra.FullRationing
