module

public import Vohra.Profiles.Basic
public import Vohra.Ascending.Counterexample

@[expose] public section

/-! The counterexample to Theorem 5.4.5 and Lemma 5.4.6 as a single direct rule
on all 16 profiles. The first three buyers have two labels for the same valuation. -/

namespace Vohra.ProfileFour
open Ascending Profiles Efficiency.Packages Finset
open Items (held)
open Function (update)

/-- Zero leaves a good unsold and digit j + 1 gives it to buyer j. -/
def digit : Option Four.Buyer → Fin 5
  | none => 0
  | some i => i.succ

/-- The first good is true and its digit is the quotient by five. -/
def placement : Fin 25 ≃ Four.Allocation where
  toFun a g := Fin.cases none some (if g then ⟨a.val / 5, by omega⟩ else ⟨a.val % 5, by omega⟩)
  invFun x := ⟨(digit (x true)).val * 5 + (digit (x false)).val, by omega⟩
  left_inv := by decide
  right_inv := by decide

/-- With four buyers and two distinct goods each assigned to at most one buyer or left unsold,
every placement has exactly one of the 25 codes. -/
theorem all_assignments (a : Four.Allocation) : ∃! k : Fin 25, placement k = a :=
  (Function.bijective_iff_existsUnique placement).mp placement.bijective a

/-- With five possible destinations per good, the first digit has weight five. -/
theorem placement_code (a : Four.Allocation) :
    (placement.symm a).val = (digit (a true)).val * 5 + (digit (a false)).val := rfl

/-- Buyer 0 needs both goods, buyers 1 and 2 need the second, and only buyer 3's
value for the first good varies with the report. -/
def market : Profiles.Market 4 2 25 where
  value i t a :=
    let first := placement a true = some i
    let second := placement a false = some i
    if (i ≠ 3 ∨ t = 1) ∧ (if i = 0 then first ∧ second else if i = 3 then first else second)
    then 1 else 0
  give _ := 22

/-- At every profile buyer 1 pays one, buyer 3 pays the reported value and the other buyers pay zero. -/
def charges : Profiles.Charges 4 2 :=
  fun i r => if i = 1 then 1 else if i = 3 then (r 3).val else 0

/-- Every binary profile selects outcome 22. -/
theorem outcome (r : Profile 4 2) : market.give r = 22 := rfl

/-- In buyer order, only the last payment varies with the reports. -/
theorem charge_vector (r : Profile 4 2) :
    (List.finRange 4).map (fun i => charges i r) = [0, 1, 0, (r 3).val] := by
  rfl

/-- At every report the first good goes to buyer 3 and the second to buyer 1. -/
theorem allocation (r : Profile 4 2) : placement (market.give r) = Four.split := by
  rw [outcome]
  decide

noncomputable section

def bundles (i : Four.Buyer) (t : Fin 2) (b : Four.Bundle) : ℝ :=
  if (i ≠ 3 ∨ t = 1) ∧ Four.wants i b then 1 else 0

/-- For every buyer, type and placement, the rational entry is the value
of the goods that buyer receives in the bundle auction. -/
theorem value_eq (i : Four.Buyer) (t : Fin 2) (a : Fin 25) :
    market.realValue i t a = bundles i t (held (placement a) i) := by
  simp [Profiles.Market.realValue, market, bundles, Four.wants, apply_ite (fun q : ℚ => (q : ℝ))]

/-- At every binary profile, buyer 3's report alone determines which
of the two original bid functions applies to all buyers and bundles. -/
theorem bids_eq (r : Profile 4 2) :
    bids bundles r = if r 3 = 1 then Four.truth else Four.lie := by
  funext i b
  by_cases hi : i = 3
  · subst i
    split <;> simp_all [bids, bundles, Four.truth, Four.lie, Four.offers, Four.absent]
  split <;> simp [bids, bundles, Four.truth, Four.lie, Four.offers, Four.absent, hi]

private theorem at_split (i : Four.Buyer) (t : Fin 2) :
    market.value i t 22 = if i = 1 then 1 else if i = 3 then (t.val : ℚ) else 0 := by
  revert i t
  decide

/-- At every profile each charge is the final personalized quote for
the buyer's assigned bundle, including the empty bundles. -/
theorem charge_eq (i : Four.Buyer) (r : Profile 4 2) :
    realCharges charges i r = bids bundles r i (held (placement (market.give r)) i) := by
  rw [bids, ← value_eq]
  change (charges i r : ℝ) = (market.value i (r i) 22 : ℝ)
  rw [at_split, charges]
  by_cases hi : i = 3 <;> simp [hi]

/-- If buyer 0 needs both goods and buyers 1 and 2 need the second for value one, buyer 3 needs
the first for their binary value and failure pays zero, each group’s removal costs at least its
members’ separate welfare losses combined and fixed group priorities allow unit raises from zero
to clear at all 16 binary profiles. -/
theorem legal_runs (r : Profile 4 2) :
    Ascending.Market held ∅ (bids bundles r) ∧
    (∀ i, Monotone (bids bundles r i)) ∧ ASC held (bids bundles r) ∧
    Finished held ∅ (bids bundles r) (Four.select (bids bundles r))
      (bids bundles r) (placement (market.give r)) := by
  rw [bids_eq, allocation]
  split
  · exact ⟨Four.market _, Four.monotone _, Four.true_asc, Four.honest⟩
  · exact ⟨Four.market _, Four.monotone _, Four.false_asc, Four.dishonest⟩

private theorem initial_bound (S : Four.Group) :
    bound held (Four.offers S) 0 = S.card := by
  have zero : revenue held (0 : Four.Buyer → Four.Bundle → ℝ) = 0 := by
    obtain ⟨a, h⟩ := attains held (0 : Four.Buyer → Four.Bundle → ℝ) univ
    simpa [revenue] using h
  rw [bound, zero, zero_add, ← Four.zero_offers]
  simp [-Four.zero_offers, Four.best S ∅ (empty_subset _)]

private theorem split_gap (S : Four.Group) (n : ℕ)
    (h : (∑ i, Four.offers S i (held Four.split i)) + n = bound held (Four.offers S) 0)
    (gap : (univ.filter fun i => i ∈ S ∧ Four.wants i (held Four.split i)).card + 2 = S.card) :
    n = 2 := by
  rw [initial_bound, ← gap] at h
  unfold Four.offers at h
  rw [sum_boole, Nat.cast_add, add_right_inj] at h
  exact_mod_cast h

/-- If buyer 0 needs both goods and buyers 1 and 2 need the second for value one, buyer 3 needs
the first for their binary value and failure pays zero, two unit rounds from zero under fixed
group priorities can award the first good to buyer 3 at their bid and the second to buyer 1 for
one unit at all 16 profiles. -/
theorem two_rounds (r : Profile 4 2) :
    Path held ∅ (bids bundles r) (Four.select (bids bundles r)) 0 2 (bids bundles r) ∧
    Clears held (bids bundles r) (bids bundles r) (placement (market.give r)) ∧
    ∀ i, realCharges charges i r = bids bundles r i (held (placement (market.give r)) i) := by
  obtain ⟨env, _, _, ⟨n, path⟩, clear⟩ := legal_runs r
  have h := path.total env (initial _ _)
  rw [clear.tight, allocation, bids_eq] at h
  have len : n = 2 := by
    split at h
    · exact split_gap univ n h (by decide)
    · exact split_gap Four.absent n h (by decide)
  exact ⟨len ▸ path, clear, fun i => charge_eq i r⟩

/-- If buyer 0 needs both goods and buyers 1 and 2 need the second for value one, buyer 3 needs
the first for their binary value and failure pays zero, giving the first good to buyer 3 and the
second to buyer 1 maximizes total value over all 25 placements at all 16 binary profiles. -/
theorem efficient : Efficiency.Efficient market.realValue market.give := by
  intro r a
  simp only [Efficiency.welfare, value_eq]
  obtain ⟨_, _, _, run⟩ := legal_runs r
  exact supplies_iff.mp run.2.1 (placement a)

/-- If buyer 0 needs both goods and buyers 1 and 2 need the second for value one, buyer 3 needs
the first for their binary value and failure pays zero, awarding the first good to 3 at their
bid and the second to 1 for one unit with losers paying zero leaves every truthful buyer with
zero net payoff at all 16 profiles. -/
theorem truthful_payoff (i : Four.Buyer) (r : Profile 4 2) :
    market.realValue i (r i) (market.give r) - realCharges charges i r = 0 := by
  rw [value_eq, charge_eq]
  exact sub_self _

/-- If four buyers have binary reports, the first good goes to buyer 3 at their reported value,
the second goes to buyer 1 for its value of one and losers pay and receive zero, every truthful
buyer’s value minus charge meets the zero outside option at every profile. -/
theorem participates : Profiles.Participates market (realCharges charges) := by
  intro i r
  exact le_of_eq (truthful_payoff i r).symm

/-- The benchmark for each buyer is the highest total the other buyers
can get from reallocating both goods. -/
def benchmark (i : Four.Buyer) (r : Profile 4 2) : ℝ :=
  value held (bids bundles r) (univ.erase i)

/-- When every placement is feasible, the original auction's welfare without
a buyer is exactly the pivot level for the 25-outcome market. -/
theorem pivot : Efficiency.Pivot market.realValue benchmark := by
  intro i r
  obtain ⟨a, ha⟩ := attains held (bids bundles r) (univ.erase i)
  constructor
  · refine ⟨placement.symm a, ?_⟩
    simp only [Efficiency.others, value_eq, placement.apply_symm_apply, benchmark, ha, bids]
  · rintro _ ⟨a, rfl⟩
    simp only [Efficiency.others, value_eq]
    exact assignment_le held (bids bundles r) _ (placement a)

/-- If buyer 0 needs both goods and buyers 1 and 2 need the second for value one, buyer 3 needs
the first for their binary value and failure pays zero, awarding the first good to 3 and the
second to 1 makes buyer 1 the only buyer paying a positive pivot charge, exactly one, across all
16 profiles and 25 feasible placements. -/
theorem pivot_charges (i : Four.Buyer) (r : Profile 4 2) :
    Efficiency.groves market.realValue market.give benchmark i r = if i = 1 then 1 else 0 := by
  have total : Efficiency.welfare market.realValue r (market.give r) =
      value held (bids bundles r) univ := by
    simp only [Efficiency.welfare, value_eq]
    obtain ⟨_, _, _, run⟩ := legal_runs r
    exact run.2.1
  have eq := ((Efficiency.vcg efficient pivot).2 i r).2
  rw [total, sub_eq_zero.mp (truthful_payoff i r)] at eq
  change realCharges charges i r - _ = marginal held (bids bundles r) i at eq
  rw [← sub_sub_cancel (realCharges charges i r) (Efficiency.groves _ _ _ _ _), eq, bids_eq]
  have types : r 3 = 0 ∨ r 3 = 1 := by omega
  rcases types with h | h <;> fin_cases i <;>
    simp [realCharges, charges, h, Four.true_marginal, Four.false_marginal]

/-- (Counterexample to Theorem 5.4.5) When buyer 0 needs both goods, buyers 1 and 2 need the
second and buyer 3 needs the first, with success worth one and failure zero, two unit rounds
from zero with fixed group priorities can give the first good to 3 and the second to 1 and
charge buyer 3 one although the pivot charge across all 25 placements is zero. -/
theorem overcharge (r : Profile 4 2) (h : r 3 = 1) :
    realCharges charges 3 r = 1 ∧
    Efficiency.groves market.realValue market.give benchmark 3 r = 0 := by
  simp [realCharges, charges, h, pivot_charges]

/-- If four buyers have binary reports, the first good always goes to buyer 3 at their bid, the
second to buyer 1 for one unit and losers pay zero, a unilateral change increases value minus
charge by the bid reduction for buyer 3 and by zero for anyone else. -/
theorem gains (i : Four.Buyer) (r : Profile 4 2) (t s : Fin 2) :
    IC.gain (market.input i r) (schedule charges i r) t s =
      if i = 3 then (t.val : ℚ) - s.val else 0 := by
  by_cases hi : i = 3
  · subst i
    simp [IC.gain, Profiles.Market.input, IC.table, schedule, charges, outcome]
  simp [IC.gain, Profiles.Market.input, IC.table, schedule, charges, outcome, hi]

/-- (Counterexample to Lemma 5.4.6) When buyer 0 needs both goods, buyers 1 and 2 need the
second and buyer 3 needs the first, with success worth one and failure zero, with fixed group
priorities and the same final split after two unit rounds from zero, buyer 3 keeps the first
good and raises value minus charge from zero to one by bidding zero whatever the others report. -/
theorem profitable_lie (r : Profile 4 2) :
    market.realValue 3 1 (market.give (update r 3 1)) - realCharges charges 3 (update r 3 1) = 0 ∧
    market.realValue 3 1 (market.give (update r 3 0)) - realCharges charges 3 (update r 3 0) = 1 := by
  simp [Profiles.Market.realValue, outcome, at_split, realCharges, charges]

/-- With four buyers submitting binary reports, if the first good always goes to buyer 3 at
their bid and the second to buyer 1 for one unit, buyer 3 can gain by bidding zero when the
first good is worth one, so honesty is not weakly dominant. -/
theorem not_dsic : ¬IC.DSIC market.realValue market.give (realCharges charges) := by
  intro h
  let r : Profile 4 2 := fun _ => 1
  obtain ⟨honest, lie⟩ := profitable_lie r
  exact (not_le_of_gt zero_lt_one) (lie.symm.trans_le ((h 3 r 1 0).trans_eq honest))

end
end Vohra.ProfileFour
