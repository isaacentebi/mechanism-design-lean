module

public import Vohra.FullRationing.Profiles

@[expose] public section

/-! Corollary 4.3.6. A report affects the denominator of its own share,
but never the total demand reported by the other retailers. -/

namespace Vohra.FullRationing
open IC Function Finset
open IC.Rationing (D)
open Efficiency (Independent)
attribute [local instance] Network.complete
noncomputable section

variable {I : Type} [Fintype I]

def total (r : Profile I) : ℝ := ∑ j, (r j).val

def proportional (r : Profile I) (i : I) : ℝ := (r i).val / total r

/-- A finite nonempty group of retailers reporting demands in (0,1] has strictly positive
total reported demand. -/
theorem total_pos [Nonempty I] (r : Profile I) : 0 < total r :=
  sum_pos (fun j _ => (r j).property.1) univ_nonempty

/-- For a finite nonempty group reporting demands in (0,1], proportional shares add to one. -/
theorem proportional_sum [Nonempty I] (r : Profile I) : ∑ i, proportional r i = 1 := by
  simp only [proportional, ← Finset.sum_div]
  exact div_self (total_pos r).ne'

/-- For a finite nonempty group of retailers reporting demands in (0,1], dividing one unit in
proportion to reports gives each retailer a quantity in [0,1] and uses at most one unit. -/
theorem proportional_feasible [Nonempty I] : Feasible (proportional (I := I)) :=
  feasible_of_sum (fun r i => (div_pos (r i).property.1 (total_pos r)).le)
    (fun r => (proportional_sum r).le)

variable [DecidableEq I]

def others (i : I) (r : Profile I) : ℝ := ∑ j ∈ univ.erase i, (r j).val

/-- For finitely many retailers reporting demands in (0,1], the sum of everyone else’s
reports is nonnegative for each retailer. -/
theorem others_nonneg (i : I) (r : Profile I) : 0 ≤ others i r :=
  sum_nonneg fun j _ => (r j).property.1.le

/-- For a finite group of at least two retailers reporting demands in (0,1], the sum of
everyone else’s reports is strictly positive for each retailer. -/
theorem others_pos [Nontrivial I] (i : I) (r : Profile I) : 0 < others i r := by
  obtain ⟨j, ne⟩ := exists_ne i
  exact sum_pos (fun k _ => (r k).property.1) ⟨j, mem_erase.mpr ⟨ne, mem_univ j⟩⟩

/-- For finitely many retailers reporting demands in (0,1], changing only one retailer’s
report leaves the sum of the other retailers’ reports unchanged. -/
theorem others_independent : Independent (others (I := I)) := by
  intro i r t
  apply sum_congr rfl
  intro j hj
  rw [update_of_ne (mem_erase.mp hj).1]

/-- For finitely many retailers reporting demands in (0,1], total reported demand equals any
chosen retailer’s report plus the sum of everyone else’s reports. -/
theorem total_split (i : I) (r : Profile I) : total r = (r i).val + others i r :=
  (add_sum_erase univ (fun j => (r j).val) (mem_univ i)).symm

/-- For finitely many retailers reporting demands in (0,1] and splitting one unit
proportionally, a retailer reporting t while others’ reports stay fixed with sum s receives
t/(t + s). -/
theorem own_proportional (i : I) (r : Profile I) :
    own proportional i r = Rationing.proportional (others i r) := by
  funext t
  rw [own, proportional, total_split i, update_self, others_independent]
  rfl

/-- For finitely many retailers reporting demands in (0,1] and splitting one unit
proportionally, a retailer’s share increases strictly with its own report when the other
reports stay fixed and sum to a positive amount. -/
theorem proportional_strict (i : I) (r : Profile I) (hs : 0 < others i r) :
    StrictMono (own proportional i r) := by
  rw [own_proportional]
  intro a b h
  unfold Rationing.proportional
  rw [div_lt_div_iff₀ (add_pos a.property.1 hs) (add_pos b.property.1 hs)]
  linarith [mul_lt_mul_of_pos_right (show a.val < b.val from h) hs]

/-- With other demands fixed in (0,1], each proportional share is continuous
and satisfies one of the three conditions of Theorem 4.3.5. -/
theorem proportional_regime (i : I) (r : Profile I) :
    Continuous (own proportional i r) ∧ Rationing.Regime (own proportional i r) := by
  have hn := others_nonneg i r
  have pos (t : D) := add_pos_of_pos_of_nonneg t.property.1 hn
  rw [own_proportional]
  refine ⟨continuous_subtypeVal.div (continuous_subtypeVal.add continuous_const)
    (fun t => (pos t).ne'), ?_⟩
  rcases hn.eq_or_lt with h | h
  · rw [← h]
    right
    left
    constructor
    · intro t ht
      simpa [Rationing.proportional, div_self t.property.1.ne'] using ht
    · intro t _
      simp [Rationing.proportional, div_self t.property.1.ne']
  rcases le_or_gt 1 (others i r) with high | low
  · left
    intro t
    exact div_lt_self t.property.1 (by linarith [t.property.1])
  · have mono := (proportional_strict i r h).monotone
    rw [own_proportional] at mono
    refine Or.inr (Or.inr ⟨mono, ⟨1 - others i r, sub_pos.mpr low, sub_le_self _ hn⟩,
      ?_, ?_, ?_⟩)
    · simp [Rationing.proportional]
    · intro t ht
      change t.val < 1 - others i r at ht
      exact (lt_div_iff₀ (pos t)).mpr (mul_lt_of_lt_one_right t.property.1 (by linarith))
    · intro t ht
      change 1 - others i r < t.val at ht
      exact div_lt_self t.property.1 (by linarith)

/-- The single-retailer price for the quantity above the crossing point. -/
def shareCharge (i : I) (r : Profile I) : ℝ :=
  max 0 (proportional r i - (1 - others i r))

/-- For finitely many retailers reporting demands in (0,1] and splitting one unit
proportionally, fixing the other reports with sum s gives the retailer reporting t a charge
equal to the positive part of t/(t + s) − (1 − s). -/
theorem own_shareCharge (i : I) (r : Profile I) :
    (fun t => shareCharge i (update r i t)) =
      Rationing.charge (1 - others i r) (Rationing.proportional (others i r)) := by
  funext t
  rw [shareCharge, others_independent, ← own_proportional, Rationing.charge, own]

/-- For finitely many retailers with demands in (0,1] minimizing unmet demand plus charge
and splitting one unit proportionally, charging max(0, share + others’ demand − 1) makes
truth weakly dominant and fixes truthful charges up to amounts depending only on other
reports. -/
theorem shareCharge_dsic :
    DSIC values (proportional (I := I)) shareCharge ∧ UniquePrices (proportional (I := I)) := by
  have h (i : I) (r : Profile I) :
      Honest (slice values proportional i r) (fun t => shareCharge i (update r i t)) ∧
      RevenueEquivalent (slice values proportional i r) := by
    change Honest (table Rationing.value (own proportional i r)) _ ∧
      RevenueEquivalent (table Rationing.value (own proportional i r))
    rw [own_shareCharge, own_proportional]
    exact Rationing.proportional_rule (others_nonneg i r)
  exact ⟨fun i r => (h i r).1, unique_of_slices fun i r => (h i r).2⟩

/-- Refund the smaller of others' demand and the part of the unit given to others. -/
def proportionalPrice (i : I) (r : Profile I) : ℝ :=
  -min (others i r) (1 - proportional r i)

/-- For finitely many retailers reporting demands in (0,1] and splitting one unit
proportionally, refunding the smaller of others’ total demand s and their combined share is
equivalent to charging max(0, own share + s − 1) minus s. -/
theorem proportionalPrice_eq :
    proportionalPrice (I := I) = shareCharge + (-others) := by
  funext i r
  simp only [proportionalPrice, Pi.add_apply, Pi.neg_apply, shareCharge]
  rcases le_total (others i r) (1 - proportional r i) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith), zero_add]
  · rw [min_eq_right h, max_eq_right (by linarith)]
    ring

/-- For a finite nonempty group of retailers with private demands in (0,1] maximizing refund minus
unmet demand, proportional sharing uses the whole unit and refunding each retailer the smaller of
the others’ total demand and their combined share makes honesty dominant, with refunds unique up
to amounts set by other reports (4.3.6). -/
theorem proportional_rule [Nonempty I] :
    Feasible (proportional (I := I)) ∧ (∀ r : Profile I, ∑ i, proportional r i = 1) ∧
    DSIC values (proportional (I := I)) proportionalPrice ∧ UniquePrices (proportional (I := I)) := by
  refine ⟨proportional_feasible, proportional_sum, ?_, shareCharge_dsic.2⟩
  rw [proportionalPrice_eq]
  exact add_independent shareCharge_dsic.1 (fun i r t => congrArg Neg.neg (others_independent i r t))

/-- For finitely many retailers reporting demands in (0,1] and splitting one unit proportionally,
the refund equal to the smaller of the others’ total demand and their combined share also equals
that combined share times the smaller of total demand and one. -/
theorem proportionalPrice_formula (i : I) (r : Profile I) :
    proportionalPrice i r = (proportional r i - 1) * min (total r) 1 := by
  let : Nonempty I := ⟨i⟩
  have ho : (1 - proportional r i) * total r = others i r := by
    rw [sub_mul, one_mul, proportional, div_mul_cancel₀ _ (total_pos r).ne']
    linarith [total_split i r]
  have hn := sub_nonneg.mpr (proportional_feasible.legal r i).2
  rw [proportionalPrice, ← neg_sub 1 (proportional r i), neg_mul, mul_min_of_nonneg _ _ hn,
    mul_one, ho]

/-- When n ≥ 1 retailers with demands in (0,1] split one unit proportionally and each receives the
smaller of the others’ total demand and their combined share as a refund, total refunds equal (n −
1) times the smaller of total demand and one (4.3.6). -/
theorem proportional_total [Nonempty I] (r : Profile I) :
    ∑ i, proportionalPrice i r = (1 - Fintype.card I : ℝ) * min (total r) 1 := by
  simp only [proportionalPrice_formula, ← sum_mul, sum_sub_distrib, proportional_sum,
    sum_const, card_univ, nsmul_eq_mul, mul_one]

/-- For a finite nonempty group with private demands in (0,1] sharing one unit proportionally and
maximizing refund minus unmet demand, the truthful refund that exactly covers the loss at demand
one equals the smaller of the others’ total demand and their combined share. -/
theorem proportional_normalized [Nonempty I] :
    normalized (proportional (I := I)) = proportionalPrice := by
  obtain ⟨hf, _, hp, hu⟩ := proportional_rule (I := I)
  funext i r
  have h : 1 ≤ total (update r i unitDemand) := by
    rw [total_split i, update_self]
    exact le_add_of_nonneg_right (others_nonneg i _)
  have top : proportionalPrice i (update r i unitDemand) =
      values i unitDemand (proportional (update r i unitDemand)) := by
    rw [proportionalPrice_formula, min_eq_right h, mul_one]
    exact (min_eq_right (sub_nonpos.mpr (hf.legal _ _).2)).symm
  rw [normalized, fromReport, (unique_iff_dist hp).mp hu, update_eq_self, top, sub_add_cancel]

/-- For finitely many retailers reporting demands in (0,1] and splitting one unit
proportionally, refunding the smaller of the others’ total demand and their combined share
covers each retailer’s unmet reported demand and never exceeds one minus that retailer’s
share. -/
theorem proportional_bounds (i : I) (r : Profile I) :
    proportional r i - 1 ≤ proportionalPrice i r ∧
      proportionalPrice i r ≤ values i (r i) (proportional r) := by
  let : Nonempty I := ⟨i⟩
  rw [← proportional_normalized]
  exact (three_cases proportional_feasible proportional_regime).2.2 i r

/-- For a finite nonempty group of retailers with private demands in (0,1] splitting one unit
proportionally, honesty minimizes unmet demand plus charge for every profile exactly when each
charge equals a term set by the other reports minus the smaller of the others’ total demand and
their combined share. -/
theorem proportional_charges_iff [Nonempty I] (P : Charges I) :
    DSIC values proportional P ↔ ∃ C, Independent C ∧ P = proportionalPrice + C :=
  prices_iff proportional_rule.2.2.2 proportional_rule.2.2.1 P

/-- With others' demands fixed, the directed distance for proportional
sharing equals the change in the price for quantity above the crossing. -/
theorem proportional_dist (i : I) (r : Profile I) (s t : D) :
    let p := Rationing.charge (1 - others i r) (Rationing.proportional (others i r))
    Network.dist (arc (slice values proportional i r)) s t = p t - p s := by
  rw [← own_shareCharge]
  exact (unique_iff_dist shareCharge_dsic.1).mp shareCharge_dsic.2 i r s t

/-- With one retailer and positive demand at most one, proportional sharing
always delivers the entire unit at zero normalized charge. -/
theorem proportional_single [Subsingleton I] (i : I) (r : Profile I) :
    proportional r i = 1 ∧ proportionalPrice i r = 0 := by
  have he : univ.erase i = ∅ := by
    ext j
    simp [Subsingleton.elim j i]
  have ho : others i r = 0 := by simp [others, he]
  have hh : proportional r i = 1 := by
    rw [proportional, total_split i, ho, add_zero, div_self (r i).property.1.ne']
  simp [hh, proportionalPrice, ho]

end
end Vohra.FullRationing
