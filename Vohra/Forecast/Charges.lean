module

public import Vohra.Forecast.Market

@[expose] public section

/-! Honesty can mean a tie. Deducting the report itself from the
confidence reward erases every incentive, including the incentive to lie. -/

namespace Vohra.Forecast
open Profiles Regret
variable {n : ℕ} (rule : Rule) (v : Fin n → ℚ) (outside : ℚ)

/-- A possible replacement for the individual bill at each report. -/
def adjustment (s : ℚ) : ℚ :=
  match rule with
  | .brier => 0
  | .linear => (s - 1/2)^2
  | .confidence => s

def bills : Charges 1 n := fun _ r => adjustment rule (v (r 0)) - outside

/-- On a common finite rational grid for one risk-neutral forecaster of an external
event, after crediting the outside payoff and charging zero for Brier, squared
distance from half for linear, or the report itself for confidence, any change
from truth loses the squared change in the first two cases and zero in the third. -/
theorem adjusted_loss (i : Fin 1) (r : Profile 1 n) (s : Fin n) :
    let M := market rule v outside
    let P := bills rule v outside
    payoff M P i r (r i) - payoff M P i r s =
      if rule = .confidence then 0 else (v s - v (r i))^2 := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  cases rule <;>
    simp [payoff, market, bills, adjustment, brier_expected, linear_expected, confidence_expected]
  ring

/-- On a common finite rational grid for one risk-neutral forecaster of an
external event, each of these three rewards always admits charges making truth
weakly optimal when subsidies are allowed. -/
theorem no_obstruction :
    Full.assess (market rule v outside) = none := by
  apply (Full.assess_none_iff _).mpr
  refine ⟨realCharges (bills rule v outside), (worstProfile_iff _ _).mp ?_⟩
  rw [worstProfile_none_iff]
  intro i r s
  rw [← sub_nonneg]
  have h := adjusted_loss rule v outside i r s
  dsimp only at h
  rw [h]
  split
  · exact le_rfl
  · exact sq_nonneg _

/-- On a common finite rational grid for one risk-neutral forecaster rewarded
only for the size of the forecast, the highest truthful and voluntary bills
returned by the checker charge each report minus the outside option, leaving
all reports tied with exit. -/
theorem confidence_repair :
    let M := market .confidence v outside
    Full.readPrices (Full.store M 0) = bills .confidence v outside ∧
      ∀ i r s, payoff M (bills .confidence v outside) i r s = 0 := by
  intro M
  have zero (i : Fin 1) (r : Profile 1 n) (s : Fin n) :
      payoff M (bills .confidence v outside) i r s = 0 := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [payoff, M, market, bills, adjustment, confidence_expected]
  refine ⟨?_,zero⟩
  rw [(Full.assessed_prices M (no_obstruction .confidence v outside)).1]
  have truthful : IC.DSIC M.realValue M.give (realCharges (bills .confidence v outside)) := by
    rw [← worstProfile_iff, worstProfile_none_iff]
    intro i r s
    rw [zero, zero]
  have voluntary : Participates M (realCharges (bills .confidence v outside)) := by
    intro i r
    have h := zero i r (r i)
    rw [payoff_self] at h
    simpa only [Market.realValue, realCharges, Rat.cast_sub] using
      (Rat.cast_nonneg (K := ℝ)).mpr h.ge
  funext i r
  apply (Rat.cast_injective (α := ℝ))
  apply le_antisymm _ (highest_dominates truthful voluntary i r)
  have h := highest_participates M i r
  have eq := zero i r (r i)
  rw [payoff_self, sub_eq_zero] at eq
  unfold realCharges
  rw [← eq]
  exact sub_nonneg.mp h

end Vohra.Forecast
