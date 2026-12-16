module

public import Vohra.Interpretation.Prices
public import Vohra.InformationTables.Checks

@[expose] public section

/-! Which collections of bills can possibly yield the averages in Example 13?
Rival report zero has no prior mass, so averages do not identify bills there. -/

namespace Vohra.Interpretation
open IC Correlated.Example13 Profiles
noncomputable section

def agrees (P Q : T → T → ℝ) : Prop := ∀ s, s ≠ 0 → ∀ r, P r s = Q r s

def safe (P : T → T → ℝ) : Prop :=
  ∀ s, s ≠ 0 → IR (fun t r => gross t r s) (fun r => P r s)

def honest (P : T → T → ℝ) : Prop :=
  ∀ s, s ≠ 0 → Honest (fun t r => gross t r s) (fun r => P r s)

/-- With Example 13's allocation and average bills, truthful payoffs including exit are
nonnegative against each positive rival bid exactly when the bills there have the shifted
form for some shift from zero to one half, averaging over tie lotteries. -/
theorem classify {P : T → T → ℝ} (h : expectedPay law P = price) :
    safe P ↔ ∃ d ∈ Set.Icc (0:ℝ) (1/2), agrees P (shifted d) := by
  constructor
  · intro hir
    have h1 := hir 1 (by decide)
    have h2 := hir 2 (by decide)
    have z1 := h1 0
    have z2 := h2 0
    have a1 := h1 1
    have a2 := h2 1
    have b1 := h1 2
    have b2 := h2 2
    have hz := congrFun h 0
    have ha := congrFun h 1
    have hb := congrFun h 2
    norm_num [gross, share, Fin.lt_def, expectedPay, law, price, Fin.sum_univ_three]
      at z1 z2 a1 a2 b1 b2 hz ha hb
    refine ⟨P 2 1 - 3/2, ⟨by linarith, by linarith⟩, ?_⟩
    intro s hs r
    fin_cases s <;> norm_num at hs <;> fin_cases r <;>
      norm_num [shifted, charge] <;> linarith
  · rintro ⟨d,hd,he⟩ s hs t
    simp only [he s hs t]
    exact every_state_ir hd s t

/-- Among all bills with Example 13's averages that let every type including exit participate
against either positive rival bid, the base bills are the unique ones on those bids that make
honesty optimal for value minus payment against either bid. -/
theorem unique_on_support {P : T → T → ℝ} (h : expectedPay law P = price) (ir : safe P) :
    honest P ↔ agrees P charge := by
  constructor
  · intro ic
    obtain ⟨d,hd,he⟩ := (classify h).mp ir
    have h1 := ic 1 (by decide) 2 1
    simp only [he 1 (by decide) 1, he 1 (by decide) 2] at h1
    have hle : net d 2 1 1 ≤ net d 2 2 1 := h1
    have hz : d = 0 := by linarith [(switch d).1, hd.1]
    simpa [hz, shifted, agrees] using he
  · intro he s hs t r
    simp only [he s hs r, he s hs t]
    exact implementation.2.2.2.1 s t r

/-- In the two-bidder checker, every expected payoff at the quarter-shifted charges, including
a changed bid or withdrawal, equals the payoff used in the clue calculation for the same
true value, own report and rival report. -/
theorem executable_payoff (i : Fin 2) (r : Profile 2 3) (b : T) :
    (↑(payoff InformationTables.market InformationTables.shifted i r b) : ℝ) =
    net (1/4) (r i) b (r (InformationTables.rival i)) := by
  rw [payoff, Rat.cast_sub]
  change InformationTables.market.realValue i (r i)
    (InformationTables.market.give (Function.update r i b)) -
    realCharges InformationTables.shifted i (Function.update r i b) = _
  rw [InformationTables.gross_eq, InformationTables.shifted_eq]
  have h : InformationTables.rival i ≠ i := by fin_cases i <;> decide
  simp only [Function.update_self, Function.update_of_ne h, net, shifted]

end
end Vohra.Interpretation
