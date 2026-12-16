module

public import Vohra.Rationality.Demand
public import Vohra.Rationality.Support
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Diagnostics for the two budget statements on pages 160–162. The data are
constructed here to test the implications, not examples quoted from the text. -/

namespace Vohra.Rationality.Diagnostics
open Network
noncomputable section

def prices (i k : Bool) : ℝ :=
  if i then (if k then 1 else 1/8) else (if k then 5/4 else 1/2)

def goods (i k : Bool) : ℝ := if i = k then 1 else 0

def levels (i : Bool) : ℝ := if i then 7/8 else 0

theorem passes : AffordableTest prices goods (fun _ => 1) := by
  let : Quiver Bool := graph fun i j => spend (prices i) (goods j) ≤ 1
  apply Potential.noNegative (w := costGap prices goods) (u := levels)
  intro i j e
  have a : spend (prices i) (goods j) ≤ 1 := e.down
  cases i <;> cases j <;> norm_num [levels, costGap, prices, goods, spend, Fintype.sum_bool] at *

theorem impossible (b : ℝ) : ¬∃ u, QuasiDemand prices goods (fun _ => b) u := by
  rintro ⟨u, h⟩
  have hb : 1 ≤ b := by
    simpa [spend, prices, goods, Fintype.sum_bool] using (h.feasible true).2
  have first := h.slack false true (by
    norm_num [spend, prices, goods, Fintype.sum_bool]
    linarith)
  have second := h.comparison true false (by
    norm_num [spend, prices, goods, Fintype.sum_bool]
    linarith)
  norm_num [costGap, spend, prices, Fintype.sum_bool, goods] at first second
  linarith

/-- Buying (1,0) at prices (1/2, 5/4) and (0,1) at prices (1/8, 1) is affordable at budget 1
and gives no cycle of affordable switches with negative total cost change at starting prices,
yet no common budget and concave utility plus change can explain both purchases without
borrowing. -/
theorem affordable_insufficient :
    (∀ i k, 0 < prices i k) ∧ (∀ i, 0 ≤ goods i ∧ spend (prices i) (goods i) ≤ 1) ∧
    AffordableTest prices goods (fun _ => 1) ∧
    ¬∃ b u, QuasiDemand prices goods (fun _ => b) u := by
  refine ⟨?_, ?_, passes, fun ⟨b, h⟩ => impossible b h⟩
  · intro i k
    cases i <;> cases k <;> norm_num [prices]
  · intro i
    constructor
    · intro k
      simp only [goods, Pi.zero_apply]
      split <;> norm_num
    cases i <;> norm_num [goods, prices, spend, Fintype.sum_bool]

def samePrice (_ : Bool) (_ : Unit) : ℝ := 1

def sizes (i : Bool) (_ : Unit) : ℝ := if i then 2 else 1

/-- Buying one unit and then two of a single divisible good at price 1 each time allows no
cycle of weakly cheaper switches with a strict saving, yet no common budget and locally
nonsatiated concave utility can explain both purchases. -/
theorem different_spending :
    GARP (costGap samePrice sizes) ∧ ¬∃ b, Rational samePrice sizes (fun _ => b) := by
  constructor
  · apply afriat_iff.mp
    refine ⟨fun i => spend (samePrice i) (sizes i), fun _ => 1, fun _ => one_pos, ?_⟩
    intro i j
    rw [one_mul, costGap]
    exact le_rfl
  · rintro ⟨b, u, _, hn, h⟩
    have e := (h.exhaust hn false).trans (h.exhaust hn true).symm
    norm_num [spend, samePrice, sizes] at e

end
end Vohra.Rationality.Diagnostics
