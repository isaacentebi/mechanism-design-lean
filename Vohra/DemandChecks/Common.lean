module

public import Vohra.Rationality.Support

@[expose] public section

/-! Pages 160–161. A common budget is unknown and money left over must be nonnegative. -/

namespace Vohra.Rationality
open Network Finset
noncomputable section

variable {I K : Type} [Fintype K] [Fintype I] {p x : I → Bundle K}

/-- For finitely many observations and goods at given budgets, real values can keep each value
change at most the cost change on every switch affordable at its starting prices and budget
exactly when these switches have no cycle with negative total cost change (Equation 7.1). -/
theorem affordable_test_iff {B : I → ℝ} :
    AffordableTest p x B ↔
      ∃ y : I → ℝ, ∀ i j, spend (p i) (x j) ≤ B i → y j - y i ≤ costGap p x i j := by
  let : Quiver I := graph fun i j => spend (p i) (x j) ≤ B i
  constructor
  · intro test
    obtain ⟨y, hy⟩ := finite_feasible_iff.mpr test
    exact ⟨y, fun i j cheap => @hy i j ⟨cheap⟩⟩
  · rintro ⟨y, hy⟩
    exact Potential.noNegative (w := costGap p x) (u := y) fun i j e => hy i j e.down

variable [Nonempty I]

def largestBill (p x : I → Bundle K) :=
  univ.sup' univ_nonempty (fun i => spend (p i) (x i))

/-- For a finite nonempty set of observations on finitely many goods, the largest bill covers
every purchase at its observed prices. -/
theorem spend_le_largestBill (p x : I → Bundle K) (i : I) :
    spend (p i) (x i) ≤ largestBill p x :=
  le_sup' (fun j => spend (p j) (x j)) (mem_univ i)

/-- If a finite nonempty sample of purchases of finitely many divisible goods maximizes one
concave utility plus change over nonnegative bundles within a common budget, the same choices
remain optimal for that utility when the budget falls to the largest bill. -/
theorem QuasiDemand.at_largestBill {b : ℝ} {u : Bundle K → ℝ}
    (h : QuasiDemand p x (fun _ => b) u) :
    QuasiDemand p x (fun _ => largestBill p x) u := by
  have le : largestBill p x ≤ b := sup'_le _ _ (fun i _ => (h.feasible i).2)
  refine ⟨h.concave, fun i => ⟨(h.feasible i).1, spend_le_largestBill p x i⟩, ?_⟩
  intro i z hz budget
  linarith [h.best i z hz (budget.trans le)]

/-- For a finite nonempty sample of purchases of finitely many divisible goods, a concave
utility plus change explains demand without borrowing at some common budget exactly when such
an explanation exists at the largest bill. -/
theorem quasi_max :
    (∃ b u, QuasiDemand p x (fun _ => b) u) ↔
      ∃ u, QuasiDemand p x (fun _ => largestBill p x) u :=
  ⟨fun ⟨_, u, h⟩ => ⟨u, h.at_largestBill⟩, fun ⟨u, h⟩ => ⟨_, u, h⟩⟩

/-- For a finite nonempty sample of nonnegative purchases of finitely many divisible goods,
some common budget and concave utility plus change explain demand without borrowing exactly
when all cycles, including unaffordable switches, have nonnegative total cost change after
scaling each switch at its starting prices by a factor per starting observation of at least 1,
fixed at 1 for bills below the largest. -/
theorem quasi_common_iff (hx : ∀ i, 0 ≤ x i) :
    (∃ b u, QuasiDemand p x (fun _ => b) u) ↔
      ∃ s, Marginal p x (fun _ => largestBill p x) s ∧
        @NoNegative I (complete I) (fun i j => s i * costGap p x i j) :=
  quasi_max.trans (quasi_cycles_iff fun i => ⟨hx i, spend_le_largestBill p x i⟩)

/-- For a finite nonempty sample of nonnegative purchases of finitely many divisible goods at
a common budget strictly above the largest bill, a concave utility plus change explains demand
without borrowing exactly when every cycle of switches, including unaffordable ones, has
nonnegative total cost change at the successive starting prices. -/
theorem quasi_above_iff (hx : ∀ i, 0 ≤ x i) {b : ℝ} (hb : largestBill p x < b) :
    (∃ u, QuasiDemand p x (fun _ => b) u) ↔ @NoNegative I (complete I) (costGap p x) := by
  have slack (i : I) := (spend_le_largestBill p x i).trans_lt hb
  rw [quasi_cycles_iff (p := p) (x := x) (B := fun _ => b) fun i => ⟨hx i, (slack i).le⟩]
  constructor
  · rintro ⟨s, hs, cycles⟩
    have one : s = fun _ => 1 := funext fun i => hs.2 i (slack i)
    simpa only [one, one_mul] using cycles
  · intro cycles
    exact ⟨fun _ => 1, ⟨fun _ => le_rfl, fun _ _ => rfl⟩, by simpa only [one_mul]⟩

end
end Vohra.Rationality
