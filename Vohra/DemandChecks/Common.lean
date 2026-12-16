module

public import Vohra.Rationality.Support

@[expose] public section

/-! Pages 160–161. A common budget is unknown and money left over must be nonnegative. -/

namespace Vohra.Rationality
open Network Finset
noncomputable section

variable {I K : Type} [Fintype K] [Fintype I] {p x : I → Bundle K}

/-- For finite observations and goods at given budgets, the inequalities in (7.1) have
real solutions exactly when the graph of affordable comparisons has no negative cycle. -/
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

/-- For finitely many goods and a finite nonempty sample, the largest bill covers
every observed expenditure. -/
theorem spend_le_largestBill (p x : I → Bundle K) (i : I) :
    spend (p i) (x i) ≤ largestBill p x :=
  le_sup' (fun j => spend (p j) (x j)) (mem_univ i)

/-- For finitely many goods and a finite nonempty sample, any concave quasilinear
utility explaining purchases without borrowing at a common budget also explains them
at the largest observed expenditure. -/
theorem QuasiDemand.at_largestBill {b : ℝ} {u : Bundle K → ℝ}
    (h : QuasiDemand p x (fun _ => b) u) :
    QuasiDemand p x (fun _ => largestBill p x) u := by
  have le : largestBill p x ≤ b := sup'_le _ _ (fun i _ => (h.feasible i).2)
  refine ⟨h.concave, fun i => ⟨(h.feasible i).1, spend_le_largestBill p x i⟩, ?_⟩
  intro i z hz budget
  linarith [h.best i z hz (budget.trans le)]

/-- For finitely many goods and a finite nonempty sample, some common budget permits
a concave quasilinear explanation without borrowing exactly when the largest bill does. -/
theorem quasi_max :
    (∃ b u, QuasiDemand p x (fun _ => b) u) ↔
      ∃ u, QuasiDemand p x (fun _ => largestBill p x) u :=
  ⟨fun ⟨_, u, h⟩ => ⟨u, h.at_largestBill⟩, fun ⟨u, h⟩ => ⟨_, u, h⟩⟩

/-- For a finite nonempty sample of nonnegative bundles of finitely many goods, a common
budget and concave quasilinear utility with no borrowing exist exactly when scaling each
row by at least one, fixed at one below the largest bill, removes all negative cycles. -/
theorem quasi_common_iff (hx : ∀ i, 0 ≤ x i) :
    (∃ b u, QuasiDemand p x (fun _ => b) u) ↔
      ∃ s, Marginal p x (fun _ => largestBill p x) s ∧
        @NoNegative I (complete I) (fun i j => s i * costGap p x i j) :=
  quasi_max.trans (quasi_cycles_iff fun i => ⟨hx i, spend_le_largestBill p x i⟩)

/-- For a finite nonempty sample of nonnegative bundles of finitely many goods at any
common budget above the largest bill, concave quasilinear demand without borrowing is
equivalent to absence of negative cycles on all unscaled comparisons. -/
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
