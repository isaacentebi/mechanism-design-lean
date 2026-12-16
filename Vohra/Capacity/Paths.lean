module

public import Vohra.Capacity.Payments

@[expose] public section

/-! Section 6.5.2, Figure 6.3. A grid arc leads from the report to the
true type. The initial charge at (1,1) accounts for the dummy arc. -/

namespace Vohra.Capacity
open IC Network Quiver Finset
noncomputable section

inductive Step (r k : ℕ) : Bid r k → Bid r k → Type
  | across (i : Fin r) (j) : Step r k (i.castSucc,j) (i.succ,j)
  | up (i) (j : Fin k) : Step r k (i,j.castSucc) (i,j.succ)

abbrev grid (r k : ℕ) : Quiver (Bid r k) := ⟨Step r k⟩
attribute [local instance] grid

variable {r k : ℕ} {A P : Menu r k}

def length (A : Menu r k) := arc (table value A)

theorem step_iff (A P : Menu r k) (s t : Bid r k) :
    P t - P s ≤ length A s t ↔ Prefers A P t s := by
  unfold length arc table Prefers
  constructor <;> intro h <;> linarith

/-- For a quantity menu on the finite value and capacity grid, prices satisfy the graph’s potential
inequalities exactly when no type gains by understating either coordinate by one step while fixing
the other. -/
theorem grid_iff : Potential (length A) P ↔ HDown A P ∧ VDown A P := by
  constructor
  · intro h
    exact ⟨fun i j => (step_iff _ _ _ _).mp (h (Step.across i j)),
      fun i j => (step_iff _ _ _ _).mp (h (Step.up i j))⟩
  rintro ⟨hh,hv⟩ s t e
  rw [step_iff]
  cases e with
  | across i j => exact hh i j
  | up i j => exact hv i j

theorem tariff_potential (ha : Bounded A) (hc : ∀ i, Monotone (fun j => A (i,j))) :
    Potential (length A) (tariff A) :=
  grid_iff.mpr ⟨fun i j => (tariff_bind ha i j).ge,
    fun i j => tariff_vertical ha hc i _ _ j.castSucc_le_succ⟩

private theorem up (ha : Bounded A) (j : Fin (k + 1)) :
    ∃ p : Path ((0,0) : Bid r k) (0,j),
      cost (length A) p = tariff A (0,j) - tariff A (0,0) := by
  induction j using Fin.induction with
  | zero => exact ⟨.nil, by simp⟩
  | succ j ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p.cons (Step.up 0 j), ?_⟩
    rw [cost_cons, hp]
    unfold length arc table
    rw [value_eq ha le_rfl, value_eq ha j.castSucc_le_succ]
    simp only [tariff_bottom, level_zero, one_mul]
    ring

private theorem across (ha : Bounded A) (i : Fin (r + 1)) (j : Fin (k + 1)) :
    ∃ p : Path ((0,j) : Bid r k) (i,j),
      cost (length A) p = tariff A (i,j) - tariff A (0,j) := by
  induction i using Fin.induction with
  | zero => exact ⟨.nil, by simp⟩
  | succ i ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p.cons (Step.across i j), ?_⟩
    rw [cost_cons, hp]
    unfold length arc table
    linarith [tariff_bind ha i j]

/-- On finite grids of integer unit values and capacities starting at 1, when units count only up
to true capacity and quantities stay within reported capacity and never fall as capacity rises, a
shortest path through the one-step downward incentive constraints starts at (1, 1), raises
capacity first and then raises value, at a cost equal to the difference in envelope charges
(6.5.10, Figure 6.3). -/
theorem shortest (ha : Bounded A) (hc : ∀ i, Monotone (fun j => A (i,j)))
    (i : Fin (r + 1)) (j : Fin (k + 1)) :
    ∃ p : Path ((0,0) : Bid r k) (0,j), ∃ q : Path ((0,j) : Bid r k) (i,j),
      cost (length A) (p.comp q) = tariff A (i,j) - A (0,0) ∧
      ∀ z : Path ((0,0) : Bid r k) (i,j), cost (length A) (p.comp q) ≤ cost (length A) z := by
  obtain ⟨p,hp⟩ := up ha j
  obtain ⟨q,hq⟩ := across ha i j
  have he : cost (length A) (p.comp q) = tariff A (i,j) - tariff A (0,0) := by
    rw [cost_comp, hp, hq]
    ring
  refine ⟨p,q, by simpa only [tariff_bottom] using he, fun z => ?_⟩
  rw [he]
  exact (tariff_potential ha hc).bound z

/-- On finite grids of integer unit values and capacities starting at 1, with units valued only up
to true capacity and quantities within reported capacity that never fall as capacity rises, the
shortest path cost from (1, 1) equals the sum of each value times the change in quantity at the
destination capacity, starting from zero quantity at value 0, minus the quantity at (1, 1)
(6.5.10). -/
theorem distance_formula (ha : Bounded A) (hc : ∀ i, Monotone (fun j => A (i,j)))
    (p₁ : ℝ) (i : Fin (r + 1)) (j : Fin (k + 1)) :
    Network.dist (length A) (0,0) (i,j) + p₁ =
      (∑ a with a ≤ i, level a * (A (a,j) - previous A a j)) - A (0,0) + p₁ := by
  obtain ⟨p,q,he,hb⟩ := shortest ha hc i j
  rw [← tariff_changes, ← he]
  have low : ∀ z ∈ lengths (length A) (0,0) (i,j), cost (length A) (p.comp q) ≤ z := by
    rintro _ ⟨z,rfl⟩
    exact hb z
  exact congrArg (· + p₁) (le_antisymm (dist_le ⟨_,low⟩ _) (le_dist ⟨p.comp q⟩ hb))

/-- On finite grids of integer unit values and capacities starting at 1, with quasilinear payoffs
up to true capacity and quantities within reported capacity that never fall as capacity rises,
deterring one-step understatements of value or capacity and giving type (1, 1) at least zero
payoff bounds every charge by its discrete envelope price. -/
theorem downward_bound (ha : Bounded A) (hc : ∀ i, Monotone (fun j => A (i,j)))
    (h : HDown A P ∧ VDown A P) (h0 : P (0,0) ≤ A (0,0)) (t : Bid r k) :
    P t ≤ tariff A t := by
  obtain ⟨i,j⟩ := t
  obtain ⟨p,q,he,_⟩ := shortest ha hc i j
  have hb := (grid_iff.mpr h).bound (p.comp q)
  rw [he] at hb
  linarith

end
end Vohra.Capacity
