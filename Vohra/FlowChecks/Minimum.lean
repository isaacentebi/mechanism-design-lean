module

public import Vohra.Network.Duality

@[expose] public section

/-! Page 34. A unit flow can carry a circulation in a separate component. -/

namespace Vohra.Network.Flow
open Quiver
variable {V : Type} [Quiver.{0} V] [Fintype V] [DecidableEq V]
  {s t i : V} {x w : Flow V}

/-- In a finite directed network without capacities, adding any nonnegative multiple of a closed walk to a nonnegative real unit flow preserves feasibility. -/
theorem unit_add_cycle (hx : x ∈ unitPoly (arcs V) s t) (p : Path i i)
    {c : ℝ} (hc : 0 ≤ c) :
    x + c • incidence (forget p) ∈ unitPoly (arcs V) s t := by
  refine ⟨fun a b => add_nonneg (hx.1 a b) (mul_nonneg hc (inc_nn _ a b)), ?_, ?_⟩
  · simp [balance_add, balance_smul, hx.2.1]
  · intro a b hab
    simp [hx.2.2 a b hab, forget_zero p a b hab]

/-- In a finite directed network with a feasible nonnegative real unit flow and no capacities, a negative closed walk anywhere drives feasible flow costs below every real bound. -/
theorem unbounded_of_negative (hx : x ∈ unitPoly (arcs V) s t) (p : Path i i)
    (hp : cost w p < 0) (B : ℝ) :
    ∃ y ∈ unitPoly (arcs V) s t, expense w y < B := by
  let r := (expense w x - B) / (-cost w p)
  let c := max 0 r + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos (le_max_left _ _) zero_lt_one
  have hr : r < c := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  refine ⟨_, unit_add_cycle hx p hc.le, ?_⟩
  rw [expense_add, expense_smul, expense_inc, cost_forget]
  linarith [(div_lt_iff₀ (neg_pos.mpr hp)).mp hr]

/-- On a finite real-cost directed network with a route from source to sink, an uncapacitated nonnegative real unit flow of minimum cost exists exactly when every closed walk in the network has nonnegative cost. -/
theorem unit_minimum_iff (hr : Nonempty (Path s t)) :
    (∃ x ∈ unitPoly (arcs V) s t, ∀ y ∈ unitPoly (arcs V) s t,
      expense w x ≤ expense w y) ↔ NoNegative w := by
  constructor
  · rintro ⟨x, hx, hmin⟩ i p
    by_contra! h
    obtain ⟨y, hy, hlt⟩ := improve_of_negative hx p h
    exact hlt.not_ge (hmin y hy)
  · intro h
    obtain ⟨p, _, _, _, hx, _, he, hmin, _⟩ := strong_duality h hr
    exact ⟨_, hx, fun y hy => he.trans_le (hmin y hy)⟩

end Vohra.Network.Flow
