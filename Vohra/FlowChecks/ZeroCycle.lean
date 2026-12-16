module

public import Vohra.FlowChecks.Minimum
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Page 33. A cheapest unit flow need not be extreme, even when the source reaches every vertex. -/

namespace Vohra.FlowChecks.ZeroCycle
open Network Network.Flow Quiver
noncomputable section

inductive Vertex | s | t | u deriving DecidableEq, Fintype
open Vertex

inductive Arc : Vertex → Vertex → Type
  | st : Arc s t
  | su : Arc s u
  | us : Arc u s

instance : Quiver Vertex := ⟨Arc⟩

def direct : Path s t := .cons .nil Arc.st
def cycle : Path s s := .cons (.cons .nil Arc.su) Arc.us
def detour : Path s t := cycle.comp direct

def w (_ j : Vertex) : ℝ := if j = t then 1 else 0
def price (j : Vertex) : ℝ := if j = t then 1 else 0
def shipment (c : ℝ) : Flow Vertex :=
  incidence (forget direct) + c • incidence (forget cycle)

private theorem lower_bound (x : Flow Vertex) (hx : x ∈ unitPoly (arcs Vertex) s t) :
    1 ≤ expense w x := by
  have hp : Potential w price := by
    intro i j e
    cases e <;> norm_num [w, price]
  simpa [price] using unit_bound hx hp

private theorem amounts (c : ℝ) : shipment c s u = c ∧ shipment c u s = c := by
  simp [shipment, direct, cycle, forget, pulse]

/-- With only arcs s→t, s→u and u→s costing 1, 0 and 0 respectively and no capacity limits,
one unit on s→t plus any positive real circulation around s→u→s minimizes cost at 1 among
nonnegative real unit flows from s to t yet fails to be extreme. -/
theorem optimal_with_cycle (c : ℝ) (hc : 0 < c) :
    cost w cycle = 0 ∧ shipment c ∈ unitPoly (arcs Vertex) s t ∧
    shipment c s u = c ∧ shipment c u s = c ∧ expense w (shipment c) = 1 ∧
    (∀ x ∈ unitPoly (arcs Vertex) s t, expense w (shipment c) ≤ expense w x) ∧
    shipment c ∉ (unitPoly (arcs Vertex) s t).extremePoints ℝ := by
  have hf (r : ℝ) (hr : 0 ≤ r) : shipment r ∈ unitPoly (arcs Vertex) s t :=
    unit_add_cycle (path_feasible direct) cycle hr
  have hfree : cost w cycle = 0 := by simp [cycle, w]
  have hcost : expense w (shipment c) = 1 := by
    rw [shipment, expense_add, expense_smul, expense_inc, expense_inc,
      cost_forget, cost_forget, hfree]
    simp [direct, w]
  refine ⟨hfree, hf c hc.le, (amounts c).1, (amounts c).2, hcost,
    fun x hx => hcost.trans_le (lower_bound x hx), ?_⟩
  intro he
  have hmid : shipment c ∈ openSegment ℝ (shipment 0) (shipment (2 * c)) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i j
    simp only [shipment, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h := he.2 (hf 0 le_rfl) (hf (2 * c) (by linarith)) hmid
  exact hc.ne ((amounts 0).1.symm.trans ((congrFun (congrFun h s) u).trans (amounts c).1))

/-- With only arcs s→t, s→u and u→s costing 1, 0 and 0 respectively and no capacity limits,
s→u→s→t repeats a vertex and is shortest at cost 1, yet sending one unit along it fails to
be extreme among nonnegative real unit flows from s to t. -/
theorem nonsimple_walk :
    ¬ detour.vertices.Nodup ∧ cost w detour = 1 ∧
    (∀ p : Path s t, cost w detour ≤ cost w p) ∧
    incidence (forget detour) ∉ (unitPoly (arcs Vertex) s t).extremePoints ℝ := by
  have hc : cost w detour = 1 := by simp [detour, cycle, direct, w]
  refine ⟨by simp [detour, cycle, direct], hc, ?_, ?_⟩
  · intro p
    have h := lower_bound _ (path_feasible p)
    rwa [expense_inc, cost_forget, ← hc] at h
  · have he : incidence (forget detour) = shipment 1 := by
      change incidence (@Path.comp Vertex (complete Vertex) s s t (forget cycle) (forget direct)) = _
      rw [inc_comp, shipment, one_smul, add_comm]
    rw [he]
    obtain ⟨_, _, _, _, _, _, hne⟩ := optimal_with_cycle 1 zero_lt_one
    exact hne

end
end Vohra.FlowChecks.ZeroCycle
