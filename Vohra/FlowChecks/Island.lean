module

public import Vohra.FlowChecks.Extreme
public import Vohra.FlowChecks.Minimum
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Page 34. A shortest walk survives a negative cycle in a separate component. -/

namespace Vohra.FlowChecks.Island
open Network Network.Flow Quiver
noncomputable section

inductive Vertex | s | t | a | b deriving DecidableEq, Fintype
open Vertex

inductive Arc : Vertex → Vertex → Type
  | st : Arc s t
  | ab : Arc a b
  | ba : Arc b a

instance : Quiver Vertex := ⟨Arc⟩

def direct : Path s t := .cons .nil Arc.st
def cycle : Path a a := .cons (.cons .nil Arc.ab) Arc.ba

def w (i _ : Vertex) : ℝ :=
  if i = s then 1 else if i = a then -1 else 0

private theorem from_source {v : Vertex} (p : Path s v) :
    (v = s ∧ cost w p = 0) ∨ (v = t ∧ cost w p = 1) := by
  induction p with
  | nil => simp
  | cons p e ih =>
    cases e <;> simp [w] at ih ⊢
    exact ih

/-- On four distinct vertices with only arcs s→t, a→b and b→a costing 1, −1 and 0
respectively, the direct walk is shortest at cost 1 and its unit flow is extreme, yet the
unreachable cycle makes nonnegative real unit-flow costs unbounded below without capacity
limits. -/
theorem unreachable_cycle :
    ¬ Nonempty (Path s a) ∧ ¬ Nonempty (Path s b) ∧
    cost w cycle = -1 ∧ ¬ NoNegative w ∧
    direct.vertices.Nodup ∧ cost w direct = 1 ∧
    (∀ p : Path s t, cost w direct ≤ cost w p) ∧
    incidence (forget direct) ∈ (unitPoly (arcs Vertex) s t).extremePoints ℝ ∧
    ∀ B : ℝ, ∃ x ∈ unitPoly (arcs Vertex) s t, expense w x < B := by
  have hc : cost w cycle = -1 := by norm_num [cycle, w]
  have hneg : cost w cycle < 0 := by rw [hc]; norm_num
  have hn : direct.vertices.Nodup := by simp [direct]
  have hd : cost w direct = 1 := by simp [direct, w]
  refine ⟨?_, ?_, hc, fun h => hneg.not_ge (h a cycle), hn, hd, ?_,
    simple_path_extreme direct hn, unbounded_of_negative (path_feasible direct) cycle hneg⟩
  · rintro ⟨p⟩
    simpa using from_source p
  · rintro ⟨p⟩
    simpa using from_source p
  · intro p
    have h : cost w p = 1 := by simpa using from_source p
    exact (hd.trans h.symm).le

end
end Vohra.FlowChecks.Island
