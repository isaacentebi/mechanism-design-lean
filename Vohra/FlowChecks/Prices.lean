module

public import Vohra.Network.Duality
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Page 34. Maximizing the sink price can leave a different reachable node underpriced. -/

namespace Vohra.FlowChecks.Prices
open Network Quiver
noncomputable section

inductive Vertex | s | t | u deriving DecidableEq, Fintype
open Vertex

inductive Arc : Vertex → Vertex → Type
  | st : Arc s t
  | su : Arc s u

instance : Quiver Vertex := ⟨Arc⟩

def price (c : ℝ) : Vertex → ℝ
  | s => 0
  | t => 1
  | u => c

def w (_ j : Vertex) : ℝ := price 5 j

def Optimal (v : Vertex → ℝ) : Prop :=
  Potential w v ∧ v s = 0 ∧ ∀ z, Potential w z → z s = 0 → z t ≤ v t

private theorem feasible {c : ℝ} (hc : c ≤ 5) : Potential w (price c) := by
  intro i j e
  cases e <;> simp [w, price, hc]

/-- With only arcs s → t of cost one and s → u of cost five, the normalized optimal real prices are exactly zero at s, one at t and any value at most five at u. -/
theorem optimal_iff (v : Vertex → ℝ) :
    Optimal v ↔ v s = 0 ∧ v t = 1 ∧ v u ≤ 5 := by
  constructor
  · rintro ⟨hv, hs, hmax⟩
    refine ⟨hs, le_antisymm ?_ (hmax _ (feasible le_rfl) rfl), ?_⟩
    · simpa [hs, w, price] using hv Arc.st
    · simpa [hs, w, price] using hv Arc.su
  · rintro ⟨hs, ht, hu⟩
    refine ⟨?_, hs, ?_⟩
    · intro i j e
      cases e <;> simp [hs, ht, hu, w, price]
    · intro z hz hzs
      rw [ht]
      simpa [hzs, w, price] using hz Arc.st

private theorem distances : dist w s = price 5 := by
  funext i
  have h (q : Path s i) : price 5 i ≤ cost w q := by
    simpa [price] using (feasible le_rfl).bound q
  have attained : ∃ p : Path s i, cost w p = price 5 i := by
    cases i with
    | s => exact ⟨.nil, by simp [price]⟩
    | t => exact ⟨.cons .nil Arc.st, by simp [w]⟩
    | u => exact ⟨.cons .nil Arc.su, by simp [w]⟩
  obtain ⟨p, hp⟩ := attained
  have hb : BddBelow (lengths w s i) := by
    refine ⟨price 5 i, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact h q
  exact le_antisymm ((dist_le hb p).trans_eq hp) (le_dist ⟨p⟩ h)

/-- With only arcs s → t of cost one and s → u of cost five, both the source distances and the prices zero, one, zero at s, t, u maximize the sink price with the source fixed at zero. -/
theorem other_optimal_prices :
    Optimal (dist w s) ∧ dist w s t = 1 ∧ dist w s u = 5 ∧
    Optimal (price 0) ∧ price 0 s = 0 ∧ price 0 t = 1 ∧ price 0 u = 0 ∧
    price 0 u < dist w s u := by
  rw [distances]
  norm_num [optimal_iff, price]

end
end Vohra.FlowChecks.Prices
