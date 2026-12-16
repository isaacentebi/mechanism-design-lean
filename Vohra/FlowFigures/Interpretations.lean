module

public import Vohra.Network.Duality

@[expose] public section

/-! Section 3.4.1. The energy comparison uses the one-sided inequalities
printed on page 36. Tightness describes entire shortest walks. A single
tight arc need not lie on a shortest walk to the designated sink. -/

namespace Vohra.FlowFigures
open Network Quiver
noncomputable section

variable {V : Type} [Quiver.{0} V] {s t : V} {w : Flow V} {u : V → ℝ}

/-- In any directed network with real vertex prices and real costs per allowed ordered
pair, the price rise is at most the transport cost on every single arc exactly when this
bound holds on every finite walk. -/
theorem no_arbitrage :
    Potential w u ↔ ∀ (i j : V) (p : Path i j), u j - (u i + cost w p) ≤ 0 := by
  constructor
  · intro h i j p
    linarith [h.bound p]
  · intro h i j e
    have hh := h i j e.toPath
    rw [cost_edge] at hh
    linarith

def tight (w : Flow V) (u : V → ℝ) {a b : V} (p : Path a b) : Prop :=
  match p with
  | .nil => True
  | @Path.cons _ _ _ i j q _ => tight w u q ∧ u j - u i = w i j

/-- In any directed network where real prices rise by at most the real cost of each allowed
ordered pair, the price rise along a finite walk equals its cost exactly when equality
holds on every traversed arc. -/
theorem tight_iff (hu : Potential w u) (p : Path s t) :
    tight w u p ↔ u t - u s = cost w p := by
  induction p with
  | nil => simp [tight]
  | cons p e ih =>
    rw [tight,ih,cost_cons]
    constructor
    · rintro ⟨hp,he⟩
      linarith
    · intro he
      constructor <;> linarith [hu.bound p,hu e]

def leastEnergy (w : Flow V) (s t : V) (height : ℝ) (u : V → ℝ) :=
  Potential w u ∧ u s = 0 ∧
    ∀ v, Potential w v → v s = 0 → height - u t ≤ height - v t

variable [Fintype V] {height : ℝ}

/-- In a finite directed network with a reachable sink, among real vertex prices starting
at zero at the source and rising by at most each arc’s real cost, a price system minimizes
fixed height minus sink price exactly when the sink price equals the shortest walk cost. -/
theorem energy_iff (hu : Potential w u) (hs : u s = 0) (hr : Nonempty (Path s t)) :
    leastEnergy w s t height u ↔ u t = dist w s t := by
  have bound (v : V → ℝ) (h : Potential w v) (hz : v s = 0) : v t ≤ dist w s t := by
    apply le_dist hr
    intro p
    simpa [hz] using h.bound p
  constructor
  · intro h
    obtain ⟨v,hv,hvs,hvt⟩ := sharp_potential hu.noNegative s
    exact le_antisymm (bound u hu hs) (by linarith [h.2.2 _ hv hvs,hvt t hr])
  · intro he
    exact ⟨hu,hs,fun v hv hvs => by linarith [bound v hv hvs]⟩

/-- In a finite directed network, if real vertex prices minimize fixed height minus sink
price with the source at zero and each rise bounded by the arc’s real cost, a
source-to-sink walk is shortest exactly when each traversed arc’s price rise equals its
cost. -/
theorem shortest_iff_tight (h : leastEnergy w s t height u) (p : Path s t) :
    (∀ q : Path s t, cost w p ≤ cost w q) ↔ tight w u p := by
  rw [tight_iff h.1]
  constructor
  · intro hmin
    have he := (energy_iff h.1 h.2.1 ⟨p⟩).mp h
    exact le_antisymm (h.1.bound p) (by rw [h.2.1,sub_zero,he]; exact le_dist ⟨p⟩ hmin)
  · intro he q
    exact he.symm.trans_le (h.1.bound q)

end
end Vohra.FlowFigures
