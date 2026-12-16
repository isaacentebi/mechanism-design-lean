module

public import Vohra.FlowFigures.Unit

@[expose] public section

/-! Pages 34–36 applied to Figure 3.4. The sink price is pinned down
and the other reachable node y has a whole interval of optimal prices. -/

namespace Vohra.FlowFigures.Figure34
open Network Network.Flow Quiver Vertex
noncomputable section

def prices (a : ℝ) : Vertex → ℝ
  | s => 0
  | x => 1
  | y => a
  | t => 9

def optimal (u : Vertex → ℝ) :=
  Potential w u ∧ u s = 0 ∧ ∀ v, Potential w v → v s = 0 → v t ≤ u t

private theorem valid {a : ℝ} (hl : -3 ≤ a) (hu : a ≤ 4) : Potential w (prices a) := by
  intro i j e
  cases e <;> norm_num [w,prices] <;> linarith

/-- All optimal dual prices for Figure 3.4 with the source fixed at zero have
x priced at one, t at nine and y anywhere in the closed interval from −3 to 4. -/
theorem optimal_iff (u : Vertex → ℝ) :
    optimal u ↔ u s = 0 ∧ u x = 1 ∧ u t = 9 ∧ -3 ≤ u y ∧ u y ≤ 4 := by
  constructor
  · rintro ⟨h,hs,hbest⟩
    have hu := (h.bound viaX).trans_eq costs.1
    have hl : 9 ≤ u t := hbest _ (valid (a := 4) (by norm_num) le_rfl) rfl
    have hx := h Arc.sx
    have ht := h Arc.xt
    have hxy := h Arc.xy
    have hyt := h Arc.yt
    norm_num [w] at hx ht hxy hyt
    exact ⟨hs,by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨hs,hx,ht,hl,hu⟩
    have he : u = prices (u y) := by
      funext i
      cases i <;> simp [prices,hs,hx,ht]
    refine ⟨he.symm ▸ valid hl hu,hs,?_⟩
    intro v hv hvs
    linarith [(hv.bound viaX).trans_eq costs.1]

/-- Shortest distances from s in Figure 3.4 are 0, 1, 4 and 9 at s, x, y and t. -/
theorem distances : dist w s = prices 4 := by
  funext i
  have lower (p : Path s i) : prices 4 i ≤ cost w p := by
    simpa [prices] using (valid (a := 4) (by norm_num) le_rfl).bound p
  have attained : ∃ p : Path s i, cost w p = prices 4 i := by
    cases i with
    | s => exact ⟨.nil,by simp [prices]⟩
    | x => exact ⟨.cons .nil Arc.sx,by simp [prices,w]⟩
    | y => exact ⟨.cons (.cons .nil Arc.sx) Arc.xy,by norm_num [prices,w]⟩
    | t => exact ⟨viaX,costs.1⟩
  obtain ⟨p,hp⟩ := attained
  have hb : BddBelow (lengths w s i) := by
    refine ⟨prices 4 i,?_⟩
    rintro _ ⟨q,rfl⟩
    exact lower q
  exact le_antisymm ((dist_le hb p).trans_eq hp) (le_dist ⟨p⟩ lower)

/-- In Figure 3.4 two normalized optimal potentials disagree at reachable y,
and even the distance potential makes xy tight although every cheapest unit flow
leaves that arc unused. -/
theorem dual_checks :
    optimal (prices 0) ∧ optimal (dist w s) ∧ prices 0 y = 0 ∧ dist w s y = 4 ∧
    dist w s y - dist w s x = w x y ∧
    ∀ f ∈ unit, (∀ g ∈ unit, expense w f ≤ expense w g) → f x y = 0 := by
  rw [distances]
  refine ⟨?_,?_,rfl,rfl,?_,?_⟩
  · norm_num [optimal_iff,prices]
  · norm_num [optimal_iff,prices]
  · norm_num [prices,w]
  · intro f hf hm
    rw [(minimum _).mp ⟨hf,hm⟩]
    simp [route,viaX,forget,pulse]

end
end Vohra.FlowFigures.Figure34
