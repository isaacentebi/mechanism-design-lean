module

public import Vohra.DomainChecks.Endpoint

@[expose] public section

/-! Theorem 4.3.1 still applies to the jump example. Its two outcomes
have shortest round-trip length one. -/

namespace Vohra.DomainChecks.Endpoint
open IC Network Quiver
attribute [local instance] Network.complete
noncomputable section

def gross (t : interval) := value t.val
def award (t : interval) := give t.val

private theorem covers : Function.Surjective award := counterexample.2.2.1

private theorem menu {c : ℝ} (hc : c ∈ interval) : Menu gross award (price c) := by
  intro t i
  obtain ⟨r,rfl⟩ := covers i
  exact (price_iff c).mpr hc t r

private theorem exact_distance (i j : Bool) (x : interval) (hx : award x = j)
    (c : ℝ) (hc : c ∈ interval) (he : gross x j - gross x i = price c j - price c i) :
    dist (outcomeArc gross award) i j = price c j - price c i := by
  have hp := (menu hc).potential covers
  have hb : BddBelow (lengths (outcomeArc gross award) i j) := by
    refine ⟨price c j - price c i,?_⟩
    rintro _ ⟨p,rfl⟩
    exact hp.bound p
  let e : i ⟶ j := ()
  refine le_antisymm ((dist_le hb e.toPath).trans ?_) (le_dist ⟨e.toPath⟩ hp.bound)
  rw [cost_edge]
  exact csInf_le ⟨_,(menu hc).bounds i j⟩ ⟨x,hx,he⟩

/-- For one quasilinear buyer with private type in [0,1], only type 1 valuing the object at 1, all
other values zero and only report 1 winning, the shortest outcome distances are 1 from losing to
winning and 0 back, so truthful charges need not differ by a constant. -/
theorem round_trip :
    dist (outcomeArc gross award) false true = 1 ∧
    dist (outcomeArc gross award) true false = 0 ∧
    ¬ RevenueEquivalent (table gross award) := by
  have f : dist (outcomeArc gross award) false true = 1 := by
    have h := exact_distance false true high (by norm_num [award,high,give]) 1 high.property
      (by norm_num [gross,high,value,price])
    simpa [price] using h
  have b : dist (outcomeArc gross award) true false = 0 := by
    have h := exact_distance true false low (by norm_num [award,low,give]) 0 low.property
      (by norm_num [gross,low,value,price])
    simpa [price] using h
  refine ⟨f,b,?_⟩
  have hi : Implementable (table gross award) := ⟨_,(menu low.property).honest⟩
  intro h
  have hh := (revenue_equivalence covers hi).mp h false true
  linarith

end
end Vohra.DomainChecks.Endpoint
