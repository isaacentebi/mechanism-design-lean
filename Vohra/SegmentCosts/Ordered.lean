module

public import Vohra.IC.Decomposable

@[expose] public section

/-! Page 53. Subdivisions are taken in order from the first type
to the last. A path can visit points of a segment out of order. -/

namespace Vohra.SegmentCosts
open Set IC IC.Geometry Network
attribute [local instance] Network.complete
noncomputable section

variable {E A : Type} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {v : E → A → ℝ} {g : E → A}

/-- Each new endpoint lies beyond the preceding endpoint as seen
from the origin of the path, allowing repeated points. -/
inductive Ordered (s : E) : {t : E} → Route s t → Prop where
  | start : Ordered s (.nil : Route s s)
  | step {m t : E} {r : Route s m} (prev : Ordered s r)
      (between : m ∈ segment ℝ s t) : Ordered s (.cons r () : Route s t)

/-- On a convex type set, splitting each report-to-truth arc at any
point between its endpoints never increases cost exactly when no
ordered finite subdivision costs more than its direct arc. -/
theorem ordered_iff (hs : Convex ℝ S) :
    Decomposes S v g ↔ ∀ s ∈ S, ∀ t ∈ S, ∀ r : Route s t, Ordered s r →
      cost (arc (table v g)) r ≤ arc (table v g) s t := by
  constructor
  · intro hm s h t ht r hr
    induction hr with
    | start => simp [arc]
    | @step m t r _ hb ih =>
      rw [cost_cons]
      exact (add_le_add_left (ih (hs.segment_subset h ht hb)) _).trans (hm s h t ht m hb)
  intro h s ha t hb m ht
  let r : Route s m := .cons .nil ()
  have first : Ordered s r := .step .start (left_mem_segment ℝ s m)
  simpa only [r,cost_cons,cost_nil,zero_add] using h s ha t hb (.cons r ()) (.step first ht)

section Chance

def value (t x : ℝ) := t * x

/-- Giving a risk-neutral buyer with private value t in the unit
interval chance t satisfies decomposition monotonicity on the whole
interval, including the endpoints. -/
theorem splits : Decomposes (Icc (0:ℝ) 1) value id := by
  have ha : AffineValues (Icc (0:ℝ) 1) value := by
    intro x _ y _ a b _ _ _ z
    simp only [value,smul_eq_mul]
    ring
  have h : IC.Geometry.Pairwise (Icc (0:ℝ) 1) value id := by
    intro s _ t _
    simp only [value,id]
    nlinarith [sq_nonneg (s-t)]
  exact h.decomposes (convex_Icc 0 1) ha

def detour : Route (0:ℝ) 1 :=
  let p : Route (0:ℝ) (3/4) := .cons .nil ()
  let q : Route (0:ℝ) (1/4) := .cons p ()
  .cons q ()

/-- With value times winning chance and chance equal to the report,
the simple path 0, 3/4, 1/4, 1 stays on the segment but costs 19/16,
more than the direct cost of 1. -/
theorem backtrack :
    let w := arc (table value id)
    detour.vertices = [0,3/4,1/4,1] ∧ detour.vertices.Nodup ∧
    (∀ x ∈ detour.vertices, x ∈ segment ℝ (0:ℝ) 1) ∧
    cost w detour = 19/16 ∧ w 0 1 = 1 ∧ ¬ Ordered (0:ℝ) detour := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [detour]
  · norm_num [detour]
  · norm_num [detour,segment_eq_Icc zero_le_one]
  · norm_num [detour,arc,table,value]
  · norm_num [arc,table,value]
  · intro h
    have hu := (ordered_iff (convex_Icc (0:ℝ) 1)).mp splits
      0 (by norm_num) 1 (by norm_num) detour h
    norm_num [detour,arc,table,value] at hu

end Chance
end
end Vohra.SegmentCosts
