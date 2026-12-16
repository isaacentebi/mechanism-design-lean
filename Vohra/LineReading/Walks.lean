module

public import Vohra.LineReading.Paths
public import Vohra.IC.TriangleCycles
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! Page 53, taking "any path" to include finite walks with repeated vertices. -/

namespace Vohra.LineReading
open IC IC.Geometry Network Set Module Examples.Simplex
attribute [local instance] Network.complete
noncomputable section

variable {E A : Type}

section Segments
variable [AddCommGroup E] [Module ℝ E] {S : Set E} {w : E → A → ℝ} {g : E → A}

def AnyOrder (S : Set E) (w : E → A → ℝ) (g : E → A) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ p : Leg s t, length w g p ≤ arc (table w g) s t

/-- On a convex set of private types with truthful quasilinear prices on each segment,
allowing every finite walk on the segment to cost at most the direct arc, even with repeated
vertices, is equivalent to requiring that every swap preserve total value. -/
theorem any_order_iff (hS : Convex ℝ S) (prices : OnSegments S w g) :
    AnyOrder S w g ↔ ∀ s ∈ S, ∀ t ∈ S,
      arc (table w g) s t + arc (table w g) t s = 0 := by
  constructor
  · intro order s hs t ht
    let there : Leg s t := .cons .nil ()
    let back : Route (first s t) (first s t) := .cons there ()
    have h := order s hs t ht (.cons back ())
    simp only [length,back,there,cost_cons,cost_nil,first,last,arc,table,restricted] at h ⊢
    linarith [prices.pairwise s hs t ht]
  · intro ties s hs t ht p
    let U := restricted (segment ℝ s t) w g
    have sub := hS.segment_subset hs ht
    have h : ∀ a b, arc U a b + arc U b a = 0 :=
      fun a b => ties _ (sub a.property) _ (sub b.property)
    have test := triangle_test h
    exact (test.2.mp (test.1.mp (prices s hs t ht)) _ _ p).le

end Segments

/-- On the three-outcome simplex, if every finite walk within each collinear subset
costs its direct arc, both the printed splitting inequality and the stronger bound
for walks visiting the segment in any order hold. -/
theorem both_readings {w : Vec → A → ℝ} {g : Vec → A}
    (lines : ∀ D ⊆ domain, finrank ℝ (vectorSpan ℝ D) ≤ 1 → Exact (restricted D w g)) :
    Decomposes domain w g ∧ AnyOrder domain w g := by
  have eq (s : Vec) (hs : s ∈ domain) (t : Vec) (ht : t ∈ domain) (p : Leg s t) :
      length w g p = arc (table w g) s t := by
    have col : Collinear ℝ (segment ℝ s t) := by
      apply (collinear_iff_of_mem (left_mem_segment ℝ s t)).mpr
      refine ⟨t-s,?_⟩
      intro m hm
      rw [segment_eq_image] at hm
      obtain ⟨r,_,rfl⟩ := hm
      refine ⟨r,?_⟩
      simp only [vadd_eq_add,smul_sub,sub_smul,one_smul]
      abel
    exact lines _ (Examples.Simplex.convex.segment_subset hs ht) col.finrank_le_one _ _ p
  refine ⟨?_,fun s hs t ht p => (eq s hs t ht p).le⟩
  intro s hs t ht m hm
  let step : Route (first s t) (⟨m,hm⟩ : segment ℝ s t) := .cons .nil ()
  have split := eq s hs t ht (.cons step ())
  simpa only [length,step,cost_cons,cost_nil,zero_add,arc,table,restricted,first,last] using split.le

section Continuous
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {w : E → A → ℝ} {g : E → A}

/-- On a convex subset of a real normed space with continuous private values and at most
countably many assigned outcomes, truthful quasilinear prices on each segment give global
prices if every finite walk along a segment costs at most its direct arc, even with repeats. -/
theorem countable_prices (hS : Convex ℝ S) (hg : (g '' S).Countable)
    (hc : ∀ a ∈ g '' S, ContinuousOn (fun t => w t a) S)
    (prices : OnSegments S w g) (order : AnyOrder S w g) :
    Implementable (restricted S w g) := by
  let U := restricted S w g
  have ties (s t : S) : arc U s t + arc U t s = 0 :=
    (any_order_iff hS prices).mp order _ s.property _ t.property
  apply (triangle_test ties).1.mpr
  intro s m t
  let gap (x : E) := w x (g s) - w x (g m)
  let diff (c : A) := w s (g s) - w s c - (w m (g m) - w m c)
  have in_range : gap '' S ⊆ diff '' (g '' S) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨g x,⟨x,hx,rfl⟩,?_⟩
    have h := ties s ⟨x,hx⟩
    have k := ties m ⟨x,hx⟩
    simp only [arc,U,restricted,gap,diff] at h k ⊢
    linarith
  have c : ContinuousOn gap S :=
    (hc _ ⟨s,s.property,rfl⟩).sub (hc _ ⟨m,m.property,rfl⟩)
  have le (x y : S) : gap x ≤ gap y := by
    by_contra! h
    obtain ⟨z,⟨l,r⟩,hz⟩ := ((hg.image diff).dense_compl ℝ).inter_open_nonempty _
      isOpen_Ioo (nonempty_Ioo.mpr h)
    exact hz (in_range (hS.isPreconnected.intermediate_value y.property x.property c ⟨l.le,r.le⟩))
  have eq := le_antisymm (le m t) (le t m)
  simp only [gap,arc,U,restricted] at eq ⊢
  linarith

end Continuous
end
end Vohra.LineReading
