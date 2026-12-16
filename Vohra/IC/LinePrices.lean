module

public import Vohra.IC.Decomposable

@[expose] public section

namespace Vohra.IC.Geometry
open Set
noncomputable section

variable {E A : Type} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {v : E → A → ℝ} {g : E → A}

def OnSegments (S : Set E) (v : E → A → ℝ) (g : E → A) :=
  ∀ s ∈ S, ∀ t ∈ S, Implementable (restricted (segment ℝ s t) v g)

def OnTriangles (S : Set E) (v : E → A → ℝ) (g : E → A) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, Implementable (restricted (convexHull ℝ {a, b, c}) v g)

omit [AddCommGroup E] [Module ℝ E] in
theorem restrict_implementation {D : Set E} (sub : D ⊆ S)
    (h : Implementable (restricted S v g)) : Implementable (restricted D v g) := by
  obtain ⟨p, hp⟩ := implements_iff.mp h
  exact implements_iff.mpr ⟨p, fun t ht s hs => hp t (sub ht) s (sub hs)⟩

theorem OnTriangles.segments (h : OnTriangles S v g) : OnSegments S v g := by
  intro s hs t ht
  have sm : s ∈ convexHull ℝ ({s, t, s} : Set E) := subset_convexHull ℝ _ (by simp)
  have tm : t ∈ convexHull ℝ ({s, t, s} : Set E) := subset_convexHull ℝ _ (by simp)
  exact restrict_implementation ((convex_convexHull ℝ _).segment_subset sm tm) (h s hs t ht s hs)

theorem OnSegments.pairwise (h : OnSegments S v g) : Pairwise S v g := by
  intro s hs t ht
  obtain ⟨_, hp⟩ := implements_iff.mp (h s hs t ht)
  exact hp.pairwise s (left_mem_segment _ _ _) t (right_mem_segment _ _ _)

/-- On a convex set of types in a real vector space, if no pair gains in total by swapping
outcomes and splitting any report-to-truth step along its segment never raises its cost, each
segment admits its own real charges making honesty maximize private value minus charge. -/
theorem Decomposes.segment_prices (dm : Decomposes S v g) (hS : Convex ℝ S)
    (h : Pairwise S v g) : OnSegments S v g := by
  classical
  intro s hs t ht
  let I := Icc (0 : ℝ) 1
  let x (r : I) := line s t r.val
  let U : Table I ℝ := fun a b => v (x a) (g (x b))
  have mem (r : I) : x r ∈ S := line_mem hS hs ht r.property
  have prices : Implementable U := by
    refine ordered_bounds_implement (fun a b => h _ (mem a) _ (mem b)) ?_
    intro a b c ab bc
    have mid : x b ∈ segment ℝ (x a) (x c) := line_between s t ab bc
    exact ⟨dm _ (mem a) _ (mem c) _ mid, dm _ (mem c) _ (mem a) _ (by rw [segment_symm]; exact mid)⟩
  have repr (y : segment ℝ s t) : ∃ r : I, x r = y.val := by
    obtain ⟨y, hy⟩ := y
    rw [segment_eq_image] at hy
    obtain ⟨r, hr, hy⟩ := hy
    exact ⟨⟨r, hr⟩, hy⟩
  choose r hr using repr
  obtain ⟨p, hp⟩ := prices
  refine ⟨p ∘ r, fun a b => ?_⟩
  simpa only [U, hr, restricted, Function.comp_apply] using hp (r a) (r b)

theorem triangle_subset (hS : Convex ℝ S) {a b c : E} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) : convexHull ℝ ({a, b, c} : Set E) ⊆ S :=
  convexHull_min (by simp [Set.insert_subset_iff, ha, hb, hc]) hS

/-- For any number of outcomes with private values affine on a convex type set in a real vector
space, using expected values for lotteries, real prices can make truth maximize value minus price
globally exactly when each triangular region admits its own such prices, even if it collapses to a
segment or point (4.2.11). -/
theorem affine_triangles (hS : Convex ℝ S) (hv : AffineValues S v) :
    Implementable (restricted S v g) ↔ OnTriangles S v g := by
  constructor
  · exact fun h _ ha _ hb _ hc => restrict_implementation (triangle_subset hS ha hb hc) h
  · intro test
    apply (polygon_iff hS hv test.segments.pairwise).1.mpr
    intro a ha b hb c hc
    let V : Set E := {a, b, c}
    have sub : convexHull ℝ V ⊆ S := triangle_subset hS ha hb hc
    have incl := subset_convexHull ℝ V
    have aff : AffineValues (convexHull ℝ V) v := fun x hx y hy => hv x (sub hx) y (sub hy)
    have k := ((path_iff (convex_convexHull ℝ V) aff).mp (test a ha b hb c hc)).2
    exact k.polygonal.triangles a (incl (by simp [V])) b (incl (by simp [V])) c (incl (by simp [V]))

end
end Vohra.IC.Geometry
