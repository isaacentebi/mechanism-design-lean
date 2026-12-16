module

public import Vohra.ContinuousValues.Segment

@[expose] public section

/-! Page 62 and Theorem 4.2.12. Normalize the prices on each segment
from a common reference report. On a triangle with that vertex, the two
normalized prices agree with the corresponding triangle price differences. -/

namespace Vohra.IC.Geometry
open Set
noncomputable section

variable {E A : Type} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {v : E → A → ℝ} {g : E → A}

/-- Two truthful quasilinear price schedules on a convex domain have identical price differences when offered values are convex and lower semicontinuous along segments at the reports receiving them. -/
theorem ConvexValues.price_gap (hv : ConvexValues S v g) (hS : Convex ℝ S)
    {p q : E → ℝ} (hp : Obeys S v g p) (hq : Obeys S v g q)
    {s t : E} (hs : s ∈ S) (ht : t ∈ S) : p t - p s = q t - q s := by
  have eq := (supports_iff.mp hp).segment_unique (supports_iff.mp hq) hS hv.convex hs ht
    (hv.lower s hs t ht) (hv.lower t ht s hs)
  unfold rent at eq
  linarith

/-- For one quasilinear agent on a convex set in a real vector space, if each offered outcome’s
private value is convex and cannot jump up along a segment at a type receiving it, any two truthful
price schedules for the same rule differ by one constant across all types, including boundary
types. -/
theorem ConvexValues.revenue (hv : ConvexValues S v g) (hS : Convex ℝ S) :
    RevenueEquivalent (restricted S v g) := by
  classical
  intro p q hp hq
  rcases isEmpty_or_nonempty S with empty | ne
  · exact ⟨0, fun t => isEmptyElim t⟩
  obtain ⟨s⟩ := ne
  let ext (r : S → ℝ) (x : E) := if hx : x ∈ S then r ⟨x, hx⟩ else 0
  have ok (r : S → ℝ) (hr : Honest (restricted S v g) r) : Obeys S v g (ext r) := by
    intro b hb a ha
    simpa only [restricted, ext, dite_eq_left ha, dite_eq_left hb] using hr ⟨b, hb⟩ ⟨a, ha⟩
  refine ⟨p s - q s, fun t => ?_⟩
  have eq := hv.price_gap hS (ok p hp) (ok q hq) s.property t.property
  simp only [ext, s.property, t.property, dite_true, Subtype.coe_eta] at eq
  linarith

/-- If each segment from one reference report has unique truthful price differences, truthful quasilinear prices on every triangle with that vertex suffice for global implementation. -/
theorem glue_triangles_at (a : S)
    (unique : ∀ s ∈ S, RevenueEquivalent (restricted (segment ℝ a.val s) v g))
    (test : ∀ s ∈ S, ∀ t ∈ S, Implementable (restricted (convexHull ℝ {a.val, s, t}) v g)) :
    Implementable (restricted S v g) := by
  have lines (s : S) : ∃ p, Obeys (segment ℝ a.val s.val) v g p := by
    simpa only [insert_eq_of_mem (mem_singleton _), convexHull_pair] using
      implements_iff.mp (test s s.property s s.property)
  choose p hp using lines
  refine ⟨fun s => p s s - p s a, fun t s => ?_⟩
  let T := convexHull ℝ ({a.val, s.val, t.val} : Set E)
  have ha : a.val ∈ T := subset_convexHull ℝ _ (by simp)
  have hs : s.val ∈ T := subset_convexHull ℝ _ (by simp)
  have ht : t.val ∈ T := subset_convexHull ℝ _ (by simp)
  obtain ⟨q, hq⟩ := implements_iff.mp (test s s.property t t.property)
  have align (x : S) (hx : x.val ∈ T) : p x x - p x a = q x - q a := by
    have sub := (convex_convexHull ℝ _).segment_subset ha hx
    obtain ⟨c, hc⟩ := unique x x.property (fun z => p x z) (fun z => q z)
      (fun z r => hp x _ z.property _ r.property)
      (fun z r => hq _ (sub z.property) _ (sub r.property))
    have l : p x a = q a + c := hc ⟨a, left_mem_segment _ _ _⟩
    have r : p x x = q x + c := hc ⟨x, right_mem_segment _ _ _⟩
    linarith
  change v t (g s) - (p s s - p s a) ≤ v t (g t) - (p t t - p t a)
  rw [align s hs, align t ht]
  linarith [hq _ ht _ hs]

/-- For one quasilinear agent on a nonempty convex set in a real vector space, if each offered
outcome’s private value is convex and cannot jump up along a segment at a type receiving it, real
prices make the rule truthful exactly when every triangle with one fixed report as a vertex admits
its own truthful prices, including triangles that collapse to a segment or point. -/
theorem ConvexValues.triangles_at (hv : ConvexValues S v g) (hS : Convex ℝ S) (a : S) :
    Implementable (restricted S v g) ↔
      ∀ s ∈ S, ∀ t ∈ S, Implementable (restricted (convexHull ℝ {a.val, s, t}) v g) :=
  ⟨fun hi _ hs _ ht => restrict_implementation (triangle_subset hS a.property hs ht) hi,
    glue_triangles_at a (fun _ hs =>
      (hv.mono (hS.segment_subset a.property hs) (convex_segment _ _)).revenue
        (convex_segment _ _))⟩

/-- For one quasilinear agent on a convex set in a real vector space, if each offered outcome’s
private value is convex and cannot jump up along a segment at a type receiving it, real prices make
the rule truthful exactly when every triangle in the set admits its own truthful prices, including
triangles that collapse to a segment or point. -/
theorem ConvexValues.triangles (hv : ConvexValues S v g) (hS : Convex ℝ S) :
    Implementable (restricted S v g) ↔ OnTriangles S v g := by
  refine ⟨fun hi _ ha _ hb _ hc => restrict_implementation (triangle_subset hS ha hb hc) hi, ?_⟩
  intro test
  rcases isEmpty_or_nonempty S with empty | ne
  · exact ⟨fun _ => 0, fun t => isEmptyElim t⟩
  obtain ⟨a⟩ := ne
  exact (hv.triangles_at hS a).mpr (test a a.property)

end
end Vohra.IC.Geometry
