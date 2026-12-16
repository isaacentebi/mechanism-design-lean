module

public import Vohra.IC.LinePrices
public import Vohra.IC.Subdivision
public import Vohra.IC.Connected

@[expose] public section

/-! Theorem 4.2.13 when the set of actual assignments is finite and their
values are continuous.  Each segment then has a unique price difference.
Local menus make these differences sum to zero around small triangles.
The existing triangle subdivision argument extends this to all triangles. -/

namespace Vohra.LineReading
open IC IC.Geometry Set Filter Topology Metric
noncomputable section

variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {w : E → A → ℝ} {g : E → A}

private theorem unique_on_segment (hS : Convex ℝ S) (hg : (g '' S).Finite)
    (hc : ∀ a ∈ g '' S, ContinuousOn (fun t => w t a) S)
    {a b : E} (ha : a ∈ S) (hb : b ∈ S) :
    RevenueEquivalent (restricted (segment ℝ a b) w g) := by
  let D := segment ℝ a b
  have sub : D ⊆ S := hS.segment_subset ha hb
  have incl : g '' D ⊆ g '' S := image_mono sub
  let _ : Fintype (g '' D) := (hg.subset incl).fintype
  let _ : ConnectedSpace D := isConnected_iff_connectedSpace.mp
    ((convex_segment a b).isConnected ⟨a,left_mem_segment ℝ a b⟩)
  let f (t : D) : g '' D := ⟨g t,⟨t,t.property,rfl⟩⟩
  have onto : Function.Surjective f := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  exact connected_revenue (v := fun (t : D) (c : g '' D) => w t.val c.val) onto fun c =>
    continuousOn_iff_continuous_domRestrict.mp ((hc _ (incl c.property)).mono sub)

omit [NormedSpace ℝ E] in
private theorem near_prices (hg : (g '' S).Finite)
    (hc : ∀ a ∈ g '' S, ContinuousOn (fun t => w t a) S)
    (pair : Geometry.Pairwise S w g) (x : E) (hx : x ∈ S) :
    ∃ r > 0, Obeys (S ∩ ball x r) w g (fun t => w x (g t)) := by
  let _ := hg.fintype
  let region (a : A) := {y | y ∈ S ∧ g y = a}
  have near : ∀ᶠ t in 𝓝 x, ∀ a : g '' S, t ∈ region a → x ∈ closure (region a) := by
    apply eventually_all.mpr
    intro a
    by_cases h : x ∈ closure (region a)
    · exact Eventually.of_forall fun _ _ => h
    refine (show ∀ᶠ t in 𝓝 x, t ∈ (closure (region a))ᶜ from
      isClosed_closure.isOpen_compl.mem_nhds h).mono ?_
    exact fun _ ht ha => (ht (subset_closure ha)).elim
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨r,hr,?_⟩
  intro t ht s hs
  have limit : x ∈ closure (region (g s)) :=
    sub hs.2 ⟨_,s,hs.1,rfl⟩ ⟨hs.1,rfl⟩
  have inc : region (g s) ⊆ S := fun _ h => h.1
  have key : w t (g s) + w x (g t) ≤ w t (g t) + w x (g s) := by
    apply ContinuousWithinAt.closure_le (f := fun y => w t (g s) + w y (g t))
      (g := fun y => w t (g t) + w y (g s)) limit
    · exact continuousWithinAt_const.add ((hc _ ⟨_,ht.1,rfl⟩ x hx).mono inc)
    · exact continuousWithinAt_const.add ((hc _ ⟨_,hs.1,rfl⟩ x hx).mono inc)
    · rintro y ⟨hy,e⟩
      simpa only [e] using pair t ht.1 y hy
  linarith

/-- On a convex set of private types in a real normed space with finitely many distinct
assignments and continuous values for each one, real charges make honesty maximize
value minus charge globally exactly when each segment admits its own truthful charges. -/
theorem finite_prices_iff (hS : Convex ℝ S) (hg : (g '' S).Finite)
    (hc : ∀ a ∈ g '' S, ContinuousOn (fun t => w t a) S) :
    Implementable (restricted S w g) ↔ OnSegments S w g := by
  refine ⟨fun h _ hs _ ht => restrict_implementation (hS.segment_subset hs ht) h,?_⟩
  intro lines
  have each (a : E) (ha : a ∈ S) (b : E) (hb : b ∈ S) :
      ∃ p, Obeys (segment ℝ a b) w g p := implements_iff.mp (lines a ha b hb)
  choose! p hp using each
  let d (a b : E) := p a b b - p a b a
  have agree {D : Set E} (sub : D ⊆ S) (conv : Convex ℝ D)
      {q : E → ℝ} (hq : Obeys D w g q) (a : E) (ha : a ∈ D) (b : E) (hb : b ∈ D) :
      d a b = q b - q a := by
    have inc := conv.segment_subset ha hb
    obtain ⟨c,eq⟩ := unique_on_segment hS hg hc (sub ha) (sub hb)
      (fun z => p a b z) (fun z => q z)
      (fun t s => hp a (sub ha) b (sub hb) _ t.property _ s.property)
      (fun t s => hq _ (inc t.property) _ (inc s.property))
    have l : p a b a = q a + c := eq ⟨a,left_mem_segment _ _ _⟩
    have r : p a b b = q b + c := eq ⟨b,right_mem_segment _ _ _⟩
    unfold d
    linarith
  have reverse (a : E) (ha : a ∈ S) (b : E) (hb : b ∈ S) : d a b + d b a = 0 := by
    have h := agree (hS.segment_subset ha hb) (convex_segment a b) (hp a ha b hb)
    rw [h _ (right_mem_segment _ _ _) _ (left_mem_segment _ _ _)]
    unfold d
    ring
  have mid (a : E) (ha : a ∈ S) (b : E) (hb : b ∈ S) :
      d a (midpoint ℝ a b) + d (midpoint ℝ a b) b = d a b := by
    have h := agree (hS.segment_subset ha hb) (convex_segment a b) (hp a ha b hb)
    have m := midpoint_mem_segment (𝕜 := ℝ) a b
    rw [h _ (left_mem_segment _ _ _) _ m,h _ m _ (right_mem_segment _ _ _)]
    unfold d
    ring
  have small : LocalTriangles S d := by
    intro x hx
    obtain ⟨r,hr,hq⟩ := near_prices hg hc lines.pairwise x hx
    refine ⟨ball x r,isOpen_ball,mem_ball_self hr,?_⟩
    have h := agree inter_subset_left (hS.inter (convex_ball x r)) hq
    intro a ha b hb c hc
    rw [h a ha b hb,h b hb c hc,h c hc a ha]
    ring
  have tri := small.global hS reverse mid
  rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · exact implements_iff.mpr ⟨fun _ => 0,by simp [Obeys]⟩
  refine implements_iff.mpr ⟨d a,?_⟩
  intro t ht s hs
  have k := hp s hs t ht t (right_mem_segment _ _ _) s (left_mem_segment _ _ _)
  have eq : d a t - d a s = d s t := by linarith [tri a ha s hs t ht,reverse a ha t ht]
  change w t (g s) - d a s ≤ w t (g t) - d a t
  change d a t - d a s = p s t t - p s t s at eq
  linarith

end
end Vohra.LineReading
