module

public import Vohra.IC.LinePrices
public import Vohra.IC.SaksYu

@[expose] public section

/-! Sections 4.2.3 and 4.4. At each report s, linearize the value of the
outcome assigned to s using a supporting affine function. A payment with
the same utility levels supports these weaker inequalities. On a segment,
the linearized inequalities determine all utility differences exactly. -/

namespace Vohra.IC.Geometry
open Set
noncomputable section

section
variable {E A : Type} [AddCommGroup E] [Module ℝ E]
    {S D : Set E} {v : E → A → ℝ} {g : E → A} {w : E → E → ℝ}

/-- The function w(t,s) is affine in t and its change from s to t is no
larger than the change in value of the outcome assigned to s. -/
structure Minorants (S : Set E) (v : E → A → ℝ) (g : E → A) (w : E → E → ℝ) : Prop where
  affine : AffineValues S w
  bound : ∀ s ∈ S, ∀ t ∈ S, w t s - w s s ≤ v t (g s) - v s (g s)

omit [AddCommGroup E] [Module ℝ E] in
theorem supported_iff : Implementable (restricted S v g) ↔ ∃ u, Supports S v g u := by
  rw [implements_iff]
  constructor
  · exact fun ⟨_, h⟩ => ⟨_, supports_iff.mp h⟩
  · rintro ⟨u, h⟩
    refine ⟨fun s => v s (g s) - u s, ?_⟩
    intro t ht s hs
    linarith [h s hs t ht]

theorem Minorants.mono (h : Minorants S v g w) (sub : D ⊆ S) : Minorants D v g w :=
  ⟨fun a ha b hb => h.affine a (sub ha) b (sub hb),
    fun a ha b hb => h.bound a (sub ha) b (sub hb)⟩

theorem Minorants.supports (h : Minorants S v g w) {u : E → ℝ}
    (hu : Supports S v g u) : Supports S w id u := by
  intro s hs t ht
  exact (add_le_add_right (h.bound s hs t ht) (u s)).trans (hu s hs t ht)

theorem Minorants.weaken (h : Minorants S v g w) (hi : Implementable (restricted S v g)) :
    Implementable (restricted S w id) := by
  obtain ⟨u, hu⟩ := supported_iff.mp hi
  exact supported_iff.mpr ⟨u, h.supports hu⟩

theorem Supports.integral_eq {u : E → ℝ} (h : Supports S v g u) (hS : Convex ℝ S)
    (hv : AffineValues S v) {s t : E} (hs : s ∈ S) (ht : t ∈ S) :
    integral v g s t = u t - u s := by
  have ok : Obeys S v g (fun s => v s (g s) - u s) := by
    intro y hy x hx
    linarith [h x hx y hy]
  simpa [rent] using ok.envelope hS hv hs ht

/-- On a convex set of types in a real vector space where each segment admits truthful prices,
replacing each assigned outcome’s private value by an affine lower bound that touches it at the
report preserves whether real prices can make honesty maximize value minus price. -/
theorem Minorants.equivalent (h : Minorants S v g w) (hS : Convex ℝ S)
    (linePrices : OnSegments S v g) :
    Implementable (restricted S v g) ↔ Implementable (restricted S w id) := by
  refine ⟨h.weaken, fun hi => ?_⟩
  obtain ⟨u, hu⟩ := supported_iff.mp hi
  apply supported_iff.mpr
  refine ⟨u, fun s hs t ht => ?_⟩
  obtain ⟨z, hz⟩ := supported_iff.mp (linePrices s hs t ht)
  have lin := h.mono (hS.segment_subset hs ht)
  have a : s ∈ segment ℝ s t := left_mem_segment _ _ _
  have b : t ∈ segment ℝ s t := right_mem_segment _ _ _
  have p := (lin.supports hz).integral_eq (convex_segment s t) lin.affine a b
  linarith [hu.integral_eq hS h.affine hs ht, hz s a t b]

/-- On a convex set of types in a real vector space, if each assigned outcome’s private value has
a global affine lower bound touching it at the report, real charges can make honesty maximize
value minus charge everywhere exactly when every triangular region admits its own such charges,
including segments and points (corrected 4.2.12). -/
theorem convex_triangles (hS : Convex ℝ S) (h : Minorants S v g w) :
    Implementable (restricted S v g) ↔ OnTriangles S v g := by
  refine ⟨fun hi _ ha _ hb _ hc => restrict_implementation (triangle_subset hS ha hb hc) hi, ?_⟩
  intro test
  apply (h.equivalent hS test.segments).mpr
  apply (affine_triangles hS h.affine).mpr
  exact fun a ha b hb c hc => (h.mono (triangle_subset hS ha hb hc)).weaken (test a ha b hb c hc)

/-- On a convex set of types in a real vector space, if each assigned outcome’s private value has
a global affine lower bound touching it at the report, any two charges making honesty maximize
value minus charge for the same rule differ by a constant. -/
theorem convex_revenue (hS : Convex ℝ S) (h : Minorants S v g w) :
    RevenueEquivalent (restricted S v g) := by
  classical
  intro p q hp hq
  let ext (r : S → ℝ) (x : E) := if hx : x ∈ S then r ⟨x, hx⟩ else 0
  have eq (r : S → ℝ) (hr : Honest (restricted S v g) r) (s t : S) :
      integral w id s.val t.val =
        (v t (g t) - r t) - (v s (g s) - r s) := by
    have ok : Obeys S v g (ext r) := by
      intro b hb a ha
      simpa only [restricted, ext, dite_eq_left ha, dite_eq_left hb] using hr ⟨b,hb⟩ ⟨a,ha⟩
    have k := (h.supports (supports_iff.mp ok)).integral_eq hS h.affine s.property t.property
    simpa [rent, ext, s.property, t.property] using k
  rcases isEmpty_or_nonempty S with empty | ne
  · exact ⟨0, fun t => isEmptyElim t⟩
  obtain ⟨s⟩ := ne
  exact ⟨p s - q s, fun t => by linarith [eq p hp s t, eq q hq s t]⟩

end

/-- For finite-dimensional real types, if a chosen slope at each report supports the assigned
outcome’s value from below on the type set, the dot product with that slope understates or matches
the value change from that report to any type. -/
theorem gradient_minorants {K A : Type} [Fintype K] {S : Set (K → ℝ)}
    {v : (K → ℝ) → A → ℝ} {g : (K → ℝ) → A} {d : (K → ℝ) → K → ℝ}
    (h : ∀ s ∈ S, ∀ t ∈ S, v s (g s) + (t - s) ⬝ᵥ d s ≤ v t (g s)) :
    Minorants S v g (fun t s => t ⬝ᵥ d s) := by
  refine ⟨fun s hs t ht a b ha hb e z => dot_affine S s hs t ht a b ha hb e (d z), ?_⟩
  intro s hs t ht
  rw [← sub_dotProduct]
  linarith [h s hs t ht]

/-- On a convex type set in a real normed space where pairwise swaps never raise total private
value and splitting edges along segments never raises cost, integrating chosen slopes supporting
assigned values from below at each report gives three equivalent tests for cyclic monotonicity,
namely path independence on polygons, zero integral around every triangle and zero integral around
triangles in one neighborhood per type (4.4.3). -/
theorem convex_integrals {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v : E → A → ℝ} {g : E → A} {w : E → E → ℝ}
    (hS : Convex ℝ S) (h : Minorants S v g w) (pair : Pairwise S v g) (dm : Decomposes S v g) :
    (CyclicallyMonotone (restricted S v g) ↔ LocalTriangles S (integral w id)) ∧
    (CyclicallyMonotone (restricted S v g) ↔ Triangles S (integral w id)) ∧
    (CyclicallyMonotone (restricted S v g) ↔ Polygonal S (integral w id)) := by
  have lines := dm.segment_prices hS pair
  have lins : OnSegments S w id := fun s hs t ht =>
    (h.mono (hS.segment_subset hs ht)).weaken (lines s hs t ht)
  have eq := (cyclic_iff (restricted S v g)).symm.trans (h.equivalent hS lines)
  have k := polygon_iff hS h.affine lins.pairwise
  exact ⟨eq.trans (lins.pairwise.local_iff hS h.affine), eq.trans k.1, (eq.trans k.1).trans k.2⟩

end
end Vohra.IC.Geometry
