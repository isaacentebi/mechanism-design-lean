module

public import Vohra.IC.RoundTrip
public import Vohra.IC.Polygon

@[expose] public section

/-! Section 4.2.2. It suffices to test the closed walks made of three legs
on the sides of a triangle. Each leg can visit arbitrarily many points on
its side. Degenerate triangles include the pairwise comparisons. -/

namespace Vohra.IC.Geometry
open Set Network Quiver
attribute [local instance] Network.complete
noncomputable section

variable {E A : Type} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {v : E → A → ℝ} {g : E → A}

abbrev first (s t : E) : segment ℝ s t := ⟨s, left_mem_segment _ _ _⟩
abbrev last (s t : E) : segment ℝ s t := ⟨t, right_mem_segment _ _ _⟩
abbrev Leg (s t : E) := Route (first s t) (last s t)

def length (v : E → A → ℝ) (g : E → A) {s t : E} (p : Leg s t) :=
  cost (arc (restricted (segment ℝ s t) v g)) p

def SideCycles (S : Set E) (v : E → A → ℝ) (g : E → A) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ (p : Leg a b) (q : Leg b c) (r : Leg c a),
    0 ≤ length v g p + length v g q + length v g r

theorem SideCycles.pairwise (h : SideCycles S v g) : Pairwise S v g := by
  intro s hs t ht
  have k := h s hs t ht s hs (.cons .nil ()) (.cons .nil ()) (.cons .nil ())
  simp only [length, cost_cons, cost_nil, arc, restricted, first, last] at k
  linarith

theorem Obeys.leg_bound {p : E → ℝ} (h : Obeys S v g p) (hS : Convex ℝ S)
    {s t : E} (hs : s ∈ S) (ht : t ∈ S) (r : Leg s t) : p t - p s ≤ length v g r := by
  have sub := hS.segment_subset hs ht
  have k : Honest (restricted (segment ℝ s t) v g) (fun u => p u) :=
    fun a b => h a (sub a.property) b (sub b.property)
  exact (honest_iff.mp k).bound r

omit [AddCommGroup E] [Module ℝ E] in
theorem slack_le_round {U : Table E ℝ} {p : E → ℝ} (h : Honest U p) {s t : E}
    (r : Route s t) :
    cost (arc U) r - (p t - p s) ≤ cost (fun a b => arc U a b + arc U b a) r := by
  induction r with
  | nil => simp
  | @cons a b r e ih =>
    rw [cost_cons, cost_cons]
    linarith [(honest_iff.mp h) (i := b) (j := a) ()]

theorem Pairwise.approx (h : Pairwise S v g) (hS : Convex ℝ S) (hv : AffineValues S v)
    {s t : E} (hs : s ∈ S) (ht : t ∈ S) {ε : ℝ} (pos : 0 < ε) :
    ∃ r : Leg s t, length v g r < v t (g t) - v s (g s) - integral v g s t + ε := by
  obtain ⟨p, hp⟩ := h.segment_prices hS hv hs ht
  have sub := hS.segment_subset hs ht
  have aff : AffineValues (segment ℝ s t) v := fun x hx y hy => hv x (sub hx) y (sub hy)
  have convex := convex_segment (𝕜 := ℝ) s t
  obtain ⟨r, hr⟩ := cheap_round_trip convex aff g (first s t) (last s t) pos
  have ok : Honest (restricted (segment ℝ s t) v g) (fun u => p u) :=
    fun a b => hp a a.property b b.property
  have less : length v g r - (p t - p s) < ε := (slack_le_round ok r).trans_lt hr
  refine ⟨r, ?_⟩
  rw [hp.envelope convex aff (first s t).property (last s t).property]
  unfold rent
  linarith

theorem SideCycles.integral_le (h : SideCycles S v g) (hS : Convex ℝ S) (hv : AffineValues S v)
    {a b c : E} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    integral v g a b + integral v g b c + integral v g c a ≤ 0 := by
  by_contra! k
  let ε := (integral v g a b + integral v g b c + integral v g c a) / 4
  have pos : 0 < ε := by unfold ε; linarith
  obtain ⟨p, hp⟩ := h.pairwise.approx hS hv ha hb pos
  obtain ⟨q, hq⟩ := h.pairwise.approx hS hv hb hc pos
  obtain ⟨r, hr⟩ := h.pairwise.approx hS hv hc ha pos
  unfold ε at hp hq hr
  linarith [h a ha b hb c hc p q r]

/-- For private values affine on a convex type set in a real vector space, using expected values
for lotteries, real prices can make truth maximize value minus price exactly when every finite
walk around three triangle sides costs at least zero, including degenerate triangles and
intermediate reports in any order along each side (4.2.10). -/
theorem triangle_cycles_iff (hS : Convex ℝ S) (hv : AffineValues S v) :
    Implementable (restricted S v g) ↔ SideCycles S v g := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := implements_iff.mp h
    intro a ha b hb c hc r s t
    linarith [hp.leg_bound hS ha hb r, hp.leg_bound hS hb hc s, hp.leg_bound hS hc ha t]
  · intro h
    apply (polygon_iff hS hv h.pairwise).1.mpr
    intro a ha b hb c hc
    exact le_antisymm (h.integral_le hS hv ha hb hc) (by
      linarith [h.integral_le hS hv ha hc hb, h.pairwise.reverse hS hv ha hb,
        h.pairwise.reverse hS hv hb hc, h.pairwise.reverse hS hv hc ha])

end
end Vohra.IC.Geometry
