module

public import Vohra.IC.Chords

@[expose] public section

namespace Vohra.IC.Geometry
open Set Network Quiver
attribute [local instance] Network.complete
noncomputable section

variable {E A : Type} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {v : E → A → ℝ} {g : E → A} {s t : E}

def Triangles (S : Set E) (w : E → E → ℝ) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, w a b + w b c + w c a = 0

def Polygonal (S : Set E) (w : E → E → ℝ) :=
  ∀ i j : S, ∀ p q : Route i j,
    cost (fun x y : S => w x y) p = cost (fun x y : S => w x y) q

theorem Potential.polygonal (h : Potential S v g) : Polygonal S (integral v g) := by
  obtain ⟨u, h⟩ := h
  have one {i j : S} (p : Route i j) :
      cost (fun x y : S => integral v g x y) p = u j - u i := by
    induction p with
    | nil => simp
    | @cons a b p _ ih =>
      rw [cost_cons, ih, h _ a.property _ b.property]
      ring
  exact fun _ _ p q => (one p).trans (one q).symm

omit [AddCommGroup E] [Module ℝ E] in
theorem Polygonal.triangles {w : E → E → ℝ} (h : Polygonal S w) : Triangles S w := by
  intro a ha b hb c hc
  let i : S := ⟨a, ha⟩
  let j : S := ⟨b, hb⟩
  let k : S := ⟨c, hc⟩
  let p : Route i j := .cons .nil ()
  let q : Route i k := .cons p ()
  simpa [p, q, i, j, k] using h i i (.cons q ()) .nil

theorem Triangles.potential (h : Triangles S (integral v g)) : Potential S v g := by
  rcases S.eq_empty_or_nonempty with e | ⟨a, ha⟩
  · exact ⟨fun _ => 0, by simp [e]⟩
  refine ⟨integral v g a, fun s hs t ht => ?_⟩
  linarith [h a ha s hs t ht, h a ha t ht a ha, h a ha a ha a ha]

/-- On a convex set of types in a real vector space with affine private values, if no pair gains
in total by swapping outcomes, real charges can make honesty maximize value minus charge exactly
when integrals along polygonal paths depend only on their endpoints, or equivalently when every
triangle has zero integral (4.4.2). -/
theorem polygon_iff (hS : Convex ℝ S) (hv : AffineValues S v) (h : Pairwise S v g) :
    (Implementable (restricted S v g) ↔ Triangles S (integral v g)) ∧
    (Triangles S (integral v g) ↔ Polygonal S (integral v g)) := by
  exact ⟨(path_iff hS hv).trans ⟨fun k => k.2.polygonal.triangles, fun k => ⟨h, k.potential⟩⟩,
    ⟨fun k => k.potential.polygonal, Polygonal.triangles⟩⟩

/-- Under affine private values on a convex domain, pairwise honesty
inequalities give a truthful price system on every individual segment. -/
theorem Pairwise.segment_prices (h : Pairwise S v g) (hS : Convex ℝ S)
    (hv : AffineValues S v) (hs : s ∈ S) (ht : t ∈ S) :
    ∃ p, Obeys (segment ℝ s t) v g p := by
  classical
  have repr (x : E) : ∃ r : ℝ, x ∈ segment ℝ s t → r ∈ Icc (0 : ℝ) 1 ∧ line s t r = x := by
    by_cases hx : x ∈ segment ℝ s t
    · rw [segment_eq_image] at hx
      obtain ⟨r, hr, e⟩ := hx
      exact ⟨r, fun _ => ⟨hr, e⟩⟩
    exact ⟨0, fun h => (hx h).elim⟩
  choose r hr using repr
  let price := envelope (direction v g s t) 0 0
  have ok : HonestOn (Icc 0 1) (direction v g s t) price :=
    envelope_honest ordConnected_Icc (left_mem_Icc.mpr zero_le_one) (h.monotone hS hv hs ht) 0
  refine ⟨fun x => price (r x) + v s (g x), ?_⟩
  intro x hx y hy
  obtain ⟨a, ex⟩ := hr x hx
  obtain ⟨b, ey⟩ := hr y hy
  have w := ok _ a _ b
  simp only [direction, ex, ey] at w
  have eq (z : A) : v x z = (1 - r x) * v s z + r x * v t z :=
    (congrArg (fun l => v l z) ex).symm.trans (hv.along hs ht a z)
  linarith [eq (g x), eq (g y)]

theorem Pairwise.additive (h : Pairwise S v g) (hS : Convex ℝ S) (hv : AffineValues S v)
    (hs : s ∈ S) (ht : t ∈ S) {m : E} (hm : m ∈ segment ℝ s t) :
    integral v g s m + integral v g m t = integral v g s t := by
  obtain ⟨p, hp⟩ := h.segment_prices hS hv hs ht
  have sub := hS.segment_subset hs ht
  have val : AffineValues (segment ℝ s t) v := fun x hx y hy => hv x (sub hx) y (sub hy)
  have f {a b : E} (ha : a ∈ segment ℝ s t) (hb : b ∈ segment ℝ s t) :=
    hp.envelope (convex_segment s t) val ha hb
  have a : s ∈ segment ℝ s t := left_mem_segment _ _ _
  have b : t ∈ segment ℝ s t := right_mem_segment _ _ _
  rw [f a hm, f hm b, f a b]
  ring

theorem Pairwise.reverse (h : Pairwise S v g) (hS : Convex ℝ S) (hv : AffineValues S v)
    (hs : s ∈ S) (ht : t ∈ S) : integral v g s t + integral v g t s = 0 := by
  obtain ⟨p, hp⟩ := h.segment_prices hS hv hs ht
  have sub := hS.segment_subset hs ht
  have val : AffineValues (segment ℝ s t) v := fun x hx y hy => hv x (sub hx) y (sub hy)
  have f {a b : E} (ha : a ∈ segment ℝ s t) (hb : b ∈ segment ℝ s t) :=
    hp.envelope (convex_segment s t) val ha hb
  have a : s ∈ segment ℝ s t := left_mem_segment _ _ _
  have b : t ∈ segment ℝ s t := right_mem_segment _ _ _
  rw [f a b, f b a]
  ring

end
end Vohra.IC.Geometry
