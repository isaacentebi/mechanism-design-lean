module

public import Vohra.IC.Chords
public import Mathlib.Data.Set.Card

@[expose] public section

/-! Equations (4.8)–(4.10). The arc a → b uses the infimum of b's
advantage over a among reports assigned b. Only achieved outcomes are nodes. -/

namespace Vohra.BinaryMenu
open Set IC
noncomputable section

variable {T A : Type} {v : T → A → ℝ} {g : T → A} {a b : A} {s t : T}

private theorem lower_bound (h : Geometry.Pairwise univ v g) (hs : g s = a) (b : A) :
    v s b - v s a ∈ lowerBounds (differences v g a b) := by
  rintro _ ⟨u, hu, rfl⟩
  have cmp := h s trivial u trivial
  rw [hs, hu] at cmp
  linarith

/-- When swapping two types' outcomes never raises total private value, each
type values its assignment over any offered rival by at least the incoming
arc length and values the rival over its assignment by at most the reverse length. -/
theorem arc_bounds (h : Geometry.Pairwise univ v g) (ha : a ∈ range g) (ht : g t = b) :
    outcomeArc v g a b ≤ v t b - v t a ∧ v t a - v t b ≤ outcomeArc v g b a := by
  obtain ⟨s, hs⟩ := ha
  exact ⟨csInf_le ⟨_, lower_bound h hs b⟩ ⟨t, ht, rfl⟩,
    le_csInf ⟨_, s, hs, rfl⟩ (lower_bound h ht a)⟩

/-- With real private values and other reports fixed, swapping two types’ outcomes never raises
their combined value exactly when every step between attainable outcomes a and b has a finite
cost, the infimum of b’s value minus a’s among types assigned b, and opposite steps always sum to
at least zero (4.8–4.9). -/
theorem pairwise_iff_arcs :
    Geometry.Pairwise univ v g ↔
      ∀ a ∈ range g, ∀ b ∈ range g, BddBelow (differences v g a b) ∧
        0 ≤ outcomeArc v g a b + outcomeArc v g b a := by
  constructor
  · rintro h a ⟨s, hs⟩ b hb
    refine ⟨⟨_, lower_bound h hs b⟩, ?_⟩
    have le : -outcomeArc v g a b ≤ outcomeArc v g b a := by
      refine le_csInf ⟨_, s, hs, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      linarith [(arc_bounds h hb ht).2]
    linarith
  · intro h s _ t _
    obtain ⟨ab, nn⟩ := h (g s) (mem_range_self s) (g t) (mem_range_self t)
    have ba := (h (g t) (mem_range_self t) (g s) (mem_range_self s)).1
    have f : outcomeArc v g (g s) (g t) ≤ v t (g t) - v t (g s) :=
      csInf_le ab ⟨t, rfl, rfl⟩
    have r : outcomeArc v g (g t) (g s) ≤ v s (g s) - v s (g t) :=
      csInf_le ba ⟨s, rfl, rfl⟩
    linarith

end
end Vohra.BinaryMenu
