module

public import Vohra.ContinuousValues.Prices
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-! Theorem 4.2.12 with affine sections. A collinear triple can be
enlarged inside the domain before taking its affine span, so testing
only sections of dimension exactly two is enough in dimension at least two. -/

namespace Vohra.IC.Geometry
open Set Module AffineSubspace
noncomputable section

variable {E A : Type} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {v : E → A → ℝ} {g : E → A}

/-- For one quasilinear agent on a convex set in a real vector space, if each offered outcome’s
private value is convex and cannot jump up along a segment at a type receiving it, real prices make
the rule truthful exactly when each coplanar subset admits its own truthful prices. -/
theorem ConvexValues.coplanar (hv : ConvexValues S v g) (hS : Convex ℝ S) :
    Implementable (restricted S v g) ↔
      ∀ D ⊆ S, Coplanar ℝ D → Implementable (restricted D v g) := by
  refine ⟨fun hi _ sub _ => restrict_implementation sub hi, fun test => (hv.triangles hS).mpr ?_⟩
  intro a ha b hb c hc
  apply test _ (triangle_subset hS ha hb hc)
  rw [Coplanar, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  exact coplanar_triple ℝ a b c

variable [FiniteDimensional ℝ E]

private theorem enlarge {D : Set E} (ne : D.Nonempty) (sub : D ⊆ S) {n : ℕ}
    (hn : finrank ℝ (vectorSpan ℝ D) ≤ n) (lim : n ≤ finrank ℝ (vectorSpan ℝ S)) :
    ∃ T, D ⊆ T ∧ T ⊆ S ∧ finrank ℝ (vectorSpan ℝ T) = n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨D, Subset.rfl, sub, rfl⟩
  | succ k _ ih =>
    obtain ⟨T, dt, ts, ht⟩ := ih ((Nat.le_succ k).trans lim)
    have miss : ¬ S ⊆ (affineSpan ℝ T : Set E) := by
      intro incl
      have le := direction_le (affineSpan_le.mpr incl)
      rw [direction_affineSpan, direction_affineSpan] at le
      exact Nat.not_succ_le_self k (lim.trans ((Submodule.finrank_mono le).trans_eq ht))
    obtain ⟨x, hx, out⟩ := Set.not_subset.mp miss
    obtain ⟨y, hy⟩ := (ne.mono dt).mono (subset_affineSpan ℝ T)
    have hxy : x -ᵥ y ∉ (affineSpan ℝ T).direction :=
      fun h => out ((vsub_right_mem_direction_iff_mem hy x).mp h)
    refine ⟨insert x T, dt.trans (subset_insert _ _), insert_subset_iff.mpr ⟨hx, ts⟩, ?_⟩
    rw [← direction_affineSpan, ← affineSpan_insert_affineSpan, direction_affineSpan_insert hy,
      sup_comm, Submodule.finrank_sup_span_singleton hxy, direction_affineSpan, ht]

/-- For one quasilinear agent on a convex set of affine dimension at least two in a
finite-dimensional real space, if each offered outcome’s private value is convex and cannot jump up
along a segment at a type receiving it, real prices make the rule truthful exactly when each
two-dimensional section cut out by an affine plane admits its own truthful prices. -/
theorem ConvexValues.planes (hv : ConvexValues S v g) (hS : Convex ℝ S)
    (dim : 2 ≤ finrank ℝ (vectorSpan ℝ S)) :
    Implementable (restricted S v g) ↔
      ∀ P : AffineSubspace ℝ E, finrank ℝ P.direction = 2 →
        finrank ℝ (vectorSpan ℝ (S ∩ (P : Set E))) = 2 →
          Implementable (restricted (S ∩ (P : Set E)) v g) := by
  refine ⟨fun hi _ _ _ => restrict_implementation inter_subset_left hi,
    fun test => (hv.triangles hS).mpr ?_⟩
  intro a ha b hb c hc
  have sub : ({a, b, c} : Set E) ⊆ S := by simp [insert_subset_iff, ha, hb, hc]
  obtain ⟨T, incl, ts, ht⟩ := enlarge ⟨a, by simp⟩ sub (coplanar_triple ℝ a b c).finrank_le_two dim
  let P := affineSpan ℝ T
  have hp : finrank ℝ P.direction = 2 := by
    unfold P
    rw [direction_affineSpan, ht]
  have span : affineSpan ℝ (S ∩ (P : Set E)) = P := by
    exact le_antisymm (affineSpan_le.mpr inter_subset_right)
      (affineSpan_mono ℝ (subset_inter ts (subset_affineSpan ℝ T)))
  have rank : finrank ℝ (vectorSpan ℝ (S ∩ (P : Set E))) = 2 := by
    rw [← direction_affineSpan, span, hp]
  exact restrict_implementation
    (subset_inter (triangle_subset hS ha hb hc)
      (convexHull_min (incl.trans (subset_affineSpan ℝ T)) P.convex))
    (test P hp rank)

end
end Vohra.IC.Geometry
