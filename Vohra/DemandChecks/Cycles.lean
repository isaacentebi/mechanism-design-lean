module

public import Vohra.Rationality.Demand

@[expose] public section

/-! Pages 162–164. Revealed preference, fixed row multipliers and the auxiliary graph. -/

namespace Vohra.Rationality
open Network Quiver
noncomputable section

variable {I K : Type} {A : I → I → ℝ}

/-- If purchases of finitely many divisible goods maximize one locally nonsatiated utility
over affordable nonnegative bundles and each switch around a cycle costs no more at its
starting prices, then every switch preserves utility and costs exactly the same at those
prices. -/
theorem Demand.cycle_tie [Fintype K] {p x : I → Bundle K} {B : I → ℝ}
    {u : Bundle K → ℝ} (h : Demand p x B u) (hn : Nonsatiated u) {i j : I}
    (edge : costGap p x i j ≤ 0)
    (back : @Path I (graph fun a b => costGap p x a b ≤ 0) j i) :
    u (x i) = u (x j) ∧ costGap p x i j = 0 := by
  let : Quiver I := graph fun a b => costGap p x a b ≤ 0
  have weak (a b : I) (le : costGap p x a b ≤ 0) : u (x b) ≤ u (x a) :=
    h.best a _ (h.feasible b).1 ((sub_nonpos.mp le).trans (h.feasible a).2)
  have along {a b : I} (q : Path a b) : u (x b) ≤ u (x a) := by
    induction q with
    | nil => exact le_rfl
    | @cons c d _ e ih => exact (weak c d e.down).trans ih
  refine ⟨le_antisymm (along back) (weak i j edge), edge.eq_or_lt.resolve_right ?_⟩
  intro lt
  exact (h.strict hn i _ (h.feasible j).1 ((sub_neg.mp lt).trans_le (h.feasible i).2)).not_ge
    (along back)

/-- For any square real matrix with zero diagonal and fixed real row factors, levels can be
assigned so that every off-diagonal change from row to column is at most the scaled entry
exactly when every cycle of scaled entries has nonnegative sum. -/
theorem fixed_scale_iff (diag : ∀ i, A i i = 0) (s : I → ℝ) :
    (∃ y : I → ℝ, ∀ i j, i ≠ j → y j ≤ y i + s i * A i j) ↔
      @NoNegative I (complete I) (fun i j => s i * A i j) := by
  let : Quiver I := complete I
  rw [← feasible_iff (connected_complete I)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, fun i j _ => ?_⟩
    by_cases e : i = j
    · subst j
      simp [diag]
    exact sub_le_iff_le_add'.mpr (hy i j e)
  · rintro ⟨y, hy⟩
    exact ⟨y, fun i j _ => sub_le_iff_le_add'.mp (@hy i j ())⟩

variable [Fintype I]

section
attribute [local instance] complete

/-- For a finite square real matrix with strictly positive row factors and no cycle of
negative scaled sum, shortest path costs from any chosen source start at zero, are attained by
paths without repeated vertices and give levels whose changes never exceed the corresponding
scaled entries. -/
theorem shortest_levels {s : I → ℝ} (hs : ∀ i, 0 < s i)
    (safe : NoNegative (fun i j => s i * A i j)) (r : I) :
    ∃ y, Afriat A y s ∧ y r = 0 ∧ ∀ j, ∃ q : Route r j, q.vertices.Nodup ∧
      cost (fun i k => s i * A i k) q = y j ∧
      ∀ p : Route r j, y j ≤ cost (fun i k => s i * A i k) p := by
  let w (i j : I) := s i * A i j
  have potential := safe.dist_potential (connected_complete I) r
  refine ⟨Network.dist w r, ⟨hs, fun i j => @potential i j ()⟩, dist_self safe r, ?_⟩
  intro j
  obtain ⟨q, simple, best⟩ := (shortest_iff (w := w) (connected_complete I r j)).mpr
    fun i _ _ => safe i
  obtain ⟨back⟩ := connected_complete I j r
  have lower := dist_le (safe.bdd back)
  exact ⟨q, simple, le_antisymm (le_dist (connected_complete I r j) best) (lower q), lower⟩

end

/-- If the nonpositive entries of a finite square real matrix form no directed cycle with
negative sum, one set of levels keeps every change along those edges at most the entry both
before and after replacing all negative entries by −1. -/
theorem GARP.auxiliary (h : GARP A) :
    ∃ φ : I → ℝ, ∀ i j, A i j ≤ 0 → φ j - φ i ≤ A i j ∧
      φ j - φ i ≤ if A i j < 0 then -1 else 0 := by
  let : Quiver I := graph fun i j => A i j ≤ 0
  obtain ⟨v, hv⟩ := finite_feasible_iff.mpr h
  refine ⟨fun i => v i - depth v i, ?_⟩
  intro i j le
  have bound := @hv i j ⟨le⟩
  have weak : (depth v i : ℝ) ≤ depth v j :=
    Nat.cast_le.mpr (depth_mono (sub_nonpos.mp (bound.trans le)))
  refine ⟨by linarith, ?_⟩
  split
  · rename_i neg
    have strict : (depth v i : ℝ) + 1 ≤ depth v j := by
      exact_mod_cast Nat.succ_le_of_lt (depth_strict (sub_neg.mp (bound.trans_lt neg)))
    linarith
  · linarith

/-- For a finite square real matrix, the directed edges given by its nonpositive entries have
no cycle of negative sum exactly when they have none after replacing each negative entry by
−1. -/
theorem auxiliary_iff : GARP A ↔
    @NoNegative I (graph fun i j => A i j ≤ 0) (fun i j => if A i j < 0 then -1 else 0) := by
  let : Quiver I := graph fun i j => A i j ≤ 0
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := h.auxiliary
    exact Potential.noNegative (u := φ) fun i j e => (hφ i j e.down).2
  · intro h
    obtain ⟨φ, hφ⟩ := finite_feasible_iff.mpr h
    apply Respects.garp (u := φ)
    constructor
    · intro i j le
      apply sub_nonpos.mp ((@hφ i j ⟨le⟩).trans ?_)
      by_cases neg : A i j < 0 <;> simp [neg]
    · intro i j lt
      apply sub_neg.mp ((@hφ i j ⟨lt.le⟩).trans_lt ?_)
      simp [lt]

end
end Vohra.Rationality
