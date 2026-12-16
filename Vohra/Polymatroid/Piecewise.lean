module

public import Vohra.Polymatroid.Segments
public import Vohra.Polymatroid.Curve

@[expose] public section

namespace Vohra.Polymatroid
open Finset
noncomputable section

variable {E J : Type} [Fintype E] [DecidableEq E] [Fintype J] [LinearOrder J]
    {g : Finset E → ℝ} {b r : E → J → ℝ}

/-- The linear program uses one variable per segment, retaining the rank limits on the summed
quantities. -/
structure SegmentOpt (g : Finset E → ℝ) (b r : E → J → ℝ)
    (G : Finset (E × J) → ℝ) (z : E × J → ℝ) : Prop where
  rank : IsRank G
  domain : ∀ y, y ∈ poly G ↔ (∀ p, 0 ≤ y p) ∧ totals y ∈ poly g ∧ ∀ p, y p ≤ b p.1 p.2
  greedy : ByScore G (Function.uncurry r) z
  optimal : ∀ y ∈ poly G, score (Function.uncurry r) y ≤ score (Function.uncurry r) z

variable [Nonempty J]

/-- For an optimal greedy solution of the finite segment program with nonempty lists of nonnegative
widths covering each coordinate bound and slopes nondecreasing by index, the totals are feasible and
maximize the sum of piecewise linear returns. -/
theorem SegmentOpt.projects {G : Finset (E × J) → ℝ} {z : E × J → ℝ}
    (h : SegmentOpt g b r G z) (nn : ∀ i j, 0 ≤ b i j) (mono : ∀ i, Monotone (r i))
    (wide : ∀ i, g {i} ≤ ∑ j, b i j) :
    totals z ∈ poly g ∧ ∀ x ∈ poly g,
      ∑ i, curve (b i) (r i) (x i) ≤ ∑ i, curve (b i) (r i) (totals z i) := by
  obtain ⟨low, mem, high⟩ := (h.domain z).mp (corners_extreme h.rank h.greedy.corner).1
  refine ⟨mem, fun x hx => ?_⟩
  let y (p : E × J) := fill (b p.1) (x p.1) p.2
  have total : totals y = x := by
    funext i
    have le : x i ≤ g {i} := by simpa using hx.2 {i}
    exact fill_total _ (le.trans (wide i))
  have ok : y ∈ poly G := (h.domain y).mpr
    ⟨fun p => (fill_bounds (nn _) (hx.1 _) _).1, total.symm ▸ hx,
      fun p => (fill_bounds (nn _) (hx.1 _) _).2⟩
  calc
    _ = score (Function.uncurry r) y := by
      rw [score, Fintype.sum_prod_type]
      rfl
    _ ≤ score (Function.uncurry r) z := h.optimal _ ok
    _ ≤ _ := by
      rw [score, Fintype.sum_prod_type]
      exact sum_le_sum fun i _ => fill_best (mono i) (y := fun j => z (i,j))
        (fun j => low (i,j)) (fun j => high (i,j))

/-- For finitely many nonnegative quantities with subset sums bounded by a nondecreasing submodular
rank zero on the empty set, filling segments in decreasing order of positive slope maximizes the sum
of piecewise linear returns when each has a nonempty finite list of nonnegative widths covering its
feasible range and slopes that never rise in order of use. -/
theorem piecewise_greedy (hg : IsRank g) (nn : ∀ i j, 0 ≤ b i j)
    (mono : ∀ i, Monotone (r i)) (wide : ∀ i, g {i} ≤ ∑ j, b i j) :
    ∃ G z, SegmentOpt g b r G z ∧ totals z ∈ poly g ∧ ∀ x ∈ poly g,
      ∑ i, curve (b i) (r i) (x i) ≤ ∑ i, curve (b i) (r i) (totals z i) := by
  obtain ⟨G, hG, eq⟩ := segment_rank hg (b := Function.uncurry b) (fun p => nn _ _)
  obtain ⟨z, corner, _, best⟩ := greedy_by_score hG (Function.uncurry r)
  have h : SegmentOpt g b r G z := ⟨hG, eq, corner, best⟩
  exact ⟨G, z, h, h.projects nn mono wide⟩

end
end Vohra.Polymatroid
