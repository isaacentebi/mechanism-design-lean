module

public import Vohra.IC.Chords

@[expose] public section

namespace Vohra.IC.Geometry
open Network Quiver
attribute [local instance] Network.complete
noncomputable section
variable {E A : Type} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {v : E → A → ℝ} {g : E → A}

/-- A walk charged for both directions of each edge costs exactly the same
as walking to the destination and returning over the same edges. -/
def both (U : Table S ℝ) (i j : S) := arc U i j + arc U j i

/-- On a convex type set with values affine in type for each fixed outcome, bisecting every step
of a route out and back halves the combined loss at each round, for any allocation rule. -/
theorem halving (hS : Convex ℝ S) (hv : AffineValues S v) (g : E → A) (a b : S) (n : ℕ) :
    ∃ p : Route a b, 2^n * cost (both (restricted S v g)) p = both (restricted S v g) a b := by
  induction n generalizing a b with
  | zero => exact ⟨.cons .nil (), by simp⟩
  | succ n ih =>
    let m : S := ⟨line a.val b.val (1/2), line_mem hS a.property b.property (by norm_num)⟩
    obtain ⟨p, hp⟩ := ih a m
    obtain ⟨q, hq⟩ := ih m b
    refine ⟨p.comp q, ?_⟩
    have e (z : A) : v m z = (1-1/2) * v a z + 1/2 * v b z :=
      hv.along a.property b.property (by norm_num) z
    rw [cost_comp, pow_succ]
    have k : 2 * (both (restricted S v g) a m + both (restricted S v g) m b) =
        both (restricted S v g) a b := by
      simp only [both, arc, restricted, e]
      ring
    rw [← k, ← hp, ← hq]
    ring

/-- For any rule on a convex set of types in a real vector space with affine private values,
including expected values for lotteries, any two types admit a finite walk out and back along the
same steps whose total gross loss falls below any given positive bound (4.2.6 and 4.2.9). -/
theorem cheap_round_trip (hS : Convex ℝ S) (hv : AffineValues S v) (g : E → A) (a b : S)
    {ε : ℝ} (pos : 0 < ε) : ∃ p : Route a b, cost (both (restricted S v g)) p < ε := by
  obtain ⟨n, large⟩ := pow_unbounded_of_one_lt
    (both (restricted S v g) a b / ε) (by norm_num : (1:ℝ) < 2)
  obtain ⟨p, eq⟩ := halving hS hv g a b n
  exact ⟨p, (mul_lt_mul_iff_right₀ (pow_pos (by norm_num : (0:ℝ) < 2) n)).mp
    (eq.trans_lt ((div_lt_iff₀ pos).mp large))⟩

end
end Vohra.IC.Geometry
