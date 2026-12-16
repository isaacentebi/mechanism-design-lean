module

public import Vohra.IC.Polygon

@[expose] public section

namespace Vohra.IC.Geometry
open Set
noncomputable section

variable {E A : Type} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {v : E → A → ℝ} {g : E → A}

/-- Splitting a type-graph arc at any intermediate type on its segment
cannot increase its length. -/
def Decomposes (S : Set E) (v : E → A → ℝ) (g : E → A) :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ m ∈ segment ℝ s t,
    arc (table v g) s m + arc (table v g) m t ≤ arc (table v g) s t

/-- For private values affine on a convex set of types in a real vector space, if no two types
gain in total by swapping outcomes, splitting a report-to-truth step at any point on its segment
never increases the total gross loss. -/
theorem Pairwise.decomposes (h : Pairwise S v g) (hS : Convex ℝ S) (hv : AffineValues S v) :
    Decomposes S v g := by
  intro s hs t ht m hm
  rw [segment_eq_image] at hm
  obtain ⟨r, hr, e⟩ := hm
  change line s t r = m at e
  have hm' : m ∈ S := e ▸ line_mem hS hs ht hr
  rcases hr.1.eq_or_lt with k | k
  · subst r
    rw [line_zero] at e
    subst m
    simp [arc]
  have val (a : A) : v m a = (1 - r) * v s a + r * v t a :=
    (congrArg (fun z => v z a) e).symm.trans (hv.along hs ht hr a)
  have pair := h s hs m hm'
  have gap : v s (g m) - v s (g s) ≤ v t (g m) - v t (g s) := by
    apply (mul_le_mul_iff_right₀ k).mp
    linarith [val (g m), val (g s)]
  simp only [arc, table]
  linarith [val (g m), val (g s), mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr hr.2)]

theorem line_between {a b c : ℝ} (s t : E) (ab : a ≤ b) (bc : b ≤ c) :
    line s t b ∈ segment ℝ (line s t a) (line s t c) := by
  have mid : b ∈ segment ℝ a c := by rw [segment_eq_Icc (ab.trans bc)]; exact ⟨ab, bc⟩
  obtain ⟨x, y, hx, hy, e, eq⟩ := mid
  simp only [smul_eq_mul] at eq
  refine ⟨x, y, hx, hy, e, ?_⟩
  simp only [line, smul_add, smul_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul, eq]
  have f : x * (1-a) + y * (1-c) = 1 - b := by linarith
  rw [f]

end
end Vohra.IC.Geometry
