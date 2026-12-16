module

public import Vohra.IC.LinePrices

@[expose] public section

namespace Vohra.IC.Geometry
open Set Network Quiver
attribute [local instance] Network.complete
noncomputable section

variable {E A : Type} [AddCommGroup E] [Module ℝ E] {S D : Set E}
    {v : E → A → ℝ} {g : E → A}

def CollinearTypes (D : Set E) :=
  ∃ (o d : E) (r : D → ℝ), ∀ x : D, x.val = o + r x • d

/-- If every segment joining two private types in a real vector space admits its own real charges
making honesty maximize value minus charge, so does every subset of those types lying on one line,
even if unbounded. -/
theorem OnSegments.lines (h : OnSegments S v g) (sub : D ⊆ S)
    (col : CollinearTypes D) : Implementable (restricted D v g) := by
  classical
  obtain ⟨o, d, r, e⟩ := col
  apply (rochet _).mpr
  intro i p
  let F := p.vertices.toFinset
  have ne : F.Nonempty := ⟨i, List.mem_toFinset.mpr p.start_mem_vertices⟩
  obtain ⟨a, _, lo⟩ := Finset.exists_min_image F r ne
  obtain ⟨b, _, hi⟩ := Finset.exists_max_image F r ne
  have within (z : D) (hz : z ∈ p.vertices) : z.val ∈ segment ℝ a.val b.val := by
    have hz' : z ∈ F := List.mem_toFinset.mpr hz
    have h₁ := lo z hz'
    have h₂ := hi z hz'
    have k : r z ∈ segment ℝ (r a) (r b) := by
      rw [segment_eq_Icc (h₁.trans h₂)]
      exact ⟨h₁, h₂⟩
    obtain ⟨x, y, hx, hy, sum, eq⟩ := k
    simp only [smul_eq_mul] at eq
    refine ⟨x, y, hx, hy, sum, ?_⟩
    rw [e a, e b, e z, smul_add, smul_add, add_add_add_comm,
        ← add_smul, sum, one_smul, smul_smul, smul_smul, ← add_smul, eq]
  obtain ⟨price, hp⟩ := implements_iff.mp (h a (sub a.property) b (sub b.property))
  have k := local_bound (U := restricted D v g) (p := fun z => price z.val) p
    (fun s hs t ht => hp _ (within s hs) _ (within t ht))
  simpa using k

end
end Vohra.IC.Geometry
