module

public import Vohra.Polymatroid.Caps

@[expose] public section

namespace Vohra.Polymatroid
open Finset
noncomputable section

variable {E J : Type} [DecidableEq E] [DecidableEq J] {g : Finset E → ℝ}

/-- Replace each coordinate by a collection of segments sharing its original rank limits. -/
def duplicate (g : Finset E → ℝ) (s : Finset (E × J)) := g (s.image Prod.fst)

/-- If a rank function is normalized, monotone and has diminishing returns, assigning each set of
copies the rank of the distinct original coordinates it represents preserves these properties. -/
theorem duplicate_rank (h : IsRank g) : IsRank (duplicate (J := J) g) := by
  refine ⟨by simp [duplicate, h.empty], fun _ _ st => h.mono (image_mono Prod.fst st), ?_⟩
  intro s t st p _
  unfold duplicate
  rw [image_insert, image_insert]
  by_cases mem : p.1 ∈ t.image Prod.fst
  · rw [insert_eq_of_mem mem, sub_self]
    exact sub_nonneg.mpr (h.mono (subset_insert _ _))
  exact h.diminishing (image_mono Prod.fst st) mem

variable [Fintype J]

def totals (y : E × J → ℝ) (i : E) := ∑ j, y (i, j)

omit [DecidableEq J] in
/-- With a rank function and finitely many copies per coordinate, the duplicated constraints hold
exactly when all copy amounts are nonnegative and their totals by coordinate satisfy the original
constraints. -/
theorem duplicate_iff (h : IsRank g) (y : E × J → ℝ) :
    y ∈ poly (duplicate g) ↔ (∀ p, 0 ≤ y p) ∧ totals y ∈ poly g := by
  constructor
  · intro hy
    refine ⟨hy.1, fun _ => sum_nonneg fun _ _ => hy.1 _, fun s => ?_⟩
    have sub : (s ×ˢ (univ : Finset J)).image Prod.fst ⊆ s := by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      exact (mem_product.mp hp).1
    have bound := (hy.2 _).trans (h.mono sub)
    rw [sum_product] at bound
    exact bound
  · rintro ⟨nn, hy⟩
    refine ⟨nn, fun s => ?_⟩
    have sub : s ⊆ s.image Prod.fst ×ˢ (univ : Finset J) :=
      fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp, mem_univ _⟩
    apply (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => nn p)).trans
    rw [sum_product]
    exact hy.2 _

/-- Subdividing coordinates of a finite polymatroid into any finite collection of segments with
nonnegative widths gives a new polymatroid on the segments. -/
theorem segment_rank [Fintype E] (h : IsRank g) {b : E × J → ℝ} (nn : ∀ p, 0 ≤ b p) :
    ∃ G, IsRank G ∧ ∀ y, y ∈ poly G ↔
      (∀ p, 0 ≤ y p) ∧ totals y ∈ poly g ∧ ∀ p, y p ≤ b p := by
  obtain ⟨G, hG, eq⟩ := bounded_rank (duplicate_rank h) nn
  exact ⟨G, hG, fun y => by rw [eq, duplicate_iff h, and_assoc]⟩

end
end Vohra.Polymatroid
