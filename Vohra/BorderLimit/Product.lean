module

public import Vohra.BorderLimit.Projection

@[expose] public section

/-! The projection construction for different independent bidders. -/

namespace Vohra.BorderLimit
open MeasureTheory Set
open Vohra.Continuous (Law)
noncomputable section

variable {I : Type} [Fintype I] (F : I → Law 0 1) (hf : ∀ i, (F i).Positive) (n : ℕ)

def compressAll : Space F →L[ℝ] (I → Bin n → ℝ) :=
  ContinuousLinearMap.pi fun i => (compress (F i) n).comp (ContinuousLinearMap.proj i)

def stepAll : (I → Bin n → ℝ) →L[ℝ] Space F :=
  ContinuousLinearMap.pi fun i => (step (F i) n).comp (ContinuousLinearMap.proj i)

def projectAll : Space F →L[ℝ] Space F := (stepAll F n).comp (compressAll F n)

/-- For finite independent bidders with unit-interval densities positive almost everywhere, their monotone finite Border polytope is a continuous linear image of the continuous L¹ region. -/
theorem compress_full : compressAll F n '' full F = grid F hf n := by
  rw [full,image_image,← grid_image F hf n]
  exact image_congr fun _ h => funext fun i => compress_rep (F i) n ((h.1 i).integrable (F i))

/-- For finite independent bidders with unit-interval densities positive almost everywhere, simultaneous projection onto the bins maps the monotone L¹ region onto the embedded grid polytope. -/
theorem project_full : projectAll F n '' full F = fullGrid F hf n := by
  change _ = stepAll F n '' grid F hf n
  rw [← compress_full F hf n,image_image]
  rfl

/-- For finite independent bidders with unit-interval densities positive almost everywhere, the finite monotone Border polytope is compact and convex both in coordinates and in the product of their L¹ spaces. -/
theorem grid_compact_convex :
    IsCompact (grid F hf n) ∧ Convex ℝ (grid F hf n) ∧
    IsCompact (fullGrid F hf n) ∧ Convex ℝ (fullGrid F hf n) := by
  rw [← compress_full F hf n,← project_full F hf n]
  exact ⟨(full_compact F).image (compressAll F n).continuous,
    (full_convex F).linear_image (compressAll F n).toLinearMap,
    (full_compact F).image (projectAll F n).continuous,
    (full_convex F).linear_image (projectAll F n).toLinearMap⟩

end
end Vohra.BorderLimit
