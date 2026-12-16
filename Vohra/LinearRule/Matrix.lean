module

public import Vohra.LinearRule.Bilinear
public import Vohra.IC.Subgradient
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-! Page 70. The domain can be lower-dimensional even if the matrix represents a
linear allocation on the whole ambient space. -/

namespace Vohra.LinearRule
open IC IC.Geometry Matrix
noncomputable section

variable {K : Type} [Fintype K] {S : Set (K → ℝ)} {M : Matrix K K ℝ}

private theorem gross_matrix [DecidableEq K] (M : Matrix K K ℝ) :
    gross M.toBilin' = fun t r => dot t (M *ᵥ r) :=
  funext fun _ => funext fun _ => Matrix.toBilin'_apply' _ _ _

/-- For a linear allocation on a convex set of finite-dimensional private values with
dot-product utility before payment, no pair gains in total from swapping assignments exactly
when the matrix's quadratic form is nonnegative on the span of type differences. -/
theorem matrix_pairwise_iff (hS : Convex ℝ S) :
    Pairwise S dot (fun r => M *ᵥ r) ↔
      ∀ x ∈ vectorSpan ℝ S, 0 ≤ x ⬝ᵥ M *ᵥ x := by
  classical
  simpa only [gross_matrix, Matrix.toBilin'_apply'] using!
    pairwise_iff (B := M.toBilin') hS

/-- For a linear allocation on a convex set of finite-dimensional private values, real
charges can make truth maximize the dot product of value and assignment minus the charge
exactly when the matrix defines a symmetric positive semidefinite form on the span of
type differences. -/
theorem matrix_iff (hS : Convex ℝ S) :
    Implementable (restricted S dot (fun r => M *ᵥ r)) ↔
      (∀ x ∈ vectorSpan ℝ S, ∀ y ∈ vectorSpan ℝ S, x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x) ∧
      (∀ x ∈ vectorSpan ℝ S, 0 ≤ x ⬝ᵥ M *ᵥ x) := by
  classical
  simpa only [gross_matrix, Matrix.toBilin'_apply'] using!
    bilinear_iff (B := M.toBilin') hS

/-- For an implementable linear allocation on a convex set of finite-dimensional private
values with dot-product utility before payment, a real charge schedule makes truth optimal
exactly when its differences from any fixed reference type follow this quadratic formula. -/
theorem matrix_prices (hS : Convex ℝ S) {o : K → ℝ} (ho : o ∈ S)
    (hi : Implementable (restricted S dot (fun r => M *ᵥ r))) (p : (K → ℝ) → ℝ) :
    Obeys S dot (fun r => M *ᵥ r) p ↔
      ∀ t ∈ S, p t - p o =
        (t ⬝ᵥ M *ᵥ t - t ⬝ᵥ M *ᵥ o + o ⬝ᵥ M *ᵥ t - o ⬝ᵥ M *ᵥ o) / 2 := by
  classical
  have eq := gross_matrix M
  have imp : Implementable (restricted S (gross M.toBilin') id) := by
    rw [eq]
    exact hi
  obtain ⟨hsymm, hpos⟩ := (bilinear_iff hS).mp imp
  constructor
  · intro hp t ht
    have h : Obeys S (gross M.toBilin') id p := by
      rw [eq]
      exact hp
    simpa only [price, Matrix.toBilin'_apply'] using price_difference hS h ho ht
  · intro h t ht r hr
    have k := price_obeys hsymm hpos ho t ht r hr
    simp only [eq, id_eq, dot, price, Matrix.toBilin'_apply'] at k
    unfold dot
    linarith only [k, h t ht, h r hr]

/-- Every square real matrix and its symmetric part have the same quadratic form. -/
theorem symmetric_part (M : Matrix K K ℝ) (x : K → ℝ) :
    x ⬝ᵥ ((1/2 : ℝ) • (M + Mᵀ)) *ᵥ x = x ⬝ᵥ M *ᵥ x := by
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
    dotProduct_transpose_mulVec, smul_eq_mul]
  ring

/-- When differences of private values in a convex finite-dimensional domain span the whole
space and gross utility is the dot product, a linear allocation passes every pair test
exactly when the symmetric part of its matrix is positive semidefinite. -/
theorem full_pairwise_iff (hS : Convex ℝ S) (hfull : vectorSpan ℝ S = ⊤) :
    Pairwise S dot (fun r => M *ᵥ r) ↔ ((1/2 : ℝ) • (M + Mᵀ)).PosSemidef := by
  have hs : ((1/2 : ℝ) • (M + Mᵀ)).IsSymm := by
    simp [IsSymm, add_comm]
  rw [matrix_pairwise_iff hS, hfull, posSemidef_iff_dotProduct_mulVec,
    isHermitian_iff_isSymm]
  simp only [hs, true_and, star_trivial, symmetric_part, Submodule.mem_top, forall_const]

/-- When differences of private values in a convex finite-dimensional domain span the whole
space, real charges can make truth maximize the dot product of value and linear assignment
minus payment exactly when the matrix is symmetric positive semidefinite. -/
theorem full_iff (hS : Convex ℝ S) (hfull : vectorSpan ℝ S = ⊤) :
    Implementable (restricted S dot (fun r => M *ᵥ r)) ↔ M.PosSemidef := by
  classical
  rw [matrix_iff hS, hfull, posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm,
    ← Matrix.isSymm_toBilin'_iff_isSymm, LinearMap.BilinForm.isSymm_def]
  simp [Matrix.toBilin'_apply']

end
end Vohra.LinearRule
