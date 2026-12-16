module

public import Vohra.IC.Chords
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

/-! Chapter 4. A lottery over a finite set of outcomes has nonnegative
coordinates summing to one. Its value is the corresponding weighted sum. -/

namespace Vohra.DomainChecks
open IC IC.Geometry Set Module
noncomputable section

variable {A E : Type} [Fintype A]

def IsLottery (p : A → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def expected (v : E → A → ℝ) (t : E) (p : A → ℝ) := ∑ i, p i * v t i

/-- On a convex domain, expected value is convex in type for every fixed
finite lottery if the pure-outcome values are convex in type. -/
theorem expected_convex [AddCommGroup E] [Module ℝ E] {S : Set E} {v : E → A → ℝ}
    (hS : Convex ℝ S) (hv : ∀ i, ConvexOn ℝ S (fun t => v t i))
    {p : A → ℝ} (hp : IsLottery p) : ConvexOn ℝ S (fun t => expected v t p) := by
  refine ⟨hS, ?_⟩
  intro s hs t ht a b ha hb e
  simp only [expected, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : v (a • s + b • t) i ≤ a * v s i + b * v t i := (hv i).2 hs ht ha hb e
  exact (mul_le_mul_of_nonneg_left h (hp.1 i)).trans_eq (by ring)

variable [DecidableEq A]

/-- Awarding a pure outcome with probability one defines a lottery. -/
theorem certain (i : A) : IsLottery (Pi.single i (1 : ℝ)) := by
  constructor
  · intro j
    by_cases h : j = i <;> simp [h]
  · simp [Pi.single_apply]

/-- Replacing each report's deterministic award by its point mass preserves
every true-type and report payoff in the restricted table. -/
theorem same_table (D : Set E) (v : E → A → ℝ) (g : E → A) :
    restricted D (expected v) (fun t => Pi.single (g t) 1) = restricted D v g := by
  funext t r
  simp [restricted, expected, Pi.single_apply]

/-- A unit cube with one coordinate per pure outcome has affine dimension
equal to the number of pure outcomes. -/
theorem cube_dimension (A : Type) [Fintype A] :
    finrank ℝ (vectorSpan ℝ (Icc (0 : A → ℝ) 1)) = Fintype.card A := by
  classical
  have span : vectorSpan ℝ (Icc (0 : A → ℝ) 1) = ⊤ := by
    rw [eq_top_iff,← (Pi.basisFun ℝ A).span_eq,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    have hi : Pi.single i (1 : ℝ) ∈ Icc (0 : A → ℝ) 1 := by
      constructor <;> intro j <;> by_cases k : j = i <;> simp [k]
    have hz : (0 : A → ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
    simpa [Pi.basisFun_apply] using vsub_mem_vectorSpan ℝ hi hz
  rw [span]
  simp

end
end Vohra.DomainChecks
