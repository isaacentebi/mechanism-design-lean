module

public import Vohra.DomainChecks.Lotteries
public import Vohra.Simplex

@[expose] public section

/-! Theorem 4.2.13. Example 11 uses probability vectors as reports and
assigns each report as a lottery. We check the affine dimension and use
the book's line test on arbitrary subsets, including full line sections. -/

namespace Vohra.DomainChecks.Simplex
open IC IC.Geometry Set Module Vohra.Examples.Simplex
noncomputable section

/-- The probability vectors over the three pure outcomes are exactly the
type domain in Example 11, so the identity rule is a valid lottery rule. -/
theorem lottery_iff (p : Vec) : p ∈ domain ↔ IsLottery p := by
  simp [domain,IsLottery,Fin.sum_univ_succ,add_assoc]

/-- The type simplex has affine dimension two inside the three-dimensional
space indexed by the pure outcomes. -/
theorem dimension : finrank ℝ (vectorSpan ℝ domain) = 2 := by
  have basis : vertex = fun i => Pi.single i (1 : ℝ) := by
    funext i j
    simp [vertex,Pi.single_apply,eq_comm]
  have hi : AffineIndependent ℝ vertex := by
    rw [basis]
    exact (Pi.linearIndependent_single_one (Fin 3) ℝ).affineIndependent
  have span : vectorSpan ℝ domain = vectorSpan ℝ (range vertex) := by
    refine le_antisymm ?_ (vectorSpan_mono ℝ (range_subset_iff.mpr mem))
    rw [vectorSpan_eq_span_vsub_set_right ℝ (mem 2),Submodule.span_le]
    rintro _ ⟨t,ht,rfl⟩
    let V := vectorSpan ℝ (range vertex)
    have h (i : Fin 3) : vertex i - vertex 2 ∈ V :=
      vsub_mem_vectorSpan ℝ (mem_range_self i) (mem_range_self 2)
    have he : t -ᵥ vertex 2 = t 0 • (vertex 0 - vertex 2) + t 1 • (vertex 1 - vertex 2) := by
      funext i
      fin_cases i <;> norm_num [vertex]
      linarith [ht.2]
    change t -ᵥ vertex 2 ∈ V
    rw [he]
    exact V.add_mem (V.smul_mem _ (h 0)) (V.smul_mem _ (h 1))
  rw [span]
  have h := hi.finrank_vectorSpan_add_one
  rw [Fintype.card_fin] at h
  omega

/-- Every subset of this simplex of affine dimension at most one fits the
line parameterization used by the incentive theorem. -/
theorem line_types (D : Set Vec) (hd : finrank ℝ (vectorSpan ℝ D) ≤ 1) :
    CollinearTypes D := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨o,ho⟩
  · exact ⟨0,0,fun _ => 0,fun i => (notMem_empty _ i.property).elim⟩
  obtain ⟨d,h⟩ := (collinear_iff_of_mem ho).mp (collinear_iff_finrank_le_one.mpr hd)
  choose r hr using (fun i : D => h i i.property)
  exact ⟨o,d,r,fun i => by simpa [add_comm] using hr i⟩

end
end Vohra.DomainChecks.Simplex
