module

public import Vohra.Polymatroid.Concave

@[expose] public section

namespace Vohra.Polymatroid
open Finset
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {g : Finset E → ℝ} {u : E → ℝ → ℝ}

def totalUtility (u : E → ℝ → ℝ) (x : E → ℝ) := ∑ i, u i (x i)

omit [DecidableEq E] in
private theorem separable_concave (hc : ∀ i, ConcaveOn ℝ Set.univ (u i)) :
    ConcaveOn ℝ Set.univ (totalUtility u) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb one
  simp only [totalUtility, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ =>
    (hc i).2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb one

/-- For finitely many nonnegative quantities whose subset sums are bounded by a nondecreasing
submodular rank zero on the empty set, a feasible vector maximizes the sum of separate continuous
concave returns on the real line exactly when some prices make each quantity maximize return minus
cost over all real quantities and the vector’s total cost match the greedy maximum at those prices. -/
theorem separable_greedy_iff (h : IsRank g) (hc : ∀ i, ConcaveOn ℝ Set.univ (u i))
    (ct : ∀ i, Continuous (u i)) {x : E → ℝ} (hx : x ∈ poly g) :
    (∀ y ∈ poly g, totalUtility u y ≤ totalUtility u x) ↔
      ∃ (c z : E → ℝ), (∀ i t, u i t - c i * t ≤ u i (x i) - c i * x i) ∧
        z ∈ corners g ∧ (∀ y ∈ poly g, score c y ≤ score c z) ∧ score c z = score c x := by
  have cont : Continuous (totalUtility u) :=
    continuous_finsetSum _ fun i _ => (ct i).comp (continuous_apply i)
  rw [concave_greedy_iff h (separable_concave hc) cont hx]
  have rewrite (c y : E → ℝ) :
      totalUtility u y - score c y = ∑ i, (u i (y i) - c i * y i) :=
    (sum_sub_distrib _ _).symm
  constructor
  · rintro ⟨c, z, sup, rest⟩
    refine ⟨c, z, fun i t => ?_, rest⟩
    have test := sup (Function.update x i t)
    rw [rewrite, rewrite, ← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ (fun j => u j (x j) - c j * x j) (mem_univ i),
      Function.update_self] at test
    have same : ∑ j ∈ univ.erase i, (u j (Function.update x i t j) - c j * Function.update x i t j) =
        ∑ j ∈ univ.erase i, (u j (x j) - c j * x j) :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [same] at test
    exact le_of_add_le_add_right test
  · rintro ⟨c, z, sup, rest⟩
    refine ⟨c, z, fun y => ?_, rest⟩
    rw [rewrite, rewrite]
    exact sum_le_sum fun i _ => sup i _

end
end Vohra.Polymatroid
