module

public import Vohra.DomainChecks.Lotteries
public import Vohra.Boundary.Planes

@[expose] public section

/-! Theorem 4.2.12 with a lottery-valued allocation on the full cube. -/

namespace Vohra.DomainChecks.Cube
open IC IC.Geometry Set Module Vohra.Boundary
noncomputable section

def draw (t : E) := corner (give t)

/-- Every draw in the five-outcome example is a valid probability distribution. -/
theorem is_lottery (t : E) : IsLottery (draw t) := certain (give t)

/-- The counterexample on the cube has the same incentive constraints when
each deterministic assignment is viewed as a lottery. -/
theorem identical (D : Set E) :
    restricted D (expected value) draw = restricted D value give := same_table D value give

/-- For a risk-neutral quasilinear buyer on [0,1]⁵, if the first four unit reports receive distinct
outcomes and the rest a fifth, all with certainty, and each special type values its own outcome at 2
and the next cyclically at 3 with all other values zero, every lottery has convex expected value and
every subset of affine dimension at most two admits truthful prices, yet no real prices work
globally (Theorem 4.2.12). -/
theorem cube_lotteries :
    Convex ℝ cube ∧ finrank ℝ (vectorSpan ℝ cube) = 5 ∧
    (∀ p, IsLottery p → ConvexOn ℝ cube (fun x => expected value x p)) ∧
    (∀ t, IsLottery (draw t)) ∧ (∀ i, ∃ t ∈ cube, draw t = corner i) ∧
    (∀ D ⊆ cube, finrank ℝ (vectorSpan ℝ D) ≤ 2 →
      Implementable (restricted D (expected value) draw)) ∧
    ¬ Implementable (restricted cube (expected value) draw) := by
  refine ⟨Boundary.convex, (cube_dimension A).trans (Fintype.card_fin 5),
    fun _ hp => expected_convex Boundary.convex value_convex hp,is_lottery,?_,?_,?_⟩
  · intro i
    exact ⟨corner i, cube_corner i, by simp [draw]⟩
  · intro D _ hd
    rw [identical]
    exact every_plane _ hd
  · rw [identical]
    exact no_prices

end
end Vohra.DomainChecks.Cube
