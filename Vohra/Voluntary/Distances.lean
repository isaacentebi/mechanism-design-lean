module

public import Vohra.Voluntary.Optimal

@[expose] public section

/-! Page 111. Every maximal price is certified by a walk starting at
a type with zero truthful utility. All report comparisons used by that
walk are equalities. -/

namespace Vohra.Checker
open IC Floyd Network
attribute [local instance] Network.complete
variable {n : ℕ} {U : Input n}

/-- For a finite rational value table with nonnegative final Floyd diagonal, each computed weight is the exact real shortest-path distance from the reported type to the true type. -/
theorem paths_distance (h : Regular (paths (arc U))) (j i : Fin n) :
    dist (arc (realTable U)) j i = ((paths (arc U) j i).weight : ℝ) := by
  obtain ⟨r,_,hr⟩ := valid_paths (arc U) j i
  rw [← real_arc] at hr
  have hn := (rochet _).mp ((regular_iff_implementable U).mp h)
  refine le_antisymm ((dist_le (hn.bdd (.cons .nil ())) r).trans_eq hr) ?_
  have hp : Potential (arc (realTable U)) (fun k => ((paths (arc U) j k).weight : ℝ)) := by
    intro s t _
    simpa [real_arc] using (Rat.cast_le (K := ℝ)).mpr (row_feasible (arc U) h j s t)
  have hz := le_antisymm (diagonal_le U j) (h j)
  apply le_dist ⟨r⟩
  intro p
  simpa only [hz,Rat.cast_zero,sub_zero] using hp.bound p

private theorem tight_moves {q : Fin n → ℝ} (h : Honest (realTable U) q)
    {j i : Fin n} (r : Route j i) (he : cost (arc (realTable U)) r = q i - q j) :
    ∀ m ∈ reports r, gain (realTable U) q m.1 m.2 = 0 := by
  induction r with
  | nil => simp [reports]
  | @cons a b r e ih =>
    rw [cost_cons] at he
    have old := (honest_iff.mp h).bound r
    have last := (honest_iff.mp h) e
    have eq : cost (arc (realTable U)) r = q a - q j := by linarith
    intro m hm
    rw [reports,List.mem_cons] at hm
    rcases hm with rfl|hm
    · dsimp [gain]
      unfold arc at he eq
      linarith
    exact ih eq m hm

/-- For a finite rational value table with nonnegative final Floyd diagonal and zero outside
option, each highest truthful charge equals a starting type’s assigned value plus the cost of a
shortest walk from it, with zero truthful payoff at the start and no gain in value minus charge
from any listed lie (page 111). -/
theorem highest_shortest (h : Regular (paths (arc U))) (i : Fin n) :
    ∃ j, highest U j = U j j ∧
      (highest U i : ℝ) = (U j j : ℝ) + dist (arc (realTable U)) j i ∧
      ∃ r : Route j i, reports r = (paths (arc U) j i).moves ∧
        cost (arc (realTable U)) r = dist (arc (realTable U)) j i ∧
        ∀ m ∈ reports r, gain U (highest U) m.1 m.2 = 0 := by
  obtain ⟨j,hj⟩ := highest_attained U i
  obtain ⟨r,hm,hr⟩ := valid_paths (arc U) j i
  rw [← real_arc] at hr
  have honest := real_honest (highest_honest U h)
  have diff := payment_difference honest j i
  have cap := (Rat.cast_le (K := ℝ)).mpr (sub_nonneg.mp (highest_ir U j))
  have price_eq : (highest U i : ℝ) = (U j j : ℝ) + (paths (arc U) j i).weight := by
    rw [hj,Rat.cast_add]
  have bind : (highest U j : ℝ) = U j j := by linarith
  refine ⟨j,Rat.cast_injective bind,by rw [paths_distance h]; exact price_eq,
    r,hm,by rw [paths_distance h]; exact hr,?_⟩
  intro m hmem
  have eq := tight_moves honest r (by linarith) m hmem
  apply Rat.cast_injective (α := ℝ)
  simpa [realTable,gain] using eq

end Vohra.Checker
