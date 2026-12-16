module

public import Vohra.FlowRays.Resolution

@[expose] public section

/-! Page 32, footnote 2. A polyhedron containing a line needs an
additional qualification. Nonnegativity excludes lines in the
shortest-path polyhedron. -/

namespace Vohra.Network.Flow
open scoped Pointwise
noncomputable section

/-- If a finite directed network without capacity limits admits a nonnegative real unit
flow between the given endpoints, no nonzero direction and its opposite both preserve every
such flow at every nonnegative scale. -/
theorem recession_salient {V : Type} [Fintype V] [DecidableEq V] {E : V → V → Prop}
    {s t : V} (hne : (unitPoly E s t).Nonempty) :
    (recession (unitPoly E s t) : ConvexCone ℝ (Flow V)).Salient := by
  rw [recession_unitPoly hne]
  intro d hd hn hneg
  apply hn
  funext i j
  exact le_antisymm (neg_nonneg.mp (show 0 ≤ -d i j from hneg.1 i j)) (hd.1 i j)

/-- With one vertex and one loop, the balance equation alone allows every signed real flow
and hence a whole line with no extreme points, so the representation by extreme points and
extreme rays fails (page 32, footnote 2). -/
theorem signed_line_counterexample :
    let P : Set (Flow Unit) := {x | balance x = 0}
    P = Set.univ ∧ P.Nonempty ∧ P.extremePoints ℝ = ∅ ∧
      ¬ (recession P : ConvexCone ℝ (Flow Unit)).Salient ∧
      P ≠ convexHull ℝ (P.extremePoints ℝ) +
        (PointedCone.hull ℝ {d | ExtremeDirection P d} : Set (Flow Unit)) := by
  intro P
  have all (x : Flow Unit) : x ∈ P := by
    change balance x = 0
    funext i
    cases i
    simp [balance]
  have any (d : Flow Unit) : d ∈ recession P := fun _ _ _ _ => all _
  let u := pulse () ()
  have hn : u ≠ 0 := by
    intro h
    simpa [u,pulse] using congrFun (congrFun h ()) ()
  have he : P.extremePoints ℝ = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have mid : x ∈ openSegment ℝ (x + u) (x - u) := by
      refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      rw [smul_add,smul_sub,add_add_sub_cancel,← add_smul]
      norm_num
    exact hn (add_left_cancel ((hx.2 (all _) (all _) mid).trans (add_zero _).symm))
  refine ⟨Set.eq_univ_of_forall all,⟨0,all 0⟩,he,fun hs => hs u (any _) hn (any _),?_⟩
  rw [he,convexHull_empty]
  intro h
  have hm := all 0
  rw [h] at hm
  obtain ⟨x,hx,_⟩ := hm
  exact hx

end
end Vohra.Network.Flow
