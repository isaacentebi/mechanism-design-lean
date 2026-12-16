module

public import Vohra.FlowRays.Cycles

@[expose] public section

/-! Cutting the return arc of a simple cycle leaves a simple path.
At a vertex of the flow polyhedron a perturbation supported on the
positive arcs cannot be a nonzero signed circulation. -/

namespace Vohra.Network.Flow
open Quiver
attribute [local instance] complete
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {E : V → V → Prop} {s t : V} {x d : Flow V}

/-- If a nonnegative real unit flow is extreme among such flows on a finite directed
network without capacity limits, any signed real circulation using only arcs where that
flow is positive must be zero. -/
theorem extreme_no_circulation (he : x ∈ (unitPoly E s t).extremePoints ℝ)
    (hb : balance d = 0) (hs : ∀ i j, x i j = 0 → d i j = 0) : d = 0 := by
  obtain ⟨hx,hbal,hE⟩ := he.1
  obtain ⟨k,hk⟩ := (Set.finite_range (fun e : V × V => |d e.1 e.2| / x e.1 e.2)).bddAbove
  let c := max k 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have bound (i j) : |c⁻¹ * d i j| ≤ x i j := by
    rcases (show 0 ≤ x i j from hx i j).eq_or_lt with hz | hp
    · simp [hs i j hz.symm,← hz]
    rw [abs_mul,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc]
    exact (div_le_iff₀ hp).mp ((hk ⟨(i,j),rfl⟩).trans (le_max_left _ _))
  have plus : x + c⁻¹ • d ∈ unitPoly E s t := by
    refine ⟨?_,by simp [balance_add,balance_smul,hb,hbal],
      fun i j h => by simp [hE i j h,hs i j (hE i j h)]⟩
    intro i j
    change 0 ≤ x i j + c⁻¹ * d i j
    linarith [(abs_le.mp (bound i j)).1]
  have minus : x - c⁻¹ • d ∈ unitPoly E s t :=
    ⟨fun i j => sub_nonneg.mpr (abs_le.mp (bound i j)).2,
      by simp [balance_sub,balance_smul,hb,hbal],
      fun i j h => by simp [hE i j h,hs i j (hE i j h)]⟩
  have mid : x ∈ openSegment ℝ (x + c⁻¹ • d) (x - c⁻¹ • d) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    rw [smul_add,smul_sub,add_add_sub_cancel,← add_smul]
    norm_num
  have hz : c⁻¹ • d = 0 := add_left_cancel ((he.2 plus minus mid).trans (add_zero x).symm)
  exact (smul_eq_zero.mp hz).resolve_left (inv_pos.mpr hc).ne'

/-- On a finite directed network, a nonnegative real circulation confined to one allowed
simple directed cycle carries the same amount on every arc of that cycle, even for a
self-loop. -/
theorem circulation_on_cycle (hx : x ∈ cycleVectors E) (hd : 0 ≤ d)
    (hb : balance d = 0) (hs : ∀ i j, x i j = 0 → d i j = 0) :
    d ∈ ℝ ∙₊ x := by
  obtain ⟨v,p,hl,hn,_,rfl⟩ := hx
  cases p with
  | nil => simp at hl
  | @cons a _ p e =>
    have hp : p.vertices.Nodup := by simpa using hn
    have hc : incidence (p.cons e) a v = 1 := by
      rw [← indicator_eq_incidence _ hn]
      exact ite_eq_left (last_pos p e)
    refine PointedCone.mem_hull_singleton.mpr ⟨d a v,hd a v,?_⟩
    apply sub_eq_zero.mp
    apply extreme_no_circulation (path_extreme (E := fun _ _ => True) p hp (by simp))
      (by rw [balance_sub,balance_smul,balance_cycle,hb,smul_zero,sub_self])
    intro i j hij
    by_cases h : i = a ∧ j = v
    · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h.1,h.2,hc,mul_one,sub_self]
    have hz : incidence (p.cons e) i j = 0 := by simp [hij,pulse,h]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hs i j hz,hz,mul_zero,sub_self]

end
end Vohra.Network.Flow
