module

public import Vohra.FlowRays.Extreme
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-! Page 32, footnote 2. In the unit-flow case the weights on the
extreme points sum to one because every path carries one unit
away from the source. -/

namespace Vohra.Network.Flow
open Finset Quiver
open scoped Pointwise
attribute [local instance] complete
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {E : V → V → Prop} {s t : V} {x : Flow V}

/-- On a finite directed network without capacity limits, the set of nonnegative real unit
flows on allowed arcs between fixed endpoints has finitely many extreme points, even when
the endpoints coincide. -/
theorem unitPoly_extreme_finite (E : V → V → Prop) (s t : V) :
    ((unitPoly E s t).extremePoints ℝ).Finite := by
  apply binary_finite.subset
  intro x hx
  by_cases h : s = t
  · subst t
    have hz : balance x = 0 := by ext; simp [hx.1.2.1,demand]
    have := extreme_no_circulation hx hz (fun _ _ h => h)
    simp [this]
  exact extreme_integral h hx

/-- Any nonnegative real unit flow on the allowed arcs of a finite directed network without
capacity limits is a finite nonnegative linear combination of extreme flows with the same
endpoints and unit flows around allowed simple directed cycles. -/
theorem unit_conic (hx : x ∈ unitPoly E s t) :
    x ∈ PointedCone.hull ℝ ((unitPoly E s t).extremePoints ℝ ∪ cycleVectors E) := by
  obtain ⟨l,hl,hp⟩ := decomposition_allowed hx.1 hx.2.2
  rw [hx.2.1] at hp
  rw [← hl,assemble]
  apply list_sum_mem
  intro y hy
  obtain ⟨⟨a,b,p,r,hr⟩,hq,rfl⟩ := List.mem_map.mp hy
  obtain ⟨h,he⟩ := hp _ hq
  apply PointedCone.smul_mem _ hr.le
  apply PointedCone.subset_hull
  change Piece (demand s t) p at h
  rcases h with ⟨hn,ha,hb⟩ | ⟨rfl,hl,hn⟩
  · obtain rfl := source_eq ha
    obtain rfl := sink_eq hb
    exact .inl (path_extreme p hn he)
  exact .inr ⟨a,p,hl,hn,he,rfl⟩

private theorem path_balance (c : Flow V → ℝ) (S : Finset (Flow V))
    (h : ∀ u ∈ S, u ∈ unitPoly E s t) :
    balance (∑ u ∈ S, c u • u) = (∑ u ∈ S, c u) • demand s t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert u S hu ih =>
    rw [sum_insert hu,sum_insert hu,balance_add,balance_smul,add_smul,
      (h u (mem_insert_self _ _)).2.1,ih (fun _ hv => h _ (mem_insert_of_mem hv))]

private theorem split_unit (hx : x ∈ unitPoly E s t) :
    ∃ y ∈ convexHull ℝ ((unitPoly E s t).extremePoints ℝ), ∃ z ∈ circulations E, y + z = x := by
  classical
  by_cases hst : s = t
  · subst t
    have hzero := path_extreme (E := E) (s := s) .nil (by simp) (by simp)
    rw [inc_nil] at hzero
    exact ⟨0,subset_convexHull ℝ _ hzero,x,⟨hx.1,by ext; simp [hx.2.1,demand],hx.2.2⟩,zero_add _⟩
  obtain ⟨c,hc,hpos,heq⟩ := PointedCone.mem_hull_set.mp (unit_conic hx)
  let A := (unitPoly E s t).extremePoints ℝ
  let S := c.support.filter (· ∈ A)
  let T := c.support.filter (· ∉ A)
  let y := ∑ u ∈ S, c u • u
  let z := ∑ u ∈ T, c u • u
  have split : y + z = x :=
    (sum_filter_add_sum_filter_not c.support (· ∈ A) (fun u => c u • u)).trans heq
  have hs (u) (hu : u ∈ S) : u ∈ A := (mem_filter.mp hu).2
  have hz : z ∈ circulations E := by
    apply Submodule.sum_mem
    intro u hu
    obtain ⟨hp,hn⟩ := mem_filter.mp hu
    exact PointedCone.smul_mem _ (hpos u)
      (cycleVectors_subset_circulations ((hc hp).resolve_left hn))
  have hy : balance y = demand s t := by
    rw [← hx.2.1,← split,balance_add,hz.2.1,add_zero]
  have hw : ∑ u ∈ S, c u = 1 := by
    have h := (path_balance c S fun u hu => (hs u hu).1).symm.trans hy
    simpa [demand,hst] using congrFun h s
  exact ⟨y,(convex_convexHull ℝ A).sum_mem (fun u _ => hpos u) hw
    (fun u hu => subset_convexHull ℝ A (hs u hu)),z,hz,split⟩

/-- For page 32, footnote 2, the nonnegative real unit flows between fixed endpoints on a
finite directed network without capacity limits are exactly convex combinations of extreme
unit flows plus finite sums of nonnegative amounts sent around allowed simple directed
cycles. -/
theorem unitPoly_resolution (E : V → V → Prop) (s t : V) :
    unitPoly E s t = convexHull ℝ ((unitPoly E s t).extremePoints ℝ) +
      (PointedCone.hull ℝ (cycleVectors E) : Set (Flow V)) := by
  rw [← circulations_hull]
  apply Set.Subset.antisymm
  · exact fun _ hx => split_unit hx
  rintro _ ⟨y,hy,z,hz,rfl⟩
  have h := convexHull_min extremePoints_subset (convex_unitPoly E s t) hy
  simpa using (feasible_ray_iff h).mpr hz 1 zero_le_one

/-- For page 32, footnote 2, if a finite directed network without capacity limits admits a
nonnegative real unit flow between fixed, possibly equal endpoints, the set of such flows
equals the convex hull of its extreme points plus all finite nonnegative combinations of
its extreme directions. -/
theorem unitPoly_minkowski (hne : (unitPoly E s t).Nonempty) :
    unitPoly E s t = convexHull ℝ ((unitPoly E s t).extremePoints ℝ) +
      (PointedCone.hull ℝ {d | ExtremeDirection (unitPoly E s t) d} : Set (Flow V)) := by
  rw [← recession_extreme_hull hne,(recession_finitely_generated hne).1]
  exact unitPoly_resolution E s t

end
end Vohra.Network.Flow
