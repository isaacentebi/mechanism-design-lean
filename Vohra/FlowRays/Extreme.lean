module

public import Vohra.FlowRays.Support

@[expose] public section

/-! Page 32, footnote 2. Extremality refers to the whole ray, including
its origin. A generator must be nonzero. -/

namespace Vohra.Network.Flow
open Quiver
attribute [local instance] complete
noncomputable section

variable {V : Type} {x d : Flow V}

private theorem own_ray (x : Flow V) : x ∈ ℝ ∙₊ x :=
  PointedCone.subset_hull (Set.mem_singleton x)

private theorem same_ray (x : Flow V) {a : ℝ} (ha : 0 < a) :
    (ℝ ∙₊ (a • x)) = ℝ ∙₊ x := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (PointedCone.smul_mem _ ha.le (own_ray x)))
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    ((PointedCone.smul_mem_iff _ ha).mp (own_ray _)))

/-- Regard two generators as giving the same extreme ray if their
nonnegative spans agree. -/
def extremeRays (P : Set (Flow V)) : Set (PointedCone ℝ (Flow V)) :=
  (fun d => ℝ ∙₊ d) '' {d | ExtremeDirection P d}

variable [Fintype V] [DecidableEq V] {E : V → V → Prop} {s t : V}

/-- On a finite directed network, sending one unit around any allowed simple directed
cycle, including a self-loop, generates an extreme ray of the cone of nonnegative real
circulations. -/
theorem cycle_ray (hx : x ∈ cycleVectors E) :
    IsExtreme ℝ (circulations E : Set (Flow V)) (ℝ ∙₊ x : Set (Flow V)) := by
  refine ⟨?_,?_⟩
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := PointedCone.mem_hull_singleton.mp hy
    exact PointedCone.smul_mem _ ha (cycleVectors_subset_circulations hx)
  rintro y hy z hz r hr ⟨a,b,ha,hb,_,h⟩
  obtain ⟨c,_,rfl⟩ := PointedCone.mem_hull_singleton.mp hr
  apply circulation_on_cycle hx hy.1 hy.2.1
  intro i j hij
  have eq : a * y i j + b * z i j = 0 := by
    have heq : a * y i j + b * z i j = c * x i j := congrFun (congrFun h i) j
    rwa [hij,mul_zero] at heq
  have hp := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (hy.1 i j))
    (mul_nonneg hb.le (hz.1 i j))).mp eq
  exact (mul_eq_zero.mp hp.1).resolve_left ha.ne'

/-- In a finite directed network, a vector generates an extreme ray of the cone of
nonnegative real circulations exactly when it sends a positive amount around one allowed
simple directed cycle and zero elsewhere. -/
theorem extreme_circulation_iff :
    (d ≠ 0 ∧ IsExtreme ℝ (circulations E : Set (Flow V)) (ℝ ∙₊ d : Set (Flow V))) ↔
      ∃ u ∈ cycleVectors E, ∃ a : ℝ, 0 < a ∧ d = a • u := by
  constructor
  · rintro ⟨hn,he⟩
    have hd : d ∈ circulations E := he.subset (own_ray d)
    obtain ⟨v,w,p,hp,hs⟩ := supported_piece hd.1 hn
    obtain ⟨r,hr,hpeel⟩ := peel hd.1 hp hs
    rw [hd.2.1] at hp
    rcases hp with ⟨_,h,_⟩ | ⟨rfl,hl,hsimple⟩
    · exact (lt_irrefl _ h).elim
    have he' := hs.allowed hd.2.2
    have hu : incidence p ∈ cycleVectors E := ⟨v,p,hl,hsimple,he',rfl⟩
    have h₁ : r • incidence p ∈ circulations E :=
      PointedCone.smul_mem _ hr.le (cycleVectors_subset_circulations hu)
    have h₂ : d - r • incidence p ∈ circulations E :=
      ⟨hpeel,by simp [balance_sub,balance_smul,hd.2.1],
        fun i j h => by simp [hd.2.2 i j h,he' i j h]⟩
    have half : (1/2 : ℝ) • d ∈ ℝ ∙₊ d :=
      PointedCone.smul_mem _ (by norm_num) (own_ray d)
    have mid : (1/2 : ℝ) • d ∈ openSegment ℝ (r • incidence p) (d - r • incidence p) :=
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by rw [← smul_add,add_sub_cancel]⟩
    obtain ⟨b,hb,h⟩ := PointedCone.mem_hull_singleton.mp
      (he.left_mem_of_mem_openSegment h₁ h₂ half mid)
    have hpos : 0 < b := hb.lt_of_ne (by
      intro hz
      rw [← hz,zero_smul] at h
      exact (smul_ne_zero hr.ne' (cycleVectors_nonzero hu)) h.symm)
    refine ⟨_,hu,b⁻¹ * r,mul_pos (inv_pos.mpr hpos) hr,?_⟩
    rw [← smul_smul,← h,inv_smul_smul₀ hpos.ne']
  rintro ⟨u,hu,a,ha,rfl⟩
  rw [same_ray u ha]
  exact ⟨smul_ne_zero ha.ne' (cycleVectors_nonzero hu),cycle_ray hu⟩

/-- For page 32, footnote 2, if a finite directed network without capacity limits admits a
nonnegative real unit flow between the given endpoints, its extreme directions send a
positive amount around one allowed simple directed cycle and zero elsewhere, and every such
direction is extreme. -/
theorem extreme_direction_iff_cycle (hne : (unitPoly E s t).Nonempty) :
    ExtremeDirection (unitPoly E s t) d ↔
      ∃ v, ∃ p : Route v v, 0 < p.length ∧ p.vertices.dropLast.Nodup ∧
        (∀ i j, ¬ E i j → incidence p i j = 0) ∧ ∃ a : ℝ, 0 < a ∧ d = a • incidence p := by
  rw [ExtremeDirection,recession_unitPoly hne,extreme_circulation_iff]
  constructor
  · rintro ⟨_,⟨v,p,hl,hn,he,rfl⟩,h⟩
    exact ⟨v,p,hl,hn,he,h⟩
  rintro ⟨v,p,hl,hn,he,h⟩
  exact ⟨_,⟨v,p,hl,hn,he,rfl⟩,h⟩

/-- If a finite directed network without capacity limits admits a nonnegative real unit
flow between the given endpoints, taking all nonnegative multiples of each distinct simple
directed cycle incidence table on allowed arcs gives a one-to-one correspondence with the
extreme rays of the unit flows. -/
theorem cycle_ray_bijection (hne : (unitPoly E s t).Nonempty) :
    Set.BijOn (fun u => ℝ ∙₊ u) (cycleVectors E) (extremeRays (unitPoly E s t)) := by
  refine ⟨?_,?_,?_⟩
  · intro u hu
    refine ⟨u,?_,rfl⟩
    change ExtremeDirection _ _
    rw [ExtremeDirection,recession_unitPoly hne]
    exact ⟨cycleVectors_nonzero hu,cycle_ray hu⟩
  · intro u hu v hv he
    change (ℝ ∙₊ u) = ℝ ∙₊ v at he
    have hm : u ∈ ℝ ∙₊ v := by rw [← he]; exact own_ray _
    obtain ⟨a,_,h⟩ := PointedCone.mem_hull_singleton.mp hm
    have hpos : ∃ i j, u i j ≠ 0 := by
      by_contra! hzero
      exact cycleVectors_nonzero hu (funext fun i => funext (hzero i))
    obtain ⟨i,j,hij⟩ := hpos
    have eq : a * v i j = 1 :=
      (congrFun (congrFun h i) j).trans ((cycleVectors_binary hu i j).resolve_left hij)
    rcases cycleVectors_binary hv i j with hzero | hone
    · simp [hzero] at eq
    rw [hone,mul_one] at eq
    rw [eq,one_smul] at h
    exact h.symm
  rintro _ ⟨d,h,rfl⟩
  change ExtremeDirection _ _ at h
  rw [ExtremeDirection,recession_unitPoly hne,extreme_circulation_iff] at h
  obtain ⟨u,hu,a,ha,rfl⟩ := h
  exact ⟨u,hu,(same_ray _ ha).symm⟩

/-- If a finite directed network without capacity limits admits a nonnegative real unit
flow between the given endpoints, the set of such flows has finitely many extreme rays. -/
theorem extremeRays_finite (hne : (unitPoly E s t).Nonempty) :
    (extremeRays (unitPoly E s t)).Finite :=
  ((cycleVectors_finite E).image _).subset (cycle_ray_bijection hne).surjOn

/-- If a finite directed network without capacity limits admits a nonnegative real unit
flow between the given endpoints, the recession cone of those flows consists exactly of
finite sums of nonnegative multiples of their extreme directions. -/
theorem recession_extreme_hull (hne : (unitPoly E s t).Nonempty) :
    recession (unitPoly E s t) = PointedCone.hull ℝ {d | ExtremeDirection (unitPoly E s t) d} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [(recession_finitely_generated hne).1]
    apply Submodule.span_le.mpr
    intro u hu
    apply PointedCone.subset_hull
    change ExtremeDirection _ _
    rw [ExtremeDirection,recession_unitPoly hne]
    exact ⟨cycleVectors_nonzero hu,cycle_ray hu⟩
  intro u hu
  exact hu.2.subset (own_ray u)

/-- If a finite directed network without capacity limits admits a nonnegative real unit
flow between the given endpoints, sending one unit around a given self-loop and zero
elsewhere generates an extreme ray of those flows exactly when the loop is allowed. -/
theorem loop_extreme_iff (hne : (unitPoly E s t).Nonempty) (v : V) :
    ExtremeDirection (unitPoly E s t) (pulse v v) ↔ E v v := by
  constructor
  · intro h
    have hd : pulse v v ∈ recession (unitPoly E s t) := h.2.subset (own_ray _)
    rw [recession_unitPoly hne] at hd
    by_contra hn
    simpa [pulse] using hd.2.2 v v hn
  intro h
  refine (extreme_direction_iff_cycle hne).mpr ⟨v,.cons .nil (),by simp,by simp,?_,1,
    zero_lt_one,by simp⟩
  intro i j he
  have hn : ¬ (i = v ∧ j = v) := by rintro ⟨rfl,rfl⟩; exact he h
  simp [pulse,hn]

end
end Vohra.Network.Flow
