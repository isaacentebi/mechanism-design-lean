module

public import Vohra.FlowChecks.Extreme
public import Mathlib.Geometry.Convex.Cone.Pointed

@[expose] public section

/-! Page 32, footnote 2. A recession direction can be followed for every
nonnegative distance starting at every feasible point. -/

namespace Vohra.Network.Flow
noncomputable section

variable {V : Type}

/-- The recession cone of a set of real flows, with the origin included. -/
def recession (P : Set (Flow V)) : PointedCone ℝ (Flow V) where
  carrier := {d | ∀ x ∈ P, ∀ a : ℝ, 0 ≤ a → x + a • d ∈ P}
  zero_mem' := by intro x hx a _; simpa using hx
  add_mem' := by
    intro d e hd he x hx a ha
    rw [smul_add, ← add_assoc]
    exact he _ (hd x hx a ha) a ha
  smul_mem' := by
    rintro ⟨b,hb⟩ d hd x hx a ha
    change x + a • (b • d) ∈ P
    rw [smul_smul]
    exact hd x hx _ (mul_nonneg ha hb)

/-- A nonzero vector generates an extreme ray when its nonnegative span
is an extreme subset of the recession cone. -/
def ExtremeDirection (P : Set (Flow V)) (d : Flow V) : Prop :=
  d ≠ 0 ∧ IsExtreme ℝ (recession P : Set (Flow V)) (ℝ ∙₊ d : Set (Flow V))

variable [Fintype V] {E : V → V → Prop} {d : Flow V}

/-- Nonnegative circulations on the specified directed arcs. -/
def circulations (E : V → V → Prop) : PointedCone ℝ (Flow V) where
  carrier := {d | 0 ≤ d ∧ balance d = 0 ∧ ∀ i j, ¬ E i j → d i j = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro d e ⟨hd,hb,hs⟩ ⟨he,hc,ht⟩
    exact ⟨fun i j => add_nonneg (hd i j) (he i j), by simp [balance_add,hb,hc],
      fun i j h => by simp [hs i j h,ht i j h]⟩
  smul_mem' := by
    rintro ⟨a,ha⟩ d ⟨hd,hb,hs⟩
    change 0 ≤ a • d ∧ balance (a • d) = 0 ∧ ∀ i j, ¬ E i j → (a • d) i j = 0
    exact ⟨fun i j => mul_nonneg ha (hd i j), by simp [balance_smul,hb],
      fun i j h => by simp [hs i j h]⟩

theorem mem_circulations :
    d ∈ circulations E ↔ 0 ≤ d ∧ balance d = 0 ∧ ∀ i j, ¬ E i j → d i j = 0 := Iff.rfl

variable [DecidableEq V] {s t : V} {x : Flow V}

/-- Given a nonnegative real unit flow on a finite directed network without capacity
limits, adding every nonnegative multiple of a direction preserves feasibility exactly when
the direction is nonnegative, vanishes off the allowed arcs and balances inflow and outflow
at every vertex. -/
theorem feasible_ray_iff (hx : x ∈ unitPoly E s t) :
    (∀ a : ℝ, 0 ≤ a → x + a • d ∈ unitPoly E s t) ↔ d ∈ circulations E := by
  constructor
  · intro h
    obtain ⟨_,hb,he⟩ := h 1 zero_le_one
    rw [one_smul, balance_add, hx.2.1, add_eq_left] at hb
    refine ⟨?_,hb,?_⟩
    · intro i j
      change 0 ≤ d i j
      by_contra! hneg
      have hp := neg_pos.mpr hneg
      have hq := (h ((x i j + 1) / -d i j)
        (div_nonneg (add_nonneg (hx.1 i j) zero_le_one) hp.le)).1 i j
      change 0 ≤ x i j + (x i j + 1) / -d i j * d i j at hq
      linarith [div_mul_cancel₀ (x i j + 1) hp.ne']
    · intro i j hE
      simpa [hx.2.2 i j hE] using he i j hE
  · rintro ⟨hd,hb,he⟩ a ha
    exact ⟨fun i j => add_nonneg (hx.1 i j) (mul_nonneg ha (hd i j)),
      by simp [balance_add,balance_smul,hb,hx.2.1],
      fun i j h => by simp [hx.2.2 i j h,he i j h]⟩

/-- If a finite directed network without capacity limits admits a nonnegative real unit
flow between the given endpoints, the directions that preserve every such flow at every
nonnegative scale are precisely the nonnegative circulations on the allowed arcs. -/
theorem recession_unitPoly (hne : (unitPoly E s t).Nonempty) :
    recession (unitPoly E s t) = circulations E := by
  obtain ⟨x,hx⟩ := hne
  exact PointedCone.ext fun _ =>
    ⟨fun h => (feasible_ray_iff hx).mp (h x hx), fun h _ hy => (feasible_ray_iff hy).mpr h⟩

/-- On a finite directed network without capacity limits, every weighted average of two
nonnegative real unit flows between the same endpoints on the allowed arcs is another such
flow if the weights are nonnegative and sum to one. -/
theorem convex_unitPoly (E : V → V → Prop) (s t : V) : Convex ℝ (unitPoly E s t) := by
  rintro x ⟨hx,hb,hs⟩ y ⟨hy,hc,ht⟩ a b ha hb' hab
  exact ⟨fun i j => add_nonneg (mul_nonneg ha (hx i j)) (mul_nonneg hb' (hy i j)),
    by rw [balance_add,balance_smul,balance_smul,hb,hc,← add_smul,hab,one_smul],
    fun i j h => by simp [hs i j h,ht i j h]⟩

end
end Vohra.Network.Flow
