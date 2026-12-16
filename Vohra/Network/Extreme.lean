module

public import Vohra.Network.Decomposition
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section

/-! Theorem 3.4.1. A direct perturbation works even for zero-cost cycles. -/

namespace Vohra.Network.Flow
open Quiver
attribute [local instance] complete
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {s t : V} {x : Flow V}
  {E : V → V → Prop}

/-- Uncapacitated unit-flow polyhedron. Missing arcs have flow zero. -/
def unitPoly (E : V → V → Prop) (s t : V) : Set (Flow V) :=
  {x | 0 ≤ x ∧ balance x = demand s t ∧ ∀ i j, ¬ E i j → x i j = 0}

omit [Fintype V] in
theorem source_eq {i : V} (h : demand s t i < 0) : i = s := by
  by_contra hn
  unfold demand at h
  split_ifs at h <;> linarith

omit [Fintype V] in
theorem sink_eq {i : V} (h : 0 < demand s t i) : i = t := by
  by_contra hn
  unfold demand at h
  split_ifs at h <;> linarith

private theorem fixed {y : Flow V} (he : x ∈ (unitPoly E s t).extremePoints ℝ)
    (hy : 0 ≤ y) {r : ℝ} (hr : 0 < r) (hl : 0 ≤ x - r • y)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : balance y = c • balance x) :
    y = c • x := by
  obtain ⟨hx, hbal, hE⟩ := he.1
  let k := min r 1
  have hk : 0 < k := lt_min hr zero_lt_one
  have hkr : k ≤ r := min_le_left _ _
  have hk1 : k ≤ 1 := min_le_right _ _
  let d := k • (y - c • x)
  have bd : balance d = 0 := by
    simp [d, balance_smul, balance_sub, hb]
  have zd (i j : V) (hne : ¬ E i j) : d i j = 0 := by
    have h := show 0 ≤ x i j - r * y i j from hl i j
    rw [hE i j hne] at h
    have hz : y i j = 0 := le_antisymm (by nlinarith) (hy i j)
    simp [d, hz, hE i j hne]
  have hp : x + d ∈ unitPoly E s t := by
    refine ⟨?_, by rw [balance_add, bd, add_zero, hbal], fun i j h => by simp [zd i j h, hE i j h]⟩
    intro i j
    change 0 ≤ x i j + k * (y i j - c * x i j)
    have h1 : k * c ≤ 1 := by nlinarith
    have h2 := mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ x i j from hx i j)
    nlinarith [mul_nonneg hk.le (show 0 ≤ y i j from hy i j)]
  have hm : x - d ∈ unitPoly E s t := by
    refine ⟨?_, by rw [balance_sub, bd, sub_zero, hbal], fun i j h => by simp [zd i j h, hE i j h]⟩
    intro i j
    change 0 ≤ x i j - k * (y i j - c * x i j)
    have h1 := mul_nonneg (sub_nonneg.mpr hkr) (show 0 ≤ y i j from hy i j)
    have h2 := mul_nonneg hk.le (mul_nonneg hc (show 0 ≤ x i j from hx i j))
    nlinarith [show 0 ≤ x i j - r * y i j from hl i j]
  have hmid : x ∈ openSegment ℝ (x + d) (x - d) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd : d = 0 := add_left_cancel ((he.2 hp hm hmid).trans (add_zero x).symm)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_left hk.ne')

/-- In a finite directed network without capacity limits, every extreme point of the
nonnegative real unit flows between distinct endpoints sends one unit along a path with no
repeated vertex and zero on every other arc (Theorem 3.4.1). -/
theorem extreme_path (hst : s ≠ t) (he : x ∈ (unitPoly E s t).extremePoints ℝ) :
    ∃ p : Route s t, p.vertices.Nodup ∧ x = incidence p := by
  obtain ⟨hx, hb, _⟩ := he.1
  have hn : x ≠ 0 := by
    intro hz
    have h := congrFun hb s
    simp [hz, demand, hst] at h
  obtain ⟨i,j,p,hp,hs⟩ := supported_piece hx hn
  obtain ⟨r,hr,hl⟩ := peel hx hp hs
  obtain ⟨u,v,huv⟩ := hp.used
  rw [hb] at hp
  rcases hp with ⟨hsimple, hi, hj⟩ | ⟨rfl, _⟩
  · obtain rfl := source_eq hi
    obtain rfl := sink_eq hj
    have hh := fixed he (fun i j => inc_nn p i j) hr hl (c := 1) zero_le_one le_rfl
      (by rw [balance_inc, one_smul, hb])
    exact ⟨p, hsimple, by simpa using hh.symm⟩
  · have hh := fixed he (fun i j => inc_nn p i j) hr hl (c := 0) le_rfl zero_le_one
      (by simp)
    simp [hh] at huv

/-- In a finite directed network without capacity limits, every extreme point of the
nonnegative real unit flows between distinct endpoints carries zero or one on every arc
(Theorem 3.4.1). -/
theorem extreme_integral (hst : s ≠ t) (he : x ∈ (unitPoly E s t).extremePoints ℝ) :
    ∀ i j, x i j = 0 ∨ x i j = 1 := by
  obtain ⟨p,hn,rfl⟩ := extreme_path hst he
  exact inc_binary p hn

end
end Vohra.Network.Flow
