module

public import Vohra.IC.ConvexValues
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

/-! Boundary jumps and Theorem 4.2.12. We use four special corners in a
five-dimensional cube. Each has a different favorite reported outcome,
forming a four-cycle. All other types are indifferent at zero prices. -/

namespace Vohra.Boundary
open IC IC.Geometry Set Module
noncomputable section

abbrev A := Fin 5
abbrev E := A → ℝ
def cube : Set E := Icc 0 1
theorem convex : Convex ℝ cube := convex_Icc _ _

def corner (i : A) : E := Pi.single i 1

theorem cube_corner (i : A) : corner i ∈ cube := by
  constructor <;> intro j <;> by_cases k : j = i <;> simp [corner,k]

theorem corner_injective : Function.Injective corner :=
  (Pi.linearIndependent_single_one A ℝ).injective

open Classical in
noncomputable def give (t : E) : A := if h : ∃ i, t = corner i then h.choose else 4

@[simp] theorem given_corner (i : A) : give (corner i) = i := by
  have h : ∃ j, corner i = corner j := ⟨i,rfl⟩
  rw [give, dite_eq_left h]
  exact corner_injective h.choose_spec.symm

theorem actual {t : E} (h : give t ≠ 4) : t = corner (give t) := by
  unfold give at *
  split at *
  · next e => rw [dite_eq_left e]; exact e.choose_spec
  · contradiction

private theorem corner_extreme {s t : E} (hs : s ∈ cube) (ht : t ∈ cube)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (add : a+b = 1)
    {i : A} (e : a • s + b • t = corner i) : s = corner i := by
  funext j
  have k := congrFun e j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at k
  by_cases ji : j = i
  · simp only [corner, ji, Pi.single_eq_same] at k ⊢
    have le : s i ≤ 1 := hs.2 i
    have u : t i ≤ 1 := ht.2 i
    exact le_antisymm le (by nlinarith [mul_le_mul_of_nonneg_left u hb])
  · simp only [corner, Pi.single_eq_of_ne ji] at k ⊢
    have le : 0 ≤ s j := hs.1 j
    have u : 0 ≤ t j := ht.1 j
    exact le_antisymm (by nlinarith [mul_nonneg hb u]) le

def row (i j : A) : ℕ :=
  if i = 4 then 0 else if i = j then 2 else if j.val = (i.val + 1) % 4 then 3 else 0

def value (t : E) (j : A) : ℝ := row (give t) j

/-- Each of the five nonnegative private outcome valuations is convex
on the entire unit cube, even though it can jump up at a corner. -/
theorem value_convex (j : A) : ConvexOn ℝ cube (fun t => value t j) := by
  refine ⟨convex, ?_⟩
  intro s hs t ht a b ha hb add
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with h|pa
  · simp [← h, show b = 1 by linarith]
  rcases hb.eq_or_lt with h|pb
  · simp [← h, show a = 1 by linarith]
  by_cases z : give (a • s + b • t) = 4
  · have hs' : 0 ≤ value s j := Nat.cast_nonneg _
    have ht' : 0 ≤ value t j := Nat.cast_nonneg _
    have eq : value (a • s + b • t) j = 0 := by simp [value,z,row]
    rw [eq]
    exact add_nonneg (mul_nonneg ha hs') (mul_nonneg hb ht')
  have e := actual z
  have k : s = t := (corner_extreme hs ht pa hb add e).trans
    (corner_extreme ht hs pb ha (by linarith) ((add_comm _ _).trans e)).symm
  subst t
  rw [← add_smul, add, one_smul, ← add_mul, add, one_mul]

end
end Vohra.Boundary
