module

public import Vohra.LP.Projection

@[expose] public section

/-! Finite linear programs in the inequality convention of page 90.
Mathlib's geometric Farkas theorem separates an impossible right-hand
side from the closed cone of all attainable ones. -/

namespace Vohra.LP
open Finset
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def dot (b x : I → ℝ) := ∑ i, b i * x i

def Primal (A : I → J → ℝ) (b : I → ℝ) (x : J → ℝ) :=
  0 ≤ x ∧ ∀ i, ∑ j, A i j * x j ≤ b i

def Dual (A : I → J → ℝ) (c : J → ℝ) (y : I → ℝ) :=
  0 ≤ y ∧ ∀ j, c j ≤ ∑ i, y i * A i j

variable {A : I → J → ℝ} {b : I → ℝ} {c : J → ℝ} {x : J → ℝ} {y : I → ℝ}

theorem dot_comm (u v : I → ℝ) : dot u v = dot v u := by simp [dot, mul_comm]

theorem regroup (A : I → J → ℝ) (x : J → ℝ) (y : I → ℝ) :
    ∑ i, y i * (∑ j, A i j * x j) = ∑ j, (∑ i, y i * A i j) * x j := by
  simp only [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

/-- Every feasible choice in a finite real maximization LP is worth
at most every feasible dual cost, with nonnegative variables on each side. -/
theorem weak (h : Primal A b x) (g : Dual A c y) : dot c x ≤ dot b y := by
  rw [dot_comm b]
  refine (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (g.2 j) (h.1 j))).trans ?_
  rw [← regroup]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h.2 i) (g.1 i))

def cone (A : I → J → ℝ) : ProperCone ℝ (I → ℝ) where
  toSubmodule := {
    carrier := attainable univ A
    zero_mem' := ⟨0, le_rfl, fun i => by simp⟩
    add_mem' := by
      rintro u v ⟨x, hx, hu⟩ ⟨y, hy, hv⟩
      refine ⟨x + y, add_nonneg hx hy, fun i => ?_⟩
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
      exact add_le_add (hu i) (hv i)
    smul_mem' := by
      rintro a u ⟨x, hx, hu⟩
      refine ⟨(a.val : ℝ) • x, smul_nonneg a.val_nonneg hx, fun i => ?_⟩
      change ∑ j, A i j * (a.val * x j) ≤ a.val * u i
      simpa only [mul_sum, mul_left_comm] using mul_le_mul_of_nonneg_left (hu i) a.val_nonneg }
  isClosed' := attainable_closed _ _

private def unit [DecidableEq I] (i j : I) : ℝ := if i = j then 1 else 0

omit [Fintype I] in
private theorem unit_nn [DecidableEq I] (i : I) : 0 ≤ unit i := by
  intro j
  change 0 ≤ if i = j then (1 : ℝ) else 0
  split <;> simp

private theorem coord [DecidableEq I] (f : (I → ℝ) →L[ℝ] ℝ) (b : I → ℝ) :
    dot (fun i => f (unit i)) b = f b := by
  have e : b = ∑ i, b i • unit i := by
    funext j
    simp [Finset.sum_apply, unit, mul_ite]
  conv => rhs; rw [e]
  simp [map_sum, dot, mul_comm]

/-- For any finite real matrix A and matching real vector b, either a nonnegative vector x
satisfies Ax ≤ b or a nonnegative combination of those inequalities has nonnegative
coefficients and a strictly negative right side. -/
theorem alternative (A : I → J → ℝ) (b : I → ℝ) :
    (∃ x, Primal A b x) ∨ ∃ y, Dual A 0 y ∧ dot b y < 0 := by
  classical
  by_cases h : b ∈ cone A
  · exact .inl (show ∃ x, Primal A b x from h)
  obtain ⟨f, hf, hb⟩ := (cone A).hyperplane_separation_point h
  right
  refine ⟨fun i => f (unit i), ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact hf _ ⟨0, le_rfl, fun j => by simpa using unit_nn i j⟩
  · intro j
    change 0 ≤ dot (fun i => f (unit i)) (fun i => A i j)
    rw [coord]
    exact hf _ ⟨unit j, unit_nn _, fun i => by simp [unit, mul_ite]⟩
  · rw [dot_comm, coord]
    exact hb

/-- A nonnegative solution of Ax ≤ b exists precisely when every
nonnegative weighting of the rows with nonnegative combined coefficients
also has a nonnegative combined right-hand side. -/
theorem farkas : (∃ x, Primal A b x) ↔ ∀ y, Dual A 0 y → 0 ≤ dot b y := by
  constructor
  · rintro ⟨x, hx⟩ y hy
    simpa [dot] using weak hx hy
  intro h
  rcases alternative A b with ok | ⟨y, hy, bad⟩
  · exact ok
  · exact False.elim (bad.not_ge (h y hy))

end
end Vohra.LP
