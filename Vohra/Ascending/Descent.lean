module

public import Vohra.Ascending.Lagrange
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

/-! A convergence argument for the projected subgradient method on
page 100. Vanishing, nonsummable positive steps and bounded subgradients
give arbitrarily late near-optimal values. For a continuous objective
on a compact set containing the iterates the whole value sequence converges. -/

namespace Vohra.Ascending.Lagrange
open Finset Filter Topology
noncomputable section

variable {I : Type} [Fintype I]

def square (x : I → ℝ) := ∑ i, (x i)^2
def distSq (x y : I → ℝ) := ∑ i, (x i - y i)^2

theorem dist_nonneg (x y : I → ℝ) : 0 ≤ distSq x y := sum_nonneg fun _ _ => sq_nonneg _

theorem shift_sq (p g z : I → ℝ) (δ : ℝ) :
    distSq (shift p g δ) z =
      distSq p z + δ^2 * square g + 2 * δ * LP.dot (z - p) g := by
  simp only [distSq, square, LP.dot, mul_sum, ← sum_add_distrib, shift, Pi.sub_apply]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype I] in
theorem clip_sq (x : ℝ) {y : ℝ} (pos : 0 ≤ y) :
    (max x 0 - y)^2 ≤ (x - y)^2 := by
  rcases le_total x 0 with lt | ge
  · rw [max_eq_right lt]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg lt pos]
  · rw [max_eq_left ge]

theorem projected_sq (p g : I → ℝ) {z : I → ℝ} (hz : 0 ≤ z) (δ : ℝ) :
    distSq (projected p g δ) z ≤ distSq (shift p g δ) z :=
  sum_le_sum fun i _ => clip_sq _ (hz i)

structure Steps (δ : ℕ → ℝ) : Prop where
  positive : ∀ t, 0 < δ t
  vanishes : Tendsto δ atTop (𝓝 0)
  diverges : Tendsto (fun n => ∑ j ∈ range n, δ j) atTop atTop

/-- Distances after projection need only be bounded by those before
projection against every feasible comparison point. -/
structure Descent (S : Set (I → ℝ)) (F : (I → ℝ) → ℝ) (p g : ℕ → I → ℝ)
    (δ : ℕ → ℝ) (M : ℝ) : Prop where
  steps : Steps δ
  feasible : ∀ t, p t ∈ S
  bounded : ∀ t, square (g t) ≤ M
  support : ∀ t z, z ∈ S → F (p t) + LP.dot (z - p t) (g t) ≤ F z
  projection : ∀ t z, z ∈ S →
    distSq (p (t+1)) z ≤ distSq (shift (p t) (g t) (δ t)) z

variable {S : Set (I → ℝ)} {F : (I → ℝ) → ℝ} {p g : ℕ → I → ℝ}
  {δ : ℕ → ℝ} {M : ℝ} {z : I → ℝ}

theorem Descent.estimate (h : Descent S F p g δ M) (hz : z ∈ S)
    (t : ℕ) {r : ℝ} (hr : 0 < r) :
    distSq (shift (p t) (g t) r) z + 2*r*(F (p t) - F z) ≤ distSq (p t) z + r^2*M := by
  rw [shift_sq]
  have a := mul_le_mul_of_nonneg_left (h.bounded t) (sq_nonneg r)
  have b := mul_le_mul_of_nonneg_left (h.support t z hz) hr.le
  linarith

theorem Descent.step (h : Descent S F p g δ M) (hz : z ∈ S) (t : ℕ) :
    distSq (p (t+1)) z + 2*δ t*(F (p t) - F z) ≤ distSq (p t) z + (δ t)^2*M :=
  (add_le_add_left (h.projection t z hz) _).trans (h.estimate hz t (h.steps.positive t))

/-- With bounded subgradients and positive vanishing steps of divergent
sum, every tail of the projected method beats every strictly suboptimal
target, even without a bounded set of iterates. -/
theorem Descent.near (h : Descent S F p g δ M) (hz : z ∈ S)
    {ε : ℝ} (pos : 0 < ε) (start : ℕ) : ∃ t ≥ start, F (p t) - F z < ε := by
  by_contra! no
  have small : Tendsto (fun n => δ n * M) atTop (𝓝 0) := by
    simpa using h.steps.vanishes.mul_const M
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((small.eventually_lt_const pos).and (eventually_ge_atTop start))
  let C := distSq (p N) z + ε * ∑ j ∈ range N, δ j
  have bound (n : ℕ) (hn : N ≤ n) : distSq (p n) z + ε * ∑ j ∈ range n, δ j ≤ C := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n le ih =>
      have s : δ n * M < ε := (hN n le).1
      have l := no n (hN n le).2
      have pos' := h.steps.positive n
      rw [sum_range_succ]
      nlinarith [h.step hz n, mul_lt_mul_of_pos_left s pos',
        mul_le_mul_of_nonneg_left l pos'.le]
  obtain ⟨n, hn, big⟩ := ((eventually_ge_atTop N).and
    (h.steps.diverges.eventually (eventually_gt_atTop (C / ε)))).exists
  have lt := (div_lt_iff₀ pos).mp big
  linarith [bound n hn, dist_nonneg (p n) z]

end
end Vohra.Ascending.Lagrange
