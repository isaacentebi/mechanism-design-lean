module

public import Vohra.Rationality.GARP
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

/-! Chapter 7. Bundles are nonnegative vectors. Utility is defined on the
ambient vector space and tested on the nonnegative orthant. -/

namespace Vohra.Rationality
open Finset Filter Topology
noncomputable section

abbrev Bundle (K : Type) := K → ℝ

variable {I K : Type} [Fintype K]

def spend (p x : Bundle K) := ∑ k, p k * x k

def costGap (p x : I → Bundle K) (i j : I) := spend (p i) (x j) - spend (p i) (x i)

def Nonsatiated (u : Bundle K → ℝ) :=
  ∀ x, 0 ≤ x → ∀ N ∈ 𝓝 x, ∃ y ∈ N, 0 ≤ y ∧ u x < u y

theorem spend_mix (p x y : Bundle K) (a b : ℝ) :
    spend p (a • x + b • y) = a * spend p x + b * spend p y := by
  simp only [spend, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem spend_continuous (p : Bundle K) : Continuous (spend p) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

omit [Fintype K] in
theorem nonneg_mix {x y : Bundle K} {a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a • x + b • y :=
  fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

variable (p x : I → Bundle K) (y s : I → ℝ)

def plane (i : I) (z : Bundle K) := y i + s i * (spend (p i) z - spend (p i) (x i))

variable [Fintype I] [Nonempty I]

def utility (z : Bundle K) := univ.inf' univ_nonempty (fun i => plane p x y s i z)

theorem utility_le (i : I) (z : Bundle K) :
    utility p x y s z ≤ plane p x y s i z :=
  inf'_le _ (mem_univ i)

/-- For a finite nonempty set of observations on finitely many goods, taking the minimum over
observations of the assigned value plus a real factor times the cost change from that purchase
at its prices gives a concave utility on nonnegative bundles. -/
theorem utility_concave : ConcaveOn ℝ (Set.Ici (0 : Bundle K)) (utility p x y s) := by
  refine ⟨fun _ hu _ hv _ _ ha hb _ => nonneg_mix hu hv ha hb, ?_⟩
  intro u _ v _ a b ha hb e
  apply le_inf'
  intro i _
  simp only [smul_eq_mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (utility_le p x y s i u) ha)
    (mul_le_mul_of_nonneg_left (utility_le p x y s i v) hb))
  unfold plane
  rw [spend_mix]
  have k := congrArg (fun t => t * (y i - s i * spend (p i) (x i))) e
  exact le_of_eq (by linarith)

variable {p x y s}

/-- For a finite nonempty set of observations on finitely many goods, if each assigned value
is at most every starting value plus the change in cost at starting prices times the starting
observation’s factor, the minimum of those upper bounds equals the assigned value at each
purchase. -/
theorem utility_interpolates (h : ∀ i j, y j - y i ≤ s i * costGap p x i j) (j : I) :
    utility p x y s (x j) = y j := by
  apply le_antisymm
  · simpa [plane] using utility_le p x y s j (x j)
  · apply le_inf'
    intro i _
    have := h i j
    unfold plane
    unfold costGap at this
    linarith

theorem utility_mono (hp : ∀ i, 0 ≤ p i) (hs : ∀ i, 0 ≤ s i) :
    Monotone (utility p x y s) := by
  intro u v huv
  apply le_inf'
  intro i _
  apply le_trans (utility_le p x y s i u)
  have he : spend (p i) u ≤ spend (p i) v :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (huv k) (hp i k)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub he le_rfl) (hs i)) _

/-- For a finite nonempty set of observations on finitely many goods with a positive price sum
and positive factor at each observation, the minimum of the assigned values plus the
corresponding scaled cost changes at those prices gives every nonnegative bundle arbitrarily
close, strictly better nonnegative alternatives. -/
theorem utility_nonsatiated (hp : ∀ i, 0 < ∑ k, p i k) (hs : ∀ i, 0 < s i) :
    Nonsatiated (utility p x y s) := by
  intro w hw N hN
  let f (t : ℝ) : Bundle K := fun k => w k + t
  have hc : Continuous f := continuous_pi fun _ => continuous_const.add continuous_id
  have ht := (hc.tendsto' 0 w (by ext; simp [f])).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨t, hmem, hpos⟩ := ((ht.eventually (show ∀ᶠ z in 𝓝 w, z ∈ N from hN)).and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)).exists
  refine ⟨f t, hmem, fun k => add_nonneg (hw k) hpos.le, ?_⟩
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := I))
    (fun i => plane p x y s i (f t))
  have more : spend (p i) w < spend (p i) (f t) := by
    simp only [spend, f, mul_add, sum_add_distrib, ← sum_mul]
    exact lt_add_of_pos_right _ (mul_pos (hp i) hpos)
  unfold utility
  rw [hi]
  apply lt_of_le_of_lt (utility_le p x y s i w)
  unfold plane
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right more _) (hs i)) _

end
end Vohra.Rationality
