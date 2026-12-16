module

public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The finite matrix instance of the separation theorem needs a closed
cone. Eliminating one nonnegative variable amounts to comparing each of
its lower bounds with each of its upper bounds. -/

namespace Vohra.LP
open Finset
noncomputable section

variable {I J : Type}

def attainable (s : Finset J) (A : I → J → ℝ) : Set (I → ℝ) :=
  {b | ∃ x : J → ℝ, 0 ≤ x ∧ ∀ i, ∑ j ∈ s, A i j * x j ≤ b i}

private def combine (a b : I → ℝ) (k : I × I) : ℝ :=
  if 0 ≤ a k.1 then
    if a k.2 < 0 then (-a k.2) * b k.1 + a k.1 * b k.2 else b k.1
  else 0

private theorem combine_continuous (a : I → ℝ) : Continuous (combine a) := by
  apply continuous_pi
  rintro ⟨i, k⟩
  simp only [combine]
  split_ifs
  · exact (continuous_const.mul (continuous_apply i)).add (continuous_const.mul (continuous_apply k))
  · exact continuous_apply _
  · exact continuous_const

private theorem combine_remainder (a b : I → ℝ) (A : I → J → ℝ) (x : J → ℝ)
    (s : Finset J) (k : I × I) :
    combine a (fun i => b i - ∑ j ∈ s, A i j * x j) k =
      combine a b k - ∑ j ∈ s, combine a (fun i => A i j) k * x j := by
  unfold combine
  split_ifs <;> simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, zero_mul,
    sum_const_zero] <;> ring

private theorem combine_iff [Fintype I] (a b : I → ℝ) :
    (∃ t : ℝ, 0 ≤ t ∧ ∀ i, a i * t ≤ b i) ↔ ∀ k, 0 ≤ combine a b k := by
  constructor
  · rintro ⟨t, ht, h⟩ ⟨i, k⟩
    simp only [combine]
    split_ifs with hi hk
    · have u := mul_le_mul_of_nonneg_left (h i) (neg_nonneg.mpr hk.le)
      have l := mul_le_mul_of_nonneg_left (h k) hi
      linarith
    · exact (mul_nonneg hi ht).trans (h i)
    · exact le_rfl
  · intro h
    let low : Option I → ℝ
      | none => 0
      | some i => if a i < 0 then b i / a i else 0
    obtain ⟨m, _, hm⟩ := exists_max_image univ low univ_nonempty
    have nonneg : 0 ≤ low m := hm none (mem_univ _)
    refine ⟨low m, nonneg, fun i => ?_⟩
    rcases lt_or_ge (a i) 0 with hi | hi
    · have e := hm (some i) (mem_univ _)
      simp only [low, ite_eq_left hi] at e
      rw [mul_comm]
      exact (div_le_iff_of_neg hi).mp e
    · have bi : 0 ≤ b i := by
        simpa [combine, hi, not_lt.mpr hi] using h (i, i)
      cases m with
      | none => simpa [low]
      | some k =>
        by_cases hk : a k < 0
        · have e : 0 ≤ -a k * b i + a i * b k := by simpa [combine, hi, hk] using h (i, k)
          rw [show low (some k) = b k / a k by simp [low, hk], ← mul_div_assoc]
          exact (div_le_iff_of_neg hk).mpr (by linarith)
        · simpa [low, hk]

private theorem eliminate [Fintype I] [DecidableEq J] (s : Finset J) (j : J) (hj : j ∉ s)
    (A : I → J → ℝ) :
    let a := fun i => A i j
    let C := fun k r => combine a (fun i => A i r) k
    attainable (insert j s) A = (combine a) ⁻¹' (attainable s C) := by
  intro a C
  ext b
  change (∃ x : J → ℝ, 0 ≤ x ∧ ∀ i, ∑ r ∈ insert j s, A i r * x r ≤ b i) ↔
    ∃ x : J → ℝ, 0 ≤ x ∧ ∀ k, ∑ r ∈ s, C k r * x r ≤ combine a b k
  have one (x : J → ℝ) :
      (∃ t : ℝ, 0 ≤ t ∧ ∀ i, A i j * t + ∑ r ∈ s, A i r * x r ≤ b i) ↔
      ∀ k, ∑ r ∈ s, C k r * x r ≤ combine a b k := by
    have e := combine_iff a (fun i => b i - ∑ r ∈ s, A i r * x r)
    simp only [combine_remainder, zero_add, le_sub_iff_add_le] at e
    exact e
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, (one x).mp ⟨x j, hx j, fun i => ?_⟩⟩
    simpa [sum_insert hj] using h i
  · rintro ⟨x, hx, h⟩
    obtain ⟨t, ht, eq⟩ := (one x).mpr h
    refine ⟨Function.update x j t, ?_, ?_⟩
    · intro k
      by_cases e : k = j
      · subst k
        rw [Function.update_self]
        exact ht
      · rw [Function.update_of_ne e]
        exact hx k
    · intro i
      rw [sum_insert hj, Function.update_self]
      have e : ∑ r ∈ s, A i r * Function.update x j t r = ∑ r ∈ s, A i r * x r := by
        apply sum_congr rfl
        intro r hr
        rw [Function.update_of_ne (show r ≠ j from fun u => hj (u ▸ hr))]
      rw [e]
      exact eq i

/-- For a finite real matrix the right-hand sides b that admit a
nonnegative solution of Ax ≤ b form a closed set, even if some columns
are suppressed and the feasible solutions are unbounded. -/
theorem attainable_closed [Fintype I] (s : Finset J) (A : I → J → ℝ) :
    IsClosed (attainable s A) := by
  classical
  induction s using Finset.induction_on generalizing I with
  | empty =>
    have e : attainable ∅ A = Set.Ici 0 := by
      ext b
      constructor
      · rintro ⟨x, _, h⟩ i
        simpa using h i
      · exact fun h => ⟨0, le_rfl, fun i => by simpa using h i⟩
    rw [e]
    exact isClosed_Ici
  | @insert j s hj ih =>
    rw [eliminate s j hj A]
    exact (ih _).preimage (combine_continuous _)

end
end Vohra.LP
