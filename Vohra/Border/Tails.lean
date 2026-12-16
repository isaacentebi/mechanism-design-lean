module

public import Vohra.Border.IID

@[expose] public section

/-! The cutoff proof of Corollary 6.2.6. A tangent to the power function
picks out a set of high interim allocations which violates the inequality
at least as much as any given set. No enumeration of subsets is needed. -/

namespace Vohra.Border
open Finset Optimal
noncomputable section

private theorem tangent (n : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    ((n : ℝ) + 1) * z^n * x ≤ x^(n+1) + n * z^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have e := mul_le_mul_of_nonneg_left ih hx
    have k := mul_nonneg (mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)
      (pow_nonneg hz n)) (sq_nonneg (x - z))
    simp only [pow_succ] at e ⊢
    linarith

variable {T : Type} [Fintype T] {f a : T → ℝ} [DecidableEq T]

def above (a : T → ℝ) (p : ℝ) := univ.filter (fun t => p < a t)

private theorem excess (nn : ∀ t, 0 ≤ f t) (total : ∑ t, f t = 1)
    (a : T → ℝ) (p : ℝ) (s : Finset T) :
    mass f a s + p * outside f s ≤
      mass f a (above a p) + p * outside f (above a p) := by
  let g t := f t * a t - p * f t
  have cmp : ∑ t ∈ s, g t ≤ ∑ t ∈ above a p, g t := by
    have e : s = univ.filter (fun t => t ∈ s) := by ext; simp
    rw [e, sum_filter, above, sum_filter]
    refine sum_le_sum fun t _ => ?_
    have h := nn t
    unfold g
    split_ifs with k l m
    · exact le_rfl
    · linarith [mul_le_mul_of_nonneg_left (le_of_not_gt l) h]
    · linarith [mul_le_mul_of_nonneg_left m.le h]
    · exact le_rfl
  simp only [g, sum_sub_distrib, ← mul_sum] at cmp
  unfold mass
  have eq (z : Finset T) : outside f z = 1 - ∑ t ∈ z, f t :=
    eq_sub_iff_add_eq.mpr ((sum_compl_add_sum z f).trans total)
  rw [eq, eq]
  linarith

/-- For any subset of types, a strict upper level set of winning
probabilities has at least as large a violation of the Border bound. -/
theorem threshold (nn : ∀ t, 0 ≤ f t) (total : ∑ t, f t = 1)
    (a : T → ℝ) (n : ℕ) (s : Finset T) :
    ∃ p, (n : ℝ) * mass f a s + (outside f s)^n ≤
      (n : ℝ) * mass f a (above a p) + (outside f (above a p))^n := by
  cases n with
  | zero => exact ⟨0, by simp⟩
  | succ m =>
    let z := outside f s
    let x := outside f (above a (z^m))
    have hz : 0 ≤ z := sum_nonneg fun t _ => nn t
    have hx : 0 ≤ x := sum_nonneg fun t _ => nn t
    have cmp : mass f a s + z^m * z ≤ mass f a (above a (z^m)) + z^m * x :=
      excess nn total a (z^m) s
    refine ⟨z^m, ?_⟩
    change ((m+1 : ℕ) : ℝ) * mass f a s + z^(m+1) ≤
      ((m+1 : ℕ) : ℝ) * mass f a (above a (z^m)) + x^(m+1)
    have h := tangent m hx hz
    push_cast
    have k := mul_le_mul_of_nonneg_left cmp (show 0 ≤ (m : ℝ) + 1 by positivity)
    rw [pow_succ z] at h ⊢
    linarith

/-- Testing sets strictly above each possible allocation cutoff suffices
even without a type order. -/
theorem threshold_iff (nn : ∀ t, 0 ≤ f t) (total : ∑ t, f t = 1) (n : ℕ) :
    Inequalities n f a ↔
      ∀ p : ℝ, (n : ℝ) * mass f a (above a p) ≤ 1 - (outside f (above a p))^n := by
  refine ⟨fun h p => h _, fun h s => ?_⟩
  obtain ⟨p, k⟩ := threshold nn total a n s
  linarith [h p]

variable [LinearOrder T]

def tail (r : T) := univ.filter (fun i => r ≤ i)
def TailBounds (n : ℕ) (f a : T → ℝ) :=
  ∀ r : T, (n : ℝ) * mass f a (tail r) ≤ 1 - (outside f (tail r))^n

theorem tails_iff (nn : ∀ t, 0 ≤ f t) (total : ∑ t, f t = 1)
    (mono : Monotone a) (n : ℕ) :
    Inequalities n f a ↔ TailBounds n f a := by
  refine ⟨fun h r => h _, ?_⟩
  intro h
  apply (threshold_iff nn total n).mpr
  intro p
  by_cases ne : (above a p).Nonempty
  · obtain ⟨r, hr, lo⟩ := exists_min_image (above a p) id ne
    have e : above a p = tail r := by
      ext t
      simp only [tail, mem_filter, mem_univ, true_and]
      exact ⟨fun k => lo t k, fun k => mem_filter.mpr
        ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hr).2 (mono k)⟩⟩
    rw [e]
    exact h _
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp [outside, mass, total]

/-- Corollary 6.2.6. With finite ordered types of positive identical
independent probability, a nonnegative nondecreasing interim allocation
for one object is feasible exactly when each upper tail passes Border's bound. -/
theorem border_tails {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {F : Prior I T}
    (law : Common F f) (mono : Monotone a) :
    Reduced F (fun _ => a) ↔ (∀ t, 0 ≤ a t) ∧ TailBounds (Fintype.card I) f a := by
  rw [border law, tails_iff (fun t => (law.positive t).le) law.normalized mono]

end
end Vohra.Border
