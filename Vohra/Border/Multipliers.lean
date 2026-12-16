module

public import Vohra.Border.Blocks

@[expose] public section

/-! Section 6.2.4. The running differences between raw and ironed
scores are optimal multipliers on the adjacent monotonicity constraints.
We give a saddle point for the partial Lagrangian of OPT6. -/

namespace Vohra.Border
open Finset Optimal
noncomputable section

variable {T : Type} [LinearOrder T] [Fintype T] {f v w : T → ℝ}

def penalty (f v w : T → ℝ) (i : T) := ∑ t with t ≤ i, (f t * v t - f t * w t)

def lagrangian (f v l x : T → ℝ) :=
  payoff f v x + ∑ i, l i * (x (nextType i) - x i)

private def step (i t : T) : ℝ := if t ≤ i then -1 else 0

omit [Fintype T] in
private theorem step_mono (i : T) : Monotone (step i) := by
  intro s t st
  unfold step
  split_ifs with a b b <;> norm_num
  exact (a (st.trans b)).elim

private theorem step_sum (f v : T → ℝ) (i : T) :
    payoff f v (step i) = -∑ t with t ≤ i, f t * v t := by
  simp [payoff, step, mul_ite, sum_filter, ← sum_neg_distrib, neg_ite]

/-- For finite ordered types with ironed scores, each running weighted discrepancy is nonnegative. -/
theorem penalty_nonneg (h : Ironed f v w) (i : T) : 0 ≤ penalty f v w i := by
  have cmp : payoff f v (step i) ≤ payoff f w (step i) := h.bound _ (step_mono i)
  rw [step_sum, step_sum] at cmp
  unfold penalty
  rw [sum_sub_distrib]
  linarith

/-- The running discrepancy is zero at the last type and just before a strict rise in the ironed score. -/
theorem penalty_zero (h : Ironed f v w) (i : T)
    (k : nextType i = i ∨ w i < w (nextType i)) : penalty f v w i = 0 := by
  have lower (x y : T) (e : w x = w y) (a : x ≤ i) : y ≤ i := by
    by_contra! b
    rcases k with k | k
    · exact (lt_next b).ne k.symm
    · exact k.not_ge ((h.mono (next_le b)).trans (e.symm.trans_le (h.mono a)))
  have pooled : Pooled w (step i) := by
    intro x y e
    unfold step
    simp only [show (x ≤ i) = (y ≤ i) from propext ⟨lower x y e, lower y x e.symm⟩]
  have z : payoff f w (step i) = payoff f v (step i) := h.exact_on_pools _ pooled
  rw [step_sum, step_sum] at z
  unfold penalty
  rw [sum_sub_distrib]
  linarith

/-- Under ironing, using the running weighted score discrepancies as multipliers makes the Lagrangian equal to ironed surplus for every allocation. -/
theorem penalty_identity (h : Ironed f v w) (x : T → ℝ) :
    lagrangian f v (penalty f v w) x = payoff f w x := by
  let d t := f t * v t - f t * w t
  have byParts : (∑ t, x t * d t) = ∑ i, drop x i * penalty f v w i :=
    parts (T := Tᵒᵈ) x d
  have rewriteOne (i : T) :
      drop x i * penalty f v w i = -(penalty f v w i * (x (nextType i) - x i)) := by
    rcases (le_next i).eq_or_lt with e|e
    · rw [penalty_zero h i (.inl e.symm)]
      ring
    · rw [drop, ite_eq_left e]
      ring
  have e : payoff f v x - payoff f w x = ∑ t, x t * d t := by
    unfold payoff
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    unfold d
    ring
  simp only [rewriteOne, sum_neg_distrib] at byParts
  unfold lagrangian
  linarith

def Cutoff (w : T → ℝ) :=
  (∀ t, w t ≤ 0) ∨ ∃ k, (∀ t, k ≤ t → 0 < w t) ∧ ∀ t, t < k → w t ≤ 0

/-- On a finite ordered type set, nondecreasing scores are either everywhere nonpositive or strictly
positive exactly from some type onward. -/
theorem cutoff (mono : Monotone w) : Cutoff w := by
  by_cases e : (univ.filter (fun t => 0 < w t)).Nonempty
  · obtain ⟨k, hk, h⟩ := exists_min_image _ id e
    exact .inr ⟨k, fun t le => lt_of_lt_of_le (mem_filter.mp hk).2 (mono le),
      fun t lt => le_of_not_gt (fun z => lt.not_ge (h t (mem_filter.mpr ⟨mem_univ _, z⟩)))⟩
  · exact .inl fun t => le_of_not_gt fun z => e ⟨t, mem_filter.mpr ⟨mem_univ _, z⟩⟩

structure Saddle (n : ℕ) (f v l a : T → ℝ) : Prop where
  feasible : Relaxed n f a
  monotone : Monotone a
  nonnegative : ∀ i, 0 ≤ l i
  tight : lagrangian f v l a = payoff f v a
  best : ∀ x, Relaxed n f x → lagrangian f v l x ≤ payoff f v a
  least : ∀ k, (∀ i, 0 ≤ k i) → payoff f v a ≤ lagrangian f v k a

theorem monotone_bound {x l : T → ℝ} (mono : Monotone x) (nn : ∀ i, 0 ≤ l i) :
    payoff f v x ≤ lagrangian f v l x :=
  le_add_of_nonneg_right (sum_nonneg fun i _ =>
    mul_nonneg (nn i) (sub_nonneg.mpr (mono (le_next i))))

/-- At a saddle point of the finite ordered program with multipliers on adjacent monotonicity
constraints, no nonnegative nondecreasing allocation satisfying the upper-tail bounds has a higher
weighted score. -/
theorem Saddle.optimal {n : ℕ} {a l : T → ℝ} (h : Saddle n f v l a) {x : T → ℝ}
    (relaxed : Relaxed n f x) (mono : Monotone x) : payoff f v x ≤ payoff f v a :=
  (monotone_bound mono h.nonnegative).trans (h.best x relaxed)

variable {I : Type} [Fintype I] [DecidableEq I] {F : Prior I T}

/-- For one object, n ≥ 1 independent draws from one finite ordered type distribution with positive
probabilities and arbitrary common scores, the running probability-weighted sums of original minus
ironed scores are optimal multipliers for monotonicity, and splitting highest nonnegative ironed
scores equally or withholding if all are negative maximizes expected score over nonnegative
nondecreasing interim chances satisfying the upper-tail bounds (6.2.8). -/
theorem ironing_dual (law : Common F f) (i : I) (v : T → ℝ) :
    ∃ w, Ironed f v w ∧ Cutoff w ∧
      (∀ x, lagrangian f v (penalty f v w) x = payoff f w x) ∧
      Saddle (Fintype.card I) f v (penalty f v w) (chances F w i) := by
  let : Nonempty I := ⟨i⟩
  obtain ⟨w, h⟩ := ironing_exists law.positive v
  have exact' : payoff f w (chances F w i) = payoff f v (chances F w i) :=
    h.exact_on_pools _ (pooled_interim F (fun _ => w) i)
  have mono := chances_monotone F h.mono i
  refine ⟨w, h, cutoff h.mono, penalty_identity h,
    chances_relaxed law h.mono i, mono, penalty_nonneg h,
    (penalty_identity h _).trans exact', ?_, fun _ nn => monotone_bound mono nn⟩
  intro x hx
  rw [penalty_identity h, ← exact']
  exact best_relaxed law h.mono i hx

end
end Vohra.Border
