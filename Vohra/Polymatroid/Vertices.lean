module

public import Vohra.Polymatroid.Rank

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

variable {T : Type} [Fintype T] [LinearOrder T] {n : ℕ} {a f w : T → ℝ}

/-- The nonnegative, monotone interim allocations satisfying (6.11). -/
def region (n : ℕ) (f : T → ℝ) : Set (T → ℝ) :=
  {x | Relaxed n f x ∧ Monotone x}

/-- Every positive plateau begins at a binding upper-tail constraint, including a plateau with just
one type. -/
def Quasi (n : ℕ) (f a : T → ℝ) :=
  a ∈ region n f ∧ ∀ r, Jump a r →
    (n : ℝ) * mass f a (tail r) = 1 - outside f (tail r) ^ n

omit [Fintype T] [LinearOrder T] in
/-- For any finite type subset and real weights, the scaled weighted sum of a linear combination of
two schedules equals the same linear combination of their scaled weighted sums. -/
theorem mass_mix (s : Finset T) (f x y : T → ℝ) (u v c : ℝ) :
    c * mass f (u • x + v • y) s = u * (c * mass f x s) + v * (c * mass f y s) := by
  simp only [mass, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

/-- For any bidder count and real weights on a finite ordered type set, nonnegative nondecreasing
schedules satisfying the Border upper-tail bounds form a convex set. -/
theorem convex_region (n : ℕ) (f : T → ℝ) : Convex ℝ (region n f) := by
  intro x hx y hy u v hu hv one
  refine ⟨⟨fun j => add_nonneg (mul_nonneg hu (hx.1.1 j)) (mul_nonneg hv (hy.1.1 j)), ?_⟩, ?_⟩
  · intro r
    rw [mass_mix]
    exact weighted_bound hu hv one (hx.1.2 r) (hy.1.2 r)
  · intro i j ij
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 ij) hu)
      (mul_le_mul_of_nonneg_left (hy.2 ij) hv)

/-- With positive weights on finitely many ordered types, a nonnegative nondecreasing schedule
satisfying the Border tail bounds with equality at every positive jump is determined by its zeros,
ties and weighted tail totals at those jumps. -/
theorem Quasi.unique (h : Quasi n f a) (hf : ∀ t, 0 < f t) {x : T → ℝ}
    (zero : ∀ t, a t = 0 → x t = 0) (tied : Pooled a x)
    (same : ∀ r, Jump a r → mass f x (tail r) = mass f a (tail r)) : x = a := by
  by_contra ne
  have bad : (univ.filter fun t => x t ≠ a t).Nonempty := by
    obtain ⟨t, ht⟩ := Function.ne_iff.mp ne
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  obtain ⟨t, ht, last⟩ := exists_max_image _ a bad
  have diff := (mem_filter.mp ht).2
  have pos : 0 < a t := (h.1.1.1 t).lt_of_ne fun e => diff ((zero t e.symm).trans e)
  obtain ⟨r, hr, first⟩ := exists_min_image (block a t) id ⟨t, by simp [block]⟩
  have ar : a r = a t := (mem_filter.mp hr).2
  have jump : Jump a r := by
    refine ⟨ar.symm ▸ pos, fun j hj => (h.1.2 hj.le).lt_of_ne ?_⟩
    exact fun eq => hj.not_ge (first j (mem_filter.mpr ⟨mem_univ _, eq.trans ar⟩))
  have eq := same r jump
  have low (j : T) (hj : j ∈ tail r) : x j = a j ∨ a j = a t := by
    refine or_iff_not_imp_left.mpr fun hj' => le_antisymm ?_ ?_
    · exact last j (mem_filter.mpr ⟨mem_univ _, hj'⟩)
    · exact ar.symm.trans_le (h.1.2 (mem_tail.mp hj))
  have rt : t ∈ tail r := mem_tail.mpr (first t (by simp [block]))
  have strict {b c : T → ℝ} (hb : Pooled a b) (hc : Pooled a c)
      (he : ∀ j ∈ tail r, b j = c j ∨ a j = a t) (lt : b t < c t) :
      mass f b (tail r) < mass f c (tail r) := by
    refine sum_lt_sum ?_ ⟨t, rt, mul_lt_mul_of_pos_left lt (hf t)⟩
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (hf j).le
    rcases he j hj with e | e
    · exact e.le
    · rw [hb _ _ e, hc _ _ e]
      exact lt.le
  have self : Pooled a a := fun _ _ e => e
  rcases diff.lt_or_gt with lt | gt
  · exact (strict tied self low lt).ne eq
  · exact (strict self tied (fun j hj => (low j hj).imp_left Eq.symm) gt).ne eq.symm

/-- For positive masses and a positive bidder count, a feasible monotone vector whose upper-tail
bound binds at each positive jump is extreme in (6.11). -/
theorem Quasi.extreme (h : Quasi n f a) (hf : ∀ t, 0 < f t) (hn : 0 < n) :
    a ∈ (region n f).extremePoints ℝ := by
  refine ⟨h.1, ?_⟩
  intro x hx y hy seg
  obtain ⟨u, v, hu, hv, one, eq⟩ := seg
  have atPoint (t : T) : u * x t + v * y t = a t := congrFun eq t
  apply h.unique hf
  · intro t ht
    have e := (atPoint t).trans ht
    by_contra ne
    exact (add_pos_of_pos_of_nonneg (mul_pos hu ((hx.1.1 t).lt_of_ne (Ne.symm ne)))
      (mul_nonneg hv.le (hy.1.1 t))).ne' e
  · have aux (i j : T) (ij : i ≤ j) (same : a i = a j) : x i = x j := by
      by_contra ne
      have k := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ((hx.2 ij).lt_of_ne ne) hu)
        (mul_le_mul_of_nonneg_left (hy.2 ij) hv.le)
      rw [atPoint, atPoint, same] at k
      exact lt_irrefl _ k
    intro i j e
    exact (le_total i j).elim (fun k => aux _ _ k e) (fun k => (aux _ _ k e.symm).symm)
  · intro r hr
    apply mul_left_cancel₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
    rw [h.2 r hr]
    apply tight_left hu hv one (hx.1.2 r) (hy.1.2 r)
    rw [← mass_mix, eq, h.2 r hr]

variable {I : Type} [Fintype I] [DecidableEq I] {F : Prior I T}

/-- Every highest-nonnegative-score lottery with nondecreasing scores and equal tie shares gives a
quasiefficient interim allocation under i.i.d. full-support draws. -/
theorem quasi_chances (law : Common F f) (i : I) (hw : Monotone w) :
    Quasi (Fintype.card I) f (chances F w i) := by
  refine ⟨⟨chances_relaxed law hw i, chances_monotone F hw i⟩, ?_⟩
  intro r hr
  have nonneg : 0 ≤ w r := le_of_not_gt fun neg => hr.1.ne' (none_below F i neg)
  apply tight_score_set law i
  intro t ht
  have le := hw (mem_tail.mp ht)
  refine ⟨nonneg.trans le, fun j hj => ?_⟩
  have lt := lt_of_not_ge (mt mem_tail.mpr hj)
  have ne : w j ≠ w r := fun eq => (hr.2 j lt).ne (pooled_interim F (fun _ => w) i j r eq)
  exact ((hw lt.le).lt_of_ne ne).trans_le le

/-- Priority zero is ineligible, so the object is withheld when every reported priority is zero. -/
def priority (a : T → ℝ) (t : T) := if 0 < a t then a t else -1

omit [Fintype T] in
/-- Replacing every nonpositive entry of a nondecreasing function on ordered types by −1 while
leaving positive entries unchanged preserves monotonicity. -/
theorem priority_mono (ha : Monotone a) : Monotone (priority a) := by
  intro i j h
  have := ha h
  unfold priority
  split_ifs <;> linarith

/-- Under i.i.d. full-support draws, ranking bidders by a quasiefficient vector, excluding zeros and
sharing highest ties equally recovers exactly that vector for every bidder. -/
theorem Quasi.realize (law : Common F f) (h : Quasi (Fintype.card I) f a) (i : I) :
    chances F (priority a) i = a := by
  let : Nonempty I := ⟨i⟩
  apply h.unique law.positive
  · intro t ht
    exact none_below F i (by simp [priority, ht])
  · intro j k e
    exact pooled_interim F (fun _ => priority a) i j k (by simp [priority, e])
  · intro r hr
    apply mul_left_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card I).ne'
    rw [h.2 r hr]
    apply tight_score_set law i
    intro t ht
    have le := h.1.2 (mem_tail.mp ht)
    have pos := hr.1.trans_le le
    rw [priority, ite_eq_left pos]
    refine ⟨pos.le, fun j hj => ?_⟩
    have lt := hr.2 j (lt_of_not_ge (mt mem_tail.mpr hj))
    unfold priority
    split <;> linarith

end
end Vohra.Polymatroid
