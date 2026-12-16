module

public import Vohra.IC.Ordered
public import Mathlib.Order.SuccPred.Basic

@[expose] public section

/-! Chapter 6.2. Successors are in the finite support, so gaps between
consecutive values need not have unit length. The bottom rent is set to zero.
This is the counterpart of including the book's dummy outside option. -/

namespace Vohra.Optimal
open Finset IC
noncomputable section
variable {T A : Type} [LinearOrder T] [Fintype T]

/-- Next supported type, with the largest type fixed. -/
def nextType (t : T) : T :=
  letI : SuccOrder T := SuccOrder.ofLinearWellFoundedLT T
  Order.succ t

theorem le_next (t : T) : t ≤ nextType t := by
  let : SuccOrder T := SuccOrder.ofLinearWellFoundedLT T
  exact Order.le_succ t

theorem next_le {s t : T} (hst : s < t) : nextType s ≤ t := by
  let : SuccOrder T := SuccOrder.ofLinearWellFoundedLT T
  exact Order.succ_le_of_lt hst

theorem lt_next {s t : T} (hst : s < t) : s < nextType s := by
  let : SuccOrder T := SuccOrder.ofLinearWellFoundedLT T
  exact Order.lt_succ_of_not_isMax (not_isMax_of_lt hst)

def Adjacent (U : Table T ℝ) (p : T → ℝ) : Prop :=
  ∀ s, (U (nextType s) s - p s ≤ U (nextType s) (nextType s) - p (nextType s)) ∧
       (U s (nextType s) - p (nextType s) ≤ U s s - p s)

def increment (v : T → A → ℝ) (q : T → A) (s : T) : ℝ :=
  v (nextType s) (q s) - v s (q s)

def rent (v : T → A → ℝ) (q : T → A) (t : T) : ℝ :=
  ∑ s with s < t, increment v q s

def charge (v : T → A → ℝ) (q : T → A) (t : T) : ℝ :=
  v t (q t) - rent v q t

theorem rent_next (v : T → A → ℝ) (q : T → A) (s : T) :
    rent v q (nextType s) = rent v q s + increment v q s := by
  rcases (le_next s).eq_or_lt with he | h
  · simp [increment, ← he]
  have hi : univ.filter (fun t => t < nextType s) = insert s (univ.filter (fun t => t < s)) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro ht
      rcases lt_trichotomy t s with hlt | he | hgt
      · exact .inr hlt
      · exact .inl he
      exact (not_lt.mpr (next_le hgt) ht).elim
    · rintro (rfl | hlt)
      · exact h
      exact hlt.trans h
  unfold rent
  rw [hi, sum_insert (by simp), add_comm]

/-- Equation 6.2. For any finite ordered type support and any private value and allocation functions, the zero-bottom-rent price rises between neighbors by exactly the higher type’s value increase for that allocation change. -/
theorem charge_step (v : T → A → ℝ) (q : T → A) (s : T) :
    charge v q (nextType s) - charge v q s =
      v (nextType s) (q (nextType s)) - v (nextType s) (q s) := by
  unfold charge
  rw [rent_next, increment]
  ring

theorem charge_IR {v : T → A → ℝ} {q : T → A} (h : ∀ t, 0 ≤ increment v q t) :
    IR (table v q) (charge v q) := by
  intro t
  simp only [table, charge, sub_sub_cancel]
  exact sum_nonneg fun s _ => h s

variable {v : T → A → ℝ} {q : T → A} {p : T → ℝ}

theorem charge_upper (hp : Honest (table v q) p) (hr : IR (table v q) p) (t : T) :
    p t ≤ charge v q t := by
  have step (s : T) (hst : s ≤ t) (h : p s ≤ charge v q s) : p t ≤ charge v q t := by
    induction s using WellFoundedGT.induction with
    | ind s ih =>
      rcases hst.eq_or_lt with rfl | hs
      · exact h
      apply ih _ (lt_next hs) (next_le hs)
      have hh := hp (nextType s) s
      unfold table at hh
      linarith [charge_step v q s]
  let a := univ.min' (show (univ : Finset T).Nonempty from ⟨t,mem_univ _⟩)
  have ha (s : T) : a ≤ s := min'_le _ _ (mem_univ s)
  apply step a (ha t)
  have hz : rent v q a = 0 := by
    apply sum_eq_zero
    intro s hs
    exact (not_lt.mpr (ha s) (mem_filter.mp hs).2).elim
  have := hr a
  unfold table at this
  rw [charge, hz]
  linarith

variable [LinearOrder A]

theorem adjacent_monotone (h : IncreasingDifferences v) (hp : Adjacent (table v q) p) :
    Monotone q := by
  intro s t hst
  induction s using WellFoundedGT.induction with
  | ind s ih =>
    rcases hst.eq_or_lt with rfl | hs
    · exact le_rfl
    apply le_trans _ (ih _ (lt_next hs) (next_le hs))
    by_contra! hgt
    obtain ⟨hd,hu⟩ := hp s
    unfold table at hd hu
    linarith [h (lt_next hs) hgt]

/-- 6.2.2. For finite linearly ordered types, ordered allocations, strict increasing differences and quasilinear private values, checking both directions between consecutive reports is equivalent to checking all reports. -/
theorem adjacent_iff (h : IncreasingDifferences v) :
    Adjacent (table v q) p ↔ Honest (table v q) p := by
  refine ⟨fun hp => ?_, fun hp s => ⟨hp _ _, hp _ _⟩⟩
  have hm := adjacent_monotone h hp
  have bounds (t s : T) (hst : s ≤ t) :
      v s (q t) - v s (q s) ≤ p t - p s ∧ p t - p s ≤ v t (q t) - v t (q s) := by
    induction s using WellFoundedGT.induction with
    | ind s ih =>
      rcases hst.eq_or_lt with rfl | hs
      · simp
      obtain ⟨hl,hr⟩ := ih _ (lt_next hs) (next_le hs)
      obtain ⟨hd,hu⟩ := hp s
      unfold table at hd hu
      constructor
      · linarith [h.weak (le_next s) (hm (next_le hs))]
      · linarith [h.weak (next_le hs) (hm (le_next s))]
  intro t s
  unfold table
  rcases le_total s t with hs | hs
  · linarith [(bounds t s hs).2]
  · linarith [(bounds s t hs).1]

/-- 6.2.3. On finite ordered types with private values, quasilinear payoffs and strict increasing differences, the zero-bottom-rent price makes every nondecreasing allocation truthful. -/
theorem charge_honest (h : IncreasingDifferences v) (hm : Monotone q) :
    Honest (table v q) (charge v q) := by
  apply (adjacent_iff h).mp
  intro s
  unfold table
  have hh := h.weak (le_next s) (hm (le_next s))
  constructor <;> linarith [charge_step v q s]

/-- 6.2.4. With finite ordered private types, positive type weights, quasilinear utility, strict increasing differences, a monotone allocation and nonnegative value increments, every revenue-maximizing truthful price with zero outside option equals the zero-bottom-rent price. -/
theorem binding (h : IncreasingDifferences v) (hm : Monotone q)
    (hi : ∀ t, 0 ≤ increment v q t) {f : T → ℝ} (hf : ∀ t, 0 < f t)
    (hp : Honest (table v q) p) (hr : IR (table v q) p)
    (opt : ∀ r, Honest (table v q) r → IR (table v q) r → ∑ t, f t * r t ≤ ∑ t, f t * p t) :
    p = charge v q := by
  funext t
  apply le_antisymm (charge_upper hp hr t)
  by_contra! ht
  have hlt : ∑ t, f t * p t < ∑ t, f t * charge v q t := by
    apply sum_lt_sum
    · exact fun i _ => mul_le_mul_of_nonneg_left (charge_upper hp hr i) (hf i).le
    exact ⟨t, mem_univ _, mul_lt_mul_of_pos_left ht (hf t)⟩
  exact (not_lt.mpr (opt _ (charge_honest h hm) (charge_IR hi))) hlt

end
end Vohra.Optimal
