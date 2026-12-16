module

public import Vohra.Budget.Program
public import Vohra.LP.Duality

@[expose] public section

/-! A dual for the whole BOPT, without guessing which type hits the
budget first. The nonnegative variables are successive increases in
winning probability. One unit of increase at t costs v t at the top
and brings in v t times the probability of reaching t. -/

namespace Vohra.Budget
open Finset Optimal Border
noncomputable section

variable {T : Type} [Fintype T] [LinearOrder T] {f v q : T → ℝ} {n : ℕ} {b η : ℝ}

def survival (f : T → ℝ) (i : T) := ∑ j ∈ tail i, f j

theorem survival_pos (hf : ∀ i, 0 < f i) (i : T) : 0 < survival f i :=
  sum_pos (fun j _ => hf j) ⟨i, mem_tail.mpr le_rfl⟩

theorem survival_le (hf : ∀ i, 0 < f i) (total : ∑ i, f i = 1) (i : T) :
    survival f i ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => (hf j).le)).trans_eq total

theorem survival_split (f : T → ℝ) (i : T) : survival f i = f i + tailMass f i := by
  have e : tail i = insert i (univ.filter fun j => i < j) := by
    ext j
    simp [le_iff_eq_or_lt, eq_comm]
  rw [survival, e, sum_insert (by simp), tailMass]

theorem survival_next (f : T → ℝ) {i : T} (h : i < nextType i) :
    survival f (nextType i) = tailMass f i := by
  have e : tail (nextType i) = univ.filter fun j => i < j := by
    ext j
    simp only [mem_tail, mem_filter, mem_univ, true_and]
    exact ⟨fun l => h.trans_le l, next_le⟩
  rw [survival, e, tailMass]

theorem no_tail (f : T → ℝ) {i : T} (h : ¬ i < nextType i) : tailMass f i = 0 :=
  sum_eq_zero fun _ hj => (h (lt_next (mem_filter.mp hj).2)).elim

/-- On any finite ordered support of positive masses, a pool starting at a type has total virtual weight equal to that type’s value times the whole pool’s mass. -/
theorem pooled_value (hf : ∀ i, 0 < f i) (v : T → ℝ) (i : T) :
    ∑ j ∈ tail i, f j * virtual f v j = v i * survival f i := by
  let R t := v t * survival f t
  change _ = R i
  rw [← drop_total R i]
  apply sum_congr rfl
  intro t _
  rw [virtual, mul_sub, mul_div_cancel₀ _ (hf t).ne', drop]
  unfold R
  rw [survival_split]
  split
  · rename_i h
    rw [survival_next f h]
    ring
  · rename_i h
    rw [no_tail f h]
    ring

theorem by_increments (f w q : T → ℝ) :
    payoff f w q = ∑ t, rise q t * ∑ j ∈ tail t, f j * w j := by
  rw [← parts q (fun j => f j * w j)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem revenue_steps (hf : ∀ i, 0 < f i) (v q : T → ℝ) :
    payoff f (virtual f v) q = ∑ t, v t * survival f t * rise q t := by
  rw [by_increments]
  apply sum_congr rfl
  intro t _
  rw [pooled_value hf, mul_comm]

def net (f v : T → ℝ) (η : ℝ) (i : T) := v i * (survival f i - η)

def adjusted (f v : T → ℝ) (η : ℝ) (q : T → ℝ) :=
  payoff f (virtual f v) q - η * bill v q

/-- For finitely many ordered types with positive masses, adjusted revenue is the sum of each
allocation increment multiplied by the type’s value and by its upper-tail mass less the multiplier. -/
theorem adjusted_steps (hf : ∀ i, 0 < f i) (v q : T → ℝ) (η : ℝ) :
    adjusted f v η q = ∑ i, rise q i * net f v η i := by
  rw [adjusted, revenue_steps hf, bill, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by unfold net; ring

theorem revenue_le_bill (hf : ∀ i, 0 < f i) (total : ∑ i, f i = 1)
    (pos : ∀ t, 0 < v t) (nn : ∀ t, 0 ≤ q t) (mono : Monotone q) :
    payoff f (virtual f v) q ≤ bill v q := by
  rw [revenue_steps hf, bill]
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (pos t).le (survival_le hf total t)) (rise_nn nn mono t)

structure Support (n : ℕ) (f v : T → ℝ) (b η : ℝ) (q : T → ℝ) : Prop where
  feasible : BOPT n f v b q
  nonneg : 0 ≤ η
  bounded : η ≤ 1
  tight : η * (b - bill v q) = 0
  best : ∀ a, Relaxed n f a → Monotone a → adjusted f v η a ≤ adjusted f v η q

private def rows (n : ℕ) (f v : T → ℝ) : Option T → T → ℝ
  | none => v
  | some r => fun j => (n : ℝ) * survival f (max r j)

private def limits (n : ℕ) (f : T → ℝ) (b : ℝ) : Option T → ℝ
  | none => b
  | some r => 1 - (outside f (tail r))^n

private def returns (f v : T → ℝ) (i : T) := v i * survival f i

private theorem row_value (n : ℕ) (f v d : T → ℝ) (r : T) :
    ∑ j, rows n f v (some r) j * d j = (n : ℝ) * mass f (cumul d) (tail r) := by
  have e : mass f (cumul d) (tail r) = ∑ t, cumul d t * (if r ≤ t then f t else 0) := by
    simp [mass, tail, sum_filter, mul_comm]
  rw [e, parts (cumul d) (fun t => if r ≤ t then f t else 0), rise_cumul, mul_sum]
  apply sum_congr rfl
  intro j _
  have split : (∑ t ∈ tail j, if r ≤ t then f t else 0) = survival f (max r j) := by
    rw [← sum_filter]
    congr 1
    ext t
    simp [and_comm]
  rw [split, rows]
  ring

private theorem primal_iff {d : T → ℝ} :
    LP.Primal (rows n f v) (limits n f b) d ↔
      Relaxed n f (cumul d) ∧ Monotone (cumul d) ∧ bill v (cumul d) ≤ b := by
  have bill' : ∑ j, rows n f v none j * d j = bill v (cumul d) := by
    rw [bill, rise_cumul]; rfl
  constructor
  · rintro ⟨nn, h⟩
    refine ⟨⟨fun t => sum_nonneg fun j _ => nn j, fun r => ?_⟩, cumul_mono nn,
      bill'.symm.trans_le (h none)⟩
    exact (row_value n f v d r).symm.trans_le (h (some r))
  · rintro ⟨ha, hm, hb⟩
    refine ⟨fun j => ?_, ?_⟩
    · have h := rise_nn ha.1 hm j
      rwa [rise_cumul] at h
    rintro (_|r)
    · exact bill'.trans_le hb
    exact (row_value n f v d r).trans_le (ha.2 r)

private theorem ready (n : ℕ) (v : T → ℝ) (hf : ∀ i, 0 < f i) (total : ∑ i, f i = 1)
    (hb : 0 ≤ b) : LP.Primal (rows n f v) (limits n f b) 0 := by
  refine ⟨le_rfl, fun i => ?_⟩
  simp only [Pi.zero_apply, mul_zero, sum_const_zero]
  cases i with
  | none => exact hb
  | some r =>
    have hn : 0 ≤ outside f (tail r) := sum_nonneg fun i _ => (hf i).le
    have hu : outside f (tail r) ≤ 1 := (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun j _ _ => (hf j).le)).trans_eq total
    exact sub_nonneg.mpr (pow_le_one₀ hn hu)

private theorem dual_ready (n : ℕ) (hf : ∀ i, 0 < f i) (total : ∑ i, f i = 1)
    (pos : ∀ t, 0 < v t) :
    ∃ y, LP.Dual (rows n f v) (returns f v) y := by
  refine ⟨fun i => if i = none then 1 else 0, fun i => ?_, fun j => ?_⟩
  · simp only [Pi.zero_apply]
    split <;> norm_num
  simpa [rows, returns] using mul_le_of_le_one_right (pos j).le (survival_le hf total j)

private theorem target (hf : ∀ i, 0 < f i) (v d : T → ℝ) :
    LP.dot (returns f v) d = payoff f (virtual f v) (cumul d) := by
  rw [revenue_steps hf, rise_cumul]
  rfl

variable [Nonempty T]

/-- For any finite bidder count, a nonempty finite list of strictly increasing positive values with
positive probabilities totaling one and a nonnegative budget, a BOPT optimum exists that also
maximizes revenue minus a multiple of the top charge when the cap is removed, with the multiplier in
[0,1] and zero if the cap is slack. -/
theorem support_exists (n : ℕ) (hf : ∀ i, 0 < f i) (total : ∑ i, f i = 1)
    (hv : StrictMono v) (pos : ∀ t, 0 < v t) (hb : 0 ≤ b) :
    ∃ q η, Support n f v b η q := by
  obtain ⟨d, y, hd, hy, eq⟩ := LP.strong ⟨_, ready n v hf total hb⟩ (dual_ready n hf total pos)
  obtain ⟨ha, hm, hi⟩ := primal_iff.mp hd
  let q := cumul d
  let η := y none
  have hη : 0 ≤ η := hy.1 none
  have feas : BOPT n f v b q := ⟨ha, hm, (bill_iff pos hv hm).mp hi⟩
  rw [target hf, LP.dot, Fintype.sum_option] at eq
  have cmp (a : T → ℝ) (h : Relaxed n f a) (mono : Monotone a) :
      adjusted f v η a ≤ payoff f (virtual f v) q - η * b := by
    have pr : LP.Primal (rows n f v) (limits n f (bill v a)) (rise a) := by
      rw [primal_iff, cumul_rise]
      exact ⟨h, mono, le_rfl⟩
    have e := LP.weak pr hy
    rw [target hf, cumul_rise, LP.dot, Fintype.sum_option] at e
    unfold adjusted q η
    simp only [limits] at eq e
    linarith
  have bound : 0 ≤ payoff f (virtual f v) q - η * b := by
    obtain ⟨a, m, _⟩ := primal_iff.mp (ready n v hf total hb)
    have e := cmp _ a m
    rw [adjusted, bill, rise_cumul] at e
    simpa [payoff, cumul] using e
  have rev : payoff f (virtual f v) q ≤ b :=
    (revenue_le_bill hf total pos ha.1 hm).trans hi
  by_cases le : η ≤ 1
  · have tight : η * (b - bill v q) = 0 := by
      have self := cmp q ha hm
      unfold adjusted at self
      exact le_antisymm (by linarith) (mul_nonneg hη (sub_nonneg.mpr hi))
    refine ⟨q, η, feas, hη, le, tight, fun a h mono => ?_⟩
    unfold adjusted
    linarith [show payoff f (virtual f v) a - η * bill v a ≤
      payoff f (virtual f v) q - η * b from cmp a h mono]
  have zero : b = 0 := by
    by_contra hb'
    linarith [mul_lt_mul_of_pos_right (lt_of_not_ge le) (hb.lt_of_ne (Ne.symm hb'))]
  have b0 : 0 ≤ bill v q :=
    sum_nonneg fun i _ => mul_nonneg (pos i).le (rise_nn ha.1 hm i)
  change bill v q ≤ b at hi
  rw [zero] at bound hi
  refine ⟨q, 1, feas, zero_le_one, le_rfl, by rw [zero, le_antisymm hi b0]; ring, ?_⟩
  intro a h mono
  unfold adjusted
  linarith [revenue_le_bill hf total pos h.1 mono]

theorem Support.solves (pos : ∀ t, 0 < v t) (hv : StrictMono v)
    (h : Support n f v b η q) : Solves n f v b q := by
  refine ⟨h.feasible, fun a ha => ?_⟩
  have cmp := h.best a ha.relaxed ha.mono
  unfold adjusted at cmp
  linarith [h.tight, mul_le_mul_of_nonneg_left ((bill_iff pos hv ha.mono).mpr ha.cap) h.nonneg]

/-- For any finite bidder count and finite list of strictly increasing positive values with positive
probabilities totaling one, nonnegative nondecreasing chances meeting the one-item upper-tail bounds
and a nonnegative budget on normalized charges solve BOPT exactly when removing only the cap makes
them maximize revenue minus a multiple of the top charge for some multiplier in [0,1] that vanishes
if the cap is slack. -/
theorem solves_iff (hf : ∀ i, 0 < f i) (total : ∑ i, f i = 1)
    (hv : StrictMono v) (pos : ∀ t, 0 < v t) (hb : 0 ≤ b) :
    Solves n f v b q ↔ ∃ η, Support n f v b η q := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.solves pos hv⟩
  obtain ⟨a, η, s⟩ := support_exists n hf total hv pos hb
  have lower := h.2 a s.feasible
  have hi := (bill_iff pos hv h.1.mono).mpr h.1.cap
  have nz := mul_nonneg s.nonneg (sub_nonneg.mpr hi)
  have cmp := s.best q h.1.relaxed h.1.mono
  unfold adjusted at cmp
  refine ⟨η, h.1, s.nonneg, s.bounded, le_antisymm (by linarith [s.tight]) nz, ?_⟩
  intro x hx mono
  apply (s.best x hx mono).trans
  unfold adjusted
  linarith [s.tight]

end
end Vohra.Budget
