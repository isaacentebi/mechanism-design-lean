module

public import Vohra.Optimal.Discrete
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! Chapter 6.2. The expected-payment identity is a finite interchange of sums. -/

namespace Vohra.Optimal
open Finset IC
noncomputable section
variable {T A : Type} [LinearOrder T] [Fintype T]

def tailMass (f : T → ℝ) (s : T) : ℝ := ∑ t with s < t, f t

/-- For any allocation, real private values and real weights on a finite ordered type set, total
weighted envelope charges with zero rent at the bottom equal weighted gross value minus the sum of
each change in value from one type to the next at the lower type’s allocation times the weight of
all higher types (page 117). -/
theorem payment_identity (v : T → A → ℝ) (q : T → A) (f : T → ℝ) :
    ∑ t, f t * charge v q t =
      ∑ t, (f t * v t (q t) - tailMass f t * increment v q t) := by
  simp only [charge, mul_sub, sum_sub_distrib]
  congr 1
  simp only [rent, tailMass, sum_filter, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [sum_comm]

def linear (v : T → ℝ) (t : T) (x : ℝ) := v t * x

def virtual (f v : T → ℝ) (t : T) :=
  v t - (v (nextType t) - v t) * tailMass f t / f t

def price (v q : T → ℝ) : T → ℝ := charge (linear v) q

variable {v q f p : T → ℝ}

omit [Fintype T] in
theorem linear_dd (hv : StrictMono v) : IncreasingDifferences (linear v) := by
  intro s t hst a b hab
  exact linear_increasing (hv hst) hab

/-- For any quantities and private unit values on a finite ordered type set, the discrete envelope
charge with zero rent at the bottom equals the type’s unit value times its quantity minus the sum
over lower types of their quantities times the change in unit value from each to the next type (page
120). -/
theorem price_eq (v q : T → ℝ) (t : T) :
    price v q t = v t * q t - ∑ s with s < t, (v (nextType s) - v s) * q s := by
  simp [price, charge, rent, increment, linear, sub_mul]

theorem price_IC (hv : StrictMono v) (hq : Monotone q) :
    Honest (table (linear v) q) (price v q) := charge_honest (linear_dd hv) hq

theorem price_IR (hv : StrictMono v) (hq : ∀ t, 0 ≤ q t) :
    IR (table (linear v) q) (price v q) := by
  apply charge_IR
  intro t
  unfold increment linear
  rw [← sub_mul]
  exact mul_nonneg (sub_nonneg.mpr (hv.monotone (le_next t))) (hq t)

/-- For arbitrary quantities and private unit values on finitely many ordered types with positive
weights, the sum of weighted discrete envelope charges with zero rent at the bottom equals the sum
of weighted virtual values times quantities (Myerson’s identity). -/
theorem virtual_identity (hf : ∀ t, 0 < f t) (v q : T → ℝ) :
    ∑ t, f t * price v q t = ∑ t, f t * virtual f v t * q t := by
  rw [price, payment_identity]
  apply sum_congr rfl
  intro t _
  unfold virtual increment linear
  rw [mul_sub (f t), mul_div_cancel₀ _ (hf t).ne']
  ring

/-- With finite ordered types, positive weights, linear private value, quasilinear payoffs and outside option zero, truthful participation bounds weighted charges above by weighted virtual surplus. -/
theorem virtual_upper (hf : ∀ t, 0 < f t) (hp : Honest (table (linear v) q) p)
    (hr : IR (table (linear v) q) p) :
    ∑ t, f t * p t ≤ ∑ t, f t * virtual f v t * q t := by
  rw [← virtual_identity hf]
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (charge_upper hp hr t) (hf t).le

/-- For unit steps between successive supported values and positive type masses, a nonincreasing ratio of upper tail mass to own mass makes virtual value strictly increasing whenever values are strictly increasing. -/
theorem hazard_regular (_hf : ∀ t, 0 < f t) (hv : StrictMono v)
    (hstep : ∀ s, s < nextType s → v (nextType s) - v s = 1)
    (h : Antitone (fun s => tailMass f s / f s)) : StrictMono (virtual f v) := by
  have he (s : T) : virtual f v s = v s - tailMass f s / f s := by
    rcases (le_next s).eq_or_lt with he | hs
    · have h0 : tailMass f s = 0 := by
        apply sum_eq_zero
        intro j hj
        exact ((lt_next (mem_filter.mp hj).2).ne he).elim
      simp [virtual, h0]
    simp [virtual, hstep s hs]
  intro s t hst
  rw [he, he]
  linarith [hv hst, h hst.le]

end
end Vohra.Optimal
