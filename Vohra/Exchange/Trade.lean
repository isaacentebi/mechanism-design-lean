module

public import Vohra.Exchange.Asymmetric

@[expose] public section

/-! Section 6.4.1. The seller initially owns the object. At reports (s,b),
x s b is the probability she gives it up and y s b the probability the buyer
gets it. With no disposal there is just one trade probability. -/

namespace Vohra.Exchange
open Finset
noncomputable section

abbrev Sheet (S B : Type) := S → B → ℝ

variable {S B : Type}

def Probability (x : Sheet S B) : Prop := ∀ s b, 0 ≤ x s b ∧ x s b ≤ 1

def Printed (x y : Sheet S B) : Prop :=
  Probability x ∧ Probability y ∧ ∀ s b, x s b + y s b ≤ 1

def Possible (x y : Sheet S B) : Prop :=
  ∀ s b, 0 ≤ y s b ∧ y s b ≤ x s b ∧ x s b ≤ 1

/-- When one seller owns one object and faces one buyer, lotteries over keeping, trading and
discarding the object can realize two probabilities at each pair of reports exactly when the
buyer’s chance of receiving it lies between zero and the seller’s chance of giving it up, which
cannot exceed one. -/
theorem possible_iff {x y : Sheet S B} :
    Possible x y ↔ ∃ keep trade discard : Sheet S B, ∀ s b,
      0 ≤ keep s b ∧ 0 ≤ trade s b ∧ 0 ≤ discard s b ∧
      keep s b + trade s b + discard s b = 1 ∧
      x s b = trade s b + discard s b ∧ y s b = trade s b := by
  constructor
  · intro h
    refine ⟨fun s b => 1 - x s b, y, fun s b => x s b - y s b, fun s b => ?_⟩
    obtain ⟨lo, mid, hi⟩ := h s b
    exact ⟨sub_nonneg.mpr hi, lo, sub_nonneg.mpr mid, by ring, by ring, rfl⟩
  · rintro ⟨keep, trade, discard, h⟩ s b
    obtain ⟨hk, ht, hd, total, hx, hy⟩ := h s b
    rw [hx, hy]
    exact ⟨ht, le_add_of_nonneg_right hd, by linarith⟩

theorem Probability.possible {x : Sheet S B} (h : Probability x) : Possible x x :=
  fun s b => ⟨(h s b).1, le_rfl, (h s b).2⟩

theorem Possible.bounds {x y : Sheet S B} (h : Possible x y) :
    Probability x ∧ Probability y :=
  ⟨fun s b => ⟨(h s b).1.trans (h s b).2.1, (h s b).2.2⟩,
   fun s b => ⟨(h s b).1, (h s b).2.1.trans (h s b).2.2⟩⟩

/-- When one seller owns one object and faces one buyer, lotteries over keeping and trading
without disposal can realize two probabilities at each pair of reports exactly when the seller’s
chance of giving it up and the buyer’s chance of receiving it are equal and lie between zero and
one. -/
theorem trade_iff {x y : Sheet S B} :
    (∃ keep trade : Sheet S B, ∀ s b,
      0 ≤ keep s b ∧ 0 ≤ trade s b ∧ keep s b + trade s b = 1 ∧
      x s b = trade s b ∧ y s b = trade s b) ↔ Probability x ∧ y = x := by
  constructor
  · rintro ⟨keep, trade, h⟩
    refine ⟨fun s b => ?_, funext fun s => funext fun b => ?_⟩
    · obtain ⟨hk, ht, total, hx, _⟩ := h s b
      rw [hx]
      exact ⟨ht, by linarith⟩
    · exact (h s b).2.2.2.2.trans (h s b).2.2.2.1.symm
  · rintro ⟨h, e⟩
    subst y
    exact ⟨fun s b => 1 - x s b, x, fun s b =>
      ⟨sub_nonneg.mpr (h s b).2, (h s b).1, sub_add_cancel _ _, rfl, rfl⟩⟩

/-- Every type listed in the support has positive probability. -/
structure Law (T : Type) [Fintype T] where
  mass : T → ℝ
  pos : ∀ t, 0 < mass t
  total : ∑ t, mass t = 1

variable [Fintype S] [Fintype B] (F : Law S) (G : Law B)

namespace Law

def mean (a : S → ℝ) : ℝ := ∑ s, F.mass s * a s

def rows (x : Sheet S B) (s : S) := G.mean (x s)

def cols (x : Sheet S B) (b : B) := F.mean (fun s => x s b)

def jointMean (x : Sheet S B) := ∑ s, ∑ b, F.mass s * G.mass b * x s b

@[simp] theorem mean_const (c : ℝ) : F.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, F.total, one_mul]

theorem mean_mono {a b : S → ℝ} (h : ∀ s, a s ≤ b s) : F.mean a ≤ F.mean b :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (F.pos s).le

theorem mean_nonneg {a : S → ℝ} (h : ∀ s, 0 ≤ a s) : 0 ≤ F.mean a :=
  sum_nonneg fun s _ => mul_nonneg (F.pos s).le (h s)

theorem mean_eq_iff {a b : S → ℝ} (h : ∀ s, a s ≤ b s) :
    F.mean a = F.mean b ↔ a = b := by
  refine ⟨fun e => funext fun s => ?_, fun e => by rw [e]⟩
  by_contra ne
  have lt : F.mean a < F.mean b :=
    sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (h t) (F.pos t).le)
      ⟨s, mem_univ _, mul_lt_mul_of_pos_left (lt_of_le_of_ne (h s) ne) (F.pos s)⟩
  exact lt.ne e

theorem mean_rows (x : Sheet S B) : F.mean (G.rows x) = F.jointMean G x := by
  simp only [mean, rows, jointMean, mul_sum, mul_assoc]

theorem mean_cols (x : Sheet S B) : G.mean (F.cols x) = F.jointMean G x := by
  simp only [mean, cols, jointMean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by ring

theorem jointMean_mono {x y : Sheet S B} (h : ∀ s b, x s b ≤ y s b) :
    F.jointMean G x ≤ F.jointMean G y := by
  rw [← mean_rows, ← mean_rows]
  exact F.mean_mono fun s => G.mean_mono (h s)

end Law

def TradeReduced (a : S → ℝ) (d : B → ℝ) : Prop :=
  ∃ x : Sheet S B, Probability x ∧ G.rows x = a ∧ F.cols x = d

def DisposalReduced (a : S → ℝ) (d : B → ℝ) : Prop :=
  ∃ x y : Sheet S B, Possible x y ∧ G.rows x = a ∧ F.cols y = d

/-- For independent full-support laws on finite seller and buyer types, a feasible rule with disposal gives up and delivers the same amount at every report exactly when the two unconditional probabilities are equal. -/
theorem conservation {x y : Sheet S B} (h : Possible x y) :
    F.mean (G.rows x) = G.mean (F.cols y) ↔ x = y := by
  rw [F.mean_cols, ← F.mean_rows, eq_comm, F.mean_eq_iff (a := G.rows y) (b := G.rows x) (fun s =>
    G.mean_mono fun b => (h s b).2.1)]
  refine ⟨fun e => funext fun s => ?_, fun e => by rw [e]⟩
  exact ((G.mean_eq_iff (fun b => (h s b).2.1)).mp (congrFun e s)).symm

/-- Under independent finite full-support laws, an interim sale schedule and an interim purchase schedule can come from one trade rule exactly when disposal is feasible and total expected sales equal total expected purchases. -/
theorem trade_balance {a : S → ℝ} {d : B → ℝ} :
    TradeReduced F G a d ↔ DisposalReduced F G a d ∧ F.mean a = G.mean d := by
  constructor
  · rintro ⟨x, h, rfl, rfl⟩
    exact ⟨⟨x, x, h.possible, rfl, rfl⟩, (conservation F G h.possible).mpr rfl⟩
  · rintro ⟨⟨x, y, h, rfl, rfl⟩, e⟩
    obtain rfl := (conservation F G h).mp e
    exact ⟨x, h.bounds.1, rfl, rfl⟩

end
end Vohra.Exchange
