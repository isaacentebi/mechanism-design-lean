module

public import Vohra.InterimProgram.Bills
public import Vohra.SymmetryLaw.Revenue

@[expose] public section

/-! Sections 6.1 and 6.2. Remove all transfers from the unknown allocation
lottery. A single draw is a complete feasible assignment for all reports. -/

namespace Vohra.InterimProgram
open IC Network SymmetryLaw Finset Function
attribute [local instance] Network.complete
noncomputable section

variable {I T A : Type}

abbrev Plan (I T A : Type) := Lottery ((I → T) → I → A)

def allocations (M : Mechanism I T A) : Plan I T A :=
  { M with draw := fun s r i => (M.draw s r i).1 }

def offer (L : Plan I T A) (p : I → T → ℝ) : Mechanism I T A :=
  { L with draw := fun s r i => (L.draw s r i, p i (r i)) }

def possible (K : Set (I → A)) (L : Plan I T A) := ∀ s r, L.draw s r ∈ K

/-- Adding a bill for each own report to a finite lottery over whole allocation rules
leaves the allocation at every draw and report profile unchanged. -/
@[simp] theorem allocations_offer (L : Plan I T A) (p : I → T → ℝ) :
    allocations (offer L p) = L := rfl

variable [Fintype I] [DecidableEq I]

def values (D : Lottery T) (v : T → A → ℝ) (L : Plan I T A) (i : I) : Table T ℝ :=
  fun t => atReport D (fun r j => L.expect (fun x => v t (x r j))) i

/-- With common independent finite type draws and private values, removing the charges from
a finite lottery over mechanisms preserves each expected gross value at every truth and report. -/
@[simp] theorem values_allocations (D : Lottery T) (v : T → A → ℝ) (M : Mechanism I T A) :
    values D v (allocations M) = gross D v M := rfl

/-- With common independent finite type draws and private values, billing each bidder by their
own report preserves all expected gross values from the original allocation lottery. -/
@[simp] theorem gross_offer (D : Lottery T) (v : T → A → ℝ) (L : Plan I T A)
    (p : I → T → ℝ) : gross D v (offer L p) = values D v L := rfl

/-- With independent draws from a common finite type lottery and bills depending only on
a bidder's own report, the interim charge is that bill even at reports of probability zero. -/
@[simp] theorem payment_offer (D : Lottery T) (L : Plan I T A) (p : I → T → ℝ) :
    payment D (offer L p) = p := by
  funext i t
  change (∑ r, (D.iid I).prob r * (∑ s, L.mass s *
    p i (update (D.draw ∘ r) i t i))) = p i t
  simp only [update_self, ← sum_mul, L.total, one_mul, Optimal.Prior.prob_sum]

def receipts (D : Lottery T) (p : I → T → ℝ) := ∑ i, D.expect (p i)

/-- With common independent finite type draws, the expected revenue of a finite allocation
lottery with own-report bills equals the sum of the bidders' expected bills. -/
@[simp] theorem revenue_offer (D : Lottery T) (L : Plan I T A) (p : I → T → ℝ) :
    revenue D (offer L p) = receipts D p := by
  rw [revenue_eq, payment_offer]
  rfl

omit [DecidableEq I] in
/-- For nonnegative probability weights on finitely many draw labels, increasing any bidder's
bill weakly at every type weakly increases total expected revenue. -/
theorem receipts_mono (D : Lottery T) {p q : I → T → ℝ} (h : ∀ i t, p i t ≤ q i t) :
    receipts D p ≤ receipts D q :=
  sum_le_sum fun i _ => sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (h i _) (D.pos s).le

omit [DecidableEq I] in
/-- When one schedule charges weakly more than another at every report, the two have equal
expected total receipts exactly when all bidders pay the same at every type the common finite
type lottery can draw. -/
theorem receipts_eq_iff (D : Lottery T) {p q : I → T → ℝ} (h : ∀ i t, p i t ≤ q i t) :
    receipts D p = receipts D q ↔ ∀ i s, p i (D.draw s) = q i (D.draw s) := by
  have le (i : I) (s : D.Seed) : D.mass s * p i (D.draw s) ≤ D.mass s * q i (D.draw s) :=
    mul_le_mul_of_nonneg_left (h i _) (D.pos s).le
  unfold receipts Lottery.expect
  rw [sum_eq_sum_iff_of_le (fun i _ => sum_le_sum (fun s _ => le i s))]
  constructor
  · intro he i s
    exact mul_left_cancel₀ (D.pos s).ne'
      ((sum_eq_sum_iff_of_le (fun s _ => le i s)).mp (he i (mem_univ i)) s (mem_univ s))
  · intro he i _
    exact sum_congr rfl fun s _ => congrArg (D.mass s * ·) (he i s)

end
end Vohra.InterimProgram
