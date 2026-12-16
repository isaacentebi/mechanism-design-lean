module

public import Vohra.BudgetLimit.Bound
public import Vohra.CutoffExistence.All

@[expose] public section

/-! The continuous interim program LR on p. 139. We make the zero
allocation below the reserve explicit and let the rival choose its
own two cutoffs. The rank constraint below the reserve is redundant. -/

namespace Vohra.BudgetLimit
open MeasureTheory Set intervalIntegral
noncomputable section

variable {F : Law} {r c b : ℝ} {n : ℕ} {A : ℝ → ℝ}

structure LR (F : Law) (n : ℕ) (b r c : ℝ) (A : ℝ → ℝ) : Prop where
  low : 0 ≤ r
  le : r ≤ c
  high : c ≤ 1
  mono : MonotoneOn A unit
  nn : ∀ t ∈ unit, 0 ≤ A t
  zero : ∀ t ∈ Ico (0:ℝ) r, A t = 0
  flat : ∀ t ∈ Icc c 1, A t = A c
  budget : c * A c - (∫ t in r..c, A t) = b
  tails : ∀ s ∈ Icc r 1, (n:ℝ) * mass F A s ≤ 1 - F.cdf s ^ n

def objective (F : Law) (r c : ℝ) (A : ℝ → ℝ) :=
  A c * (1 - F.cdf c) * c + ∫ t in r..c, F.virtual t * (F.pdf t * A t)

theorem split_int {f : ℝ → ℝ} (int : IntervalIntegrable f volume 0 1)
    (hr : 0 ≤ r) (hrc : r ≤ c) (hc : c ≤ 1) (zero : ∀ t ∈ Ico (0:ℝ) r, f t = 0) :
    (∫ t in (0:ℝ)..1, f t) = (∫ t in r..c, f t) + ∫ t in c..1, f t := by
  have rmem : r ∈ unit := ⟨hr,hrc.trans hc⟩
  have cmem : c ∈ unit := ⟨hr.trans hrc,hc⟩
  have h : (Ioo (0:ℝ) r).EqOn f (fun _ => 0) := fun _ ht => zero _ ⟨ht.1.le,ht.2⟩
  rw [← integral_add_adjacent_intervals
    (restrict_int int (left_mem_Icc.mpr zero_le_one) cmem)
    (restrict_int int cmem (right_mem_Icc.mpr zero_le_one)),
    ← integral_add_adjacent_intervals
    (restrict_int int (left_mem_Icc.mpr zero_le_one) rmem) (restrict_int int rmem cmem),
    integral_congr_Ioo_of_le hr h]
  simp

namespace LR

/-- For any allocation satisfying the continuous program LR, the allocation at one minus its
integral over [0,1] equals the budget. -/
theorem top_eq (p : LR F n b r c A) : top A = b := by
  have eq : (∫ t in c..1, A t) = (1 - c) * A c := by
    rw [integral_congr_Ioo_of_le p.high
      (show (Ioo c 1).EqOn A (fun _ => A c) from fun t ht => p.flat t (Ioo_subset_Icc_self ht)),
      intervalIntegral.integral_const, smul_eq_mul]
  rw [top, p.flat 1 (right_mem_Icc.mpr p.high), split_int
    (Vohra.Continuous.integrable_mono zero_le_one p.mono) p.low p.le p.high p.zero, eq]
  linarith only [p.budget]

/-- For finitely many independent draws from one density on [0,1] and cutoffs 0 ≤ r ≤ c ≤ 1,
nonnegative nondecreasing chances that vanish below r, stay constant from c and exhaust the budget
at the top meet every one-item supply bound if they meet the upper-tail bounds from r onward. -/
theorem feasible (p : LR F n b r c A) : Feasible F n b A := by
  refine ⟨p.nn,p.mono,p.top_eq.le,?_⟩
  intro s hs
  rcases le_total r s with h|h
  · exact p.tails s ⟨h,hs.2⟩
  have rm : r ∈ unit := ⟨p.low,p.le.trans p.high⟩
  have int := Vohra.Continuous.mul_mono_integrable zero_le_one F.integrable p.mono
  have z : (Ioo s r).EqOn (fun t => F.pdf t * A t) (fun _ => 0) := by
    intro t ht
    dsimp
    rw [p.zero t ⟨hs.1.trans ht.1.le,ht.2⟩, mul_zero]
  have e : mass F A s = mass F A r := by
    rw [mass, mass, ← integral_add_adjacent_intervals (restrict_int int hs rm)
      (restrict_int int rm (right_mem_Icc.mpr zero_le_one)), integral_congr_Ioo_of_le h z]
    simp
  have cdf : F.cdf s ≤ F.cdf r := by
    have nonneg := intervalIntegral.integral_nonneg (μ := volume) h
      (fun t ht => F.nonneg t ⟨hs.1.trans ht.1,ht.2.trans rm.2⟩)
    have add := integral_add_adjacent_intervals
      (restrict_int F.integrable (left_mem_Icc.mpr zero_le_one) hs) (restrict_int F.integrable hs rm)
    unfold Vohra.Continuous.Law.cdf
    linarith only [nonneg, add]
  rw [e]
  exact (p.tails r (left_mem_Icc.mpr rm.2)).trans (sub_le_sub_left
    (pow_le_pow_left₀ (cdf_bounds F hs).1 cdf n) 1)

/-- For finitely many independent draws from one continuous strictly positive density on [0,1] with
strictly increasing virtual values and cutoffs 0 ≤ r ≤ c ≤ 1, the LR objective equals expected
virtual surplus per bidder for nonnegative nondecreasing chances that vanish below r, stay constant
from c, exhaust the budget at the top and meet every one-item upper-tail bound from r onward. -/
theorem revenue_eq (p : LR F n b r c A) (h : Regular F) :
    revenue F A = objective F r c A := by
  have m : c ∈ unit := ⟨p.low.trans p.le,p.high⟩
  have int := (Vohra.Continuous.mul_mono_integrable zero_le_one F.integrable
    p.mono).continuousOn_mul (g := F.virtual) (by rw [uIcc_of_le zero_le_one]; exact h.virt_cont)
  have tail : (∫ t in c..1, F.virtual t * (F.pdf t * A t)) =
      (∫ t in c..1, F.virtual t * F.pdf t) * A c := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le p.high]
    intro t ht
    dsimp
    rw [p.flat t ht,mul_assoc]
  rw [revenue, split_int int p.low p.le p.high (by
    intro t ht
    rw [p.zero t ht, mul_zero, mul_zero]), tail, h.tail_revenue m, objective]
  ring

end LR
end
end Vohra.BudgetLimit
