module

public import Vohra.IrregularBudget.Law
public import Vohra.BudgetLimit.Program
public import Vohra.Continuous.Product
public import Vohra.PoolFeasible.All

@[expose] public section

/-! No monotonicity of virtual value is needed to interpret the LR
objective. A posted price evaluates the integral over any upper tail. -/

namespace Vohra.BudgetLimit.Irregular
open MeasureTheory Set intervalIntegral
noncomputable section

variable {F : Law} {r c b t : ℝ} {n : ℕ} {A : ℝ → ℝ}

def posted (r t : ℝ) : ℝ := if t < r then 0 else 1

theorem posted_honest (r : ℝ) : IC.HonestOn unit (posted r) (fun t => r * posted r t) := by
  intro t _ s _
  dsimp only [posted]
  split_ifs <;> linarith

/-- With one bidder the allocation in (6.30) is a posted price for any unit-interval law, independently of the pooling cutoff. -/
theorem chance_one (F : Law) (r c : ℝ) : chance F 1 r c = posted r := by
  funext t
  simp [chance,posted,pool]

/-- With one bidder and ordered cutoffs in the unit interval, the left side of (6.29) and the top envelope charge in (6.30) are both the lower cutoff. -/
theorem top_one (F : Law) (hr : 0 ≤ r) (hrc : r ≤ c) (hc : c ≤ 1) :
    price F 1 r c = r ∧ top (chance F 1 r c) = r := by
  rw [PoolFeasible.top_eq_price F Nat.one_pos hr hrc hc]
  simp [price,pool,smul_eq_mul]

private theorem weighted_posted {w : ℝ → ℝ} (hi : IntervalIntegrable w volume 0 1)
    (hr : r ∈ unit) :
    (∫ t in (0:ℝ)..1, w t * posted r t) = ∫ t in r..1, w t := by
  have int := Continuous.mul_mono_integrable zero_le_one hi (posted_honest r).monotone
  rw [split_int int hr.1 le_rfl hr.2 (fun t ht => by simp [posted,ht.2]),
    integral_same,zero_add]
  exact integral_congr_Ioo_of_le hr.2 fun t ht => by simp [posted,not_lt.mpr ht.1.le]

/-- For any unit-interval density positive almost everywhere, a posted price in the interval earns its price times the upper-tail probability, measured by virtual surplus. -/
theorem posted_revenue (hf : F.Positive) (hr : r ∈ unit) :
    revenue F (posted r) = r * (1 - F.cdf r) := by
  have bottom : r * posted r 0 = 0 := by
    rcases hr.1.eq_or_lt with h|h
    · simp [← h]
    simp [posted,h]
  have pay := F.expected_revenue hf (posted_honest r)
  rw [bottom,zero_mul,sub_zero,sub_zero] at pay
  calc
    _ = ∫ t in (0:ℝ)..1, F.pdf t * (F.virtual t * posted r t) :=
      intervalIntegral.integral_congr fun _ _ => mul_left_comm _ _ _
    _ = ∫ t in (0:ℝ)..1, F.pdf t * (r * posted r t) := pay.symm
    _ = ∫ t in (0:ℝ)..1, r * (F.pdf t * posted r t) :=
      intervalIntegral.integral_congr fun _ _ => mul_left_comm _ _ _
    _ = _ := by rw [intervalIntegral.integral_const_mul,weighted_posted F.integrable hr,upper_mass F hr]

private theorem weight_integrable (hf : F.Positive) :
    IntervalIntegrable (fun t => F.virtual t * F.pdf t) volume 0 1 := by
  simpa only [mul_comm] using (F.integrable_iff _).mp (F.virtual_integrable hf)

/-- With a unit-interval density positive almost everywhere, each upper tail contributes its cutoff times its probability to the integral of virtual value. -/
theorem tail_revenue (hf : F.Positive) (hc : c ∈ unit) :
    (∫ t in c..1, F.virtual t * F.pdf t) = c * (1 - F.cdf c) := by
  rw [← posted_revenue hf hc,revenue,← weighted_posted (weight_integrable hf) hc]
  exact intervalIntegral.integral_congr fun _ _ => mul_assoc _ _ _

theorem revenue_integrable (hf : F.Positive) (hm : MonotoneOn A unit) :
    IntervalIntegrable (fun t => F.virtual t * (F.pdf t * A t)) volume 0 1 := by
  simpa only [mul_assoc] using Continuous.mul_mono_integrable zero_le_one
    (weight_integrable hf) hm

/-- For finitely many independent draws from one density positive almost everywhere on [0,1] and
cutoffs 0 ≤ r ≤ c ≤ 1, nonnegative nondecreasing chances that vanish below r, stay constant from c,
meet every one-item upper-tail bound from r onward and exhaust the budget at the top give an LR
objective equal to expected virtual surplus per bidder even when virtual values fall. -/
theorem revenue_eq_objective (hf : F.Positive) (h : LR F n b r c A) :
    revenue F A = objective F r c A := by
  have hm : c ∈ unit := ⟨h.low.trans h.le,h.high⟩
  have tail : (∫ t in c..1, F.virtual t * (F.pdf t * A t)) =
      (∫ t in c..1, F.virtual t * F.pdf t) * A c := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h.high]
    intro t ht
    dsimp
    rw [h.flat t ht,mul_assoc]
  rw [revenue,split_int (revenue_integrable hf h.mono) h.low h.le h.high
    (fun t ht => by rw [h.zero t ht,mul_zero,mul_zero]),tail,tail_revenue hf hm,objective]
  ring

end
end Vohra.BudgetLimit.Irregular
