module

public import Vohra.BudgetLimit.Score
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

@[expose] public section

/-! A direct comparison with every monotone rival. Only the upper-tail
supply constraints between the two cutoffs receive positive weight. -/

namespace Vohra.BudgetLimit
open MeasureTheory Set
noncomputable section

variable {F : Law} {c : ℝ} {A B : ℝ → ℝ}

def gap (F : Law) (A B : ℝ → ℝ) (t : ℝ) := F.pdf t * A t - F.pdf t * B t

theorem gap_int (F : Law) (ma : MonotoneOn A unit) (mb : MonotoneOn B unit) :
    IntervalIntegrable (gap F A B) volume 0 1 :=
  (Vohra.Continuous.mul_mono_integrable zero_le_one F.integrable ma).sub
    (Vohra.Continuous.mul_mono_integrable zero_le_one F.integrable mb)

theorem tail_gap (F : Law) (ma : MonotoneOn A unit) (mb : MonotoneOn B unit)
    {s : ℝ} (hs : s ∈ unit) :
    (∫ t in s..1, gap F A B t) = mass F A s - mass F B s :=
  intervalIntegral.integral_sub
    (restrict_int (Vohra.Continuous.mul_mono_integrable zero_le_one F.integrable ma)
      hs (right_mem_Icc.mpr zero_le_one))
    (restrict_int (Vohra.Continuous.mul_mono_integrable zero_le_one F.integrable mb)
      hs (right_mem_Icc.mpr zero_le_one))

namespace Regular

theorem weighted (h : Regular F) (c : ℝ) (ma : MonotoneOn A unit) :
    (∫ t in (0:ℝ)..1, score F c t * (F.pdf t * A t)) =
      revenue F A + eta F c * (∫ t in (0:ℝ)..1, A t) := by
  have int := (Vohra.Continuous.mul_mono_integrable zero_le_one F.integrable ma).continuousOn_mul
    (g := F.virtual) (by rw [uIcc_of_le zero_le_one]; exact h.virt_cont)
  have he : (∫ t in (0:ℝ)..1, score F c t * (F.pdf t * A t)) =
      ∫ t in (0:ℝ)..1, F.virtual t * (F.pdf t * A t) + eta F c * A t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    rw [← mul_assoc, h.score_density c ht]
    ring
  rw [he, intervalIntegral.integral_add int
    ((Vohra.Continuous.integrable_mono zero_le_one ma).const_mul _),
    intervalIntegral.integral_const_mul, revenue]

/-- For two nondecreasing allocations under a positive continuous density on [0,1] with strictly
increasing virtual values, the revenue gap less the multiplier times the top charge gap equals
the expected product of the adjusted score and the allocation gap less the multiplier times
the allocation gap at one. -/
theorem weighted_gap (h : Regular F) (c : ℝ) (ma : MonotoneOn A unit)
    (mb : MonotoneOn B unit) :
    (∫ t in (0:ℝ)..1, score F c t * gap F A B t) - eta F c * (A 1 - B 1) =
      (revenue F A - eta F c * top A) - (revenue F B - eta F c * top B) := by
  have sc : ContinuousOn (score F c) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact h.score_cont c
  simp only [gap, mul_sub]
  rw [intervalIntegral.integral_sub
    ((Vohra.Continuous.mul_mono_integrable zero_le_one F.integrable ma).continuousOn_mul sc)
    ((Vohra.Continuous.mul_mono_integrable zero_le_one F.integrable mb).continuousOn_mul sc),
    h.weighted c ma, h.weighted c mb, top, top]
  ring

/-- Above the pooling cutoff, the adjusted score advantage of a
constant allocation over a nondecreasing rival, after subtracting the
cutoff score, covers the multiplier times their difference at one. -/
theorem above (h : Regular F) (hc : c ∈ unit) (ma : MonotoneOn A unit)
    (mb : MonotoneOn B unit) (flat : ∀ t ∈ Icc c 1, A t = A 1) :
    score F c c * (∫ t in c..1, gap F A B t) + eta F c * (A 1 - B 1) ≤
      ∫ t in c..1, score F c t * gap F A B t := by
  have sub : Icc c 1 ⊆ unit := Icc_subset_Icc hc.1 le_rfl
  have hg := restrict_int (gap_int F ma mb) hc (right_mem_Icc.mpr zero_le_one)
  have sc : ContinuousOn (score F c) (uIcc c 1) := by
    rw [uIcc_of_le hc.2]
    exact (h.score_cont c).mono sub
  have hp := restrict_int F.integrable hc (right_mem_Icc.mpr zero_le_one)
  have het : IntervalIntegrable (fun t => (score F c t - score F c c) * F.pdf t *
      (A 1 - B 1)) volume c 1 :=
    (hp.continuousOn_mul (sc.sub (continuousOn_const (c := score F c c)))).mul_const _
  have sum := (hg.const_mul (score F c c)).add het
  have le : (∫ t in c..1, score F c c * gap F A B t +
      (score F c t - score F c c) * F.pdf t * (A 1 - B 1)) ≤
      ∫ t in c..1, score F c t * gap F A B t := by
    apply intervalIntegral.integral_mono_on hc.2 sum (hg.continuousOn_mul sc)
    intro t ht
    have ne : 0 ≤ score F c t - score F c c := by
      rcases ht.1.eq_or_lt with he|hl
      · simp [he]
      exact sub_nonneg.mpr (h.score_lt hc hc (sub ht) le_rfl hl).le
    have ng := sub_nonneg.mpr (mb (sub ht) (right_mem_Icc.mpr zero_le_one) ht.2)
    dsimp only [gap]
    rw [flat t ht]
    linarith only [mul_nonneg (mul_nonneg ne (h.pos _ (sub ht)).le) ng]
  rwa [intervalIntegral.integral_add (hg.const_mul _) het,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, h.excess hc] at le

end Regular
end
end Vohra.BudgetLimit
