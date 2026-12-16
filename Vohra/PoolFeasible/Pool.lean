module

public import Vohra.BudgetLimit.Score

@[expose] public section

/-! Section 6.3.1. The finite geometric sum gives the pooled chance even
when the upper pool has probability zero. -/

namespace Vohra.BudgetLimit.PoolFeasible
open Set MeasureTheory
noncomputable section

variable {F : Law} {n : ℕ} {r c s t : ℝ}

/-- For any positive bidder count the pooled chance fills the upper supply bound, even if the
pool has zero probability. -/
theorem pool_identity (F : Law) (hn : 0 < n) (c : ℝ) :
    (n : ℝ) * ((1 - F.cdf c) * pool F n c) = 1 - F.cdf c ^ n := by
  rw [pool, mul_comm (1 - _), ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
    geom_sum_mul_neg]

/-- With at least one bidder and a density on [0,1], the pool chance at cutoff one is one. -/
theorem pool_one (F : Law) (hn : 0 < n) : pool F n 1 = 1 := by
  simp [pool, cdf_one, div_self (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]

/-- For every density on [0,1], the pool chance varies continuously with the cutoff. -/
theorem pool_cont (F : Law) (n : ℕ) : ContinuousOn (pool F n) unit :=
  (continuousOn_finsetSum (Finset.range n) fun j _ => (cdf_cont F).fun_pow j).div_const _

/-- For at least one bidder and a pool of positive probability, the average of the first n powers
starting at exponent zero equals the quotient in (6.30). -/
theorem pool_eq_pooled (F : Law) (hn : 0 < n) (hc : F.cdf c < 1) :
    pool F n c = Budget.Continuous.pooled n (F.cdf c) := by
  apply (eq_div_iff (mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr hc)).ne').mpr
  rw [mul_comm, mul_assoc, pool_identity F hn]

/-- For n ≥ 1 bidders drawing independently from one strictly positive density on [0,1], averaging
powers 0 through n−1 of the cumulative probability gives the quotient in (6.30) for every pooling
cutoff below one in that interval and extends it continuously to a winning chance of one at cutoff
one. -/
theorem pool_extension (hf : ∀ t ∈ unit, 0 < F.pdf t) (hn : 0 < n) :
    ContinuousOn (pool F n) unit ∧ pool F n 1 = 1 ∧
    ∀ c ∈ Ico (0 : ℝ) 1, pool F n c = Budget.Continuous.pooled n (F.cdf c) := by
  refine ⟨pool_cont F n, pool_one F hn, ?_⟩
  intro c hc
  have hc' : c ∈ unit := ⟨hc.1, hc.2.le⟩
  have hu : (1 : ℝ) ∈ unit := right_mem_Icc.mpr F.le
  apply pool_eq_pooled F hn
  rw [← sub_pos, ← upper_mass F hc']
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (restrict_int F.integrable hc' hu)
    (fun x hx => hf x ⟨hc.1.trans hx.1.le, hx.2.le⟩) hc.2

/-- For any density on [0,1] and any finite bidder count, raising the cutoff within [0,1] never
lowers the winning chance assigned to the pool. -/
theorem pool_mono (F : Law) (n : ℕ) : MonotoneOn (pool F n) unit := by
  intro s hs t ht hst
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (cdf_bounds F hs).1 (cdf_mono F hs ht hst) j) (Nat.cast_nonneg n)

/-- For n ≥ 1 independent draws from any common density on [0,1] with distribution function F, the
pooled winning chance at each cutoff c in [0,1] lies between the efficient chance F(c)^(n−1) and
one. -/
theorem pool_bounds (F : Law) (hn : 0 < n) (hc : c ∈ unit) :
    F.cdf c ^ (n - 1) ≤ pool F n c ∧ pool F n c ≤ 1 := by
  refine ⟨(le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mpr ?_,
    (pool_mono F n hc (right_mem_Icc.mpr F.le) hc.2).trans_eq (pool_one F hn)⟩
  obtain ⟨hl, hu⟩ := cdf_bounds F hc
  rw [mul_comm]
  simpa only [Finset.card_range, nsmul_eq_mul] using
    Finset.card_nsmul_le_sum (Finset.range n) (fun j => F.cdf c ^ j) (F.cdf c ^ (n - 1))
      (fun j hj => pow_le_pow_of_le_one hl hu (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)))

/-- With at least one bidder and a pooling cutoff in the unit interval, each type in that
interval receives a chance between zero and one. -/
theorem chance_mem (F : Law) (hn : 0 < n) (hc : c ∈ unit) (ht : t ∈ unit) (r : ℝ) :
    chance F n r c t ∈ unit := by
  unfold chance
  split
  · exact left_mem_Icc.mpr F.le
  split
  · obtain ⟨hl, hu⟩ := cdf_bounds F ht
    exact ⟨pow_nonneg hl _, pow_le_one₀ hl hu⟩
  obtain ⟨hl, hu⟩ := pool_bounds F hn hc
  exact ⟨(pow_nonneg (cdf_bounds F hc).1 _).trans hl, hu⟩

/-- With a positive bidder count and a pooling cutoff in the unit interval, the corrected rule
(6.30) gives nondecreasing winning probabilities. -/
theorem chance_mono (F : Law) (hn : 0 < n) (r : ℝ) (hc : c ∈ unit) :
    MonotoneOn (chance F n r c) unit := by
  intro s hs t ht hst
  by_cases hsr : s < r
  · rw [chance, ite_eq_left hsr]
    exact (chance_mem F hn hc ht r).1
  rw [chance, chance, ite_eq_right hsr, ite_eq_right (not_lt.mpr ((not_lt.mp hsr).trans hst))]
  by_cases htc : t < c
  · rw [ite_eq_left (hst.trans_lt htc), ite_eq_left htc]
    exact pow_le_pow_left₀ (cdf_bounds F hs).1 (cdf_mono F hs ht hst) _
  rw [ite_eq_right htc]
  split
  next hsc =>
    exact (pow_le_pow_left₀ (cdf_bounds F hs).1 (cdf_mono F hs hc hsc.le) _).trans
      (pool_bounds F hn hc).1
  next => exact le_rfl

end
end Vohra.BudgetLimit.PoolFeasible
