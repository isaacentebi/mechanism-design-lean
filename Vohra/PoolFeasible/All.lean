module

public import Vohra.PoolFeasible.Pool
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! Section 6.3.1. The candidate in (6.30) uses the pooled chance at the
upper cutoff. Its supply bound is tight on the whole closed middle interval. -/

namespace Vohra.BudgetLimit.PoolFeasible
open Set MeasureTheory
noncomputable section

variable {F : Law} {n : ℕ} {r c s t : ℝ}

private theorem split_tail {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hs : s ∈ unit) (ht : t ∈ unit) :
    (∫ x in s..1, g x) = (∫ x in s..t, g x) + ∫ x in t..1, g x :=
  (intervalIntegral.integral_add_adjacent_intervals
    (restrict_int hg hs ht) (restrict_int hg ht (right_mem_Icc.mpr zero_le_one))).symm

private theorem middle (F : Law) (n : ℕ) (hrs : r ≤ s) (ht : t ∈ Ioo s c) :
    chance F n r c t = F.cdf t ^ (n - 1) := by
  simp [chance, not_lt.mpr (hrs.trans ht.1.le), ht.2]

private theorem upper (F : Law) (n : ℕ) (hrc : r ≤ c) (hct : c ≤ t) :
    chance F n r c t = pool F n c := by
  simp [chance, not_lt.mpr (hrc.trans hct), not_lt.mpr hct]

/-- For any unit-interval density, positive bidder count and ordered cutoffs in the interval, the
top envelope charge equals the left side of (6.29). -/
theorem top_eq_price (F : Law) (hn : 0 < n) (hr : 0 ≤ r) (hrc : r ≤ c) (hc : c ≤ 1) :
    top (chance F n r c) = price F n r c := by
  have hr' : r ∈ unit := ⟨hr, hrc.trans hc⟩
  have hc' : c ∈ unit := ⟨hr.trans hrc, hc⟩
  have hi := Continuous.integrable_mono F.le (chance_mono F hn r hc')
  have hz : (∫ t in (0 : ℝ)..r, chance F n r c t) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hr (g := fun _ => 0)
      (fun t ht => by simp [chance, ht.2])]
    simp
  rw [top, price, upper F n hrc hc, split_tail hi (left_mem_Icc.mpr F.le) hr', hz,
    split_tail hi hr' hc',
    intervalIntegral.integral_congr_Ioo_of_le hrc (g := fun t => F.cdf t ^ (n - 1))
      (fun _ ht => middle F n le_rfl ht),
    intervalIntegral.integral_congr_Ioo_of_le hc (g := fun _ => pool F n c)
      (fun _ ht => upper F n hrc ht.1.le),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- For a continuous density on the unit interval, integrating the derivative of the nth power of
the distribution function gives its change between any ordered endpoints there. -/
theorem integral_power (hf : ContinuousOn F.pdf unit) (n : ℕ)
    (hs : 0 ≤ s) (hsc : s ≤ c) (hc : c ≤ 1) :
    (n : ℝ) * (∫ t in s..c, F.pdf t * F.cdf t ^ (n - 1)) = F.cdf c ^ n - F.cdf s ^ n := by
  have sub : Icc s c ⊆ unit := Icc_subset_Icc hs hc
  have cont := (cdf_cont F).mono sub
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsc (cont.fun_pow n) ?_
    (ContinuousOn.intervalIntegrable_of_Icc hsc
      (continuousOn_const.mul ((hf.mono sub).mul (cont.fun_pow _))))
  intro t ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hs.trans_lt ht.1, ht.2.trans_le hc⟩
  have hd : HasDerivAt F.cdf (F.pdf t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (restrict_int F.integrable (left_mem_Icc.mpr F.le) (Ioo_subset_Icc_self ht'))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) t ht')
      (hf.continuousAt (Icc_mem_nhds ht'.1 ht'.2))
  simpa only [mul_assoc, mul_comm (F.pdf t)] using hd.fun_pow n

/-- With ordered cutoffs, the allocation mass above any unit-interval threshold in the pool is
the survival probability times the common chance. -/
theorem mass_above (F : Law) (n : ℕ) (hrc : r ≤ c) (hcs : c ≤ s) (hs : s ∈ unit) :
    mass F (chance F n r c) s = (1 - F.cdf s) * pool F n c := by
  rw [mass, intervalIntegral.integral_congr_Ioo_of_le hs.2
    (g := fun t => F.pdf t * pool F n c)
    (fun t ht => congrArg (F.pdf t * ·) (upper F n hrc (hcs.trans ht.1.le))),
    intervalIntegral.integral_mul_const, upper_mass F hs]

/-- With a positive bidder count and ordered cutoffs in the unit interval, lowering a threshold
below the reserve adds no allocation mass. -/
theorem mass_below (F : Law) (hn : 0 < n) (hs : 0 ≤ s) (hsr : s ≤ r)
    (hrc : r ≤ c) (hc : c ≤ 1) :
    mass F (chance F n r c) s = mass F (chance F n r c) r := by
  have hr : r ∈ unit := ⟨hs.trans hsr, hrc.trans hc⟩
  have hi := Continuous.mul_mono_integrable F.le F.integrable
    (chance_mono F hn r ⟨hr.1.trans hrc, hc⟩)
  unfold mass
  rw [split_tail hi ⟨hs, hsr.trans hr.2⟩ hr,
    intervalIntegral.integral_congr_Ioo_of_le hsr (g := fun _ => 0)
      (fun t ht => by simp [chance, ht.2])]
  simp

/-- For n ≥ 1 independent draws from one continuous density on [0,1] and cutoffs 0 ≤ r ≤ c ≤ 1, the
rule giving nothing below r, efficient chances for r ≤ t < c and the pooled chance from c onward
exhausts one-item supply on every upper tail starting between r and c inclusive. -/
theorem tight (hf : ContinuousOn F.pdf unit) (hn : 0 < n)
    (hr : 0 ≤ r) (hc : c ≤ 1) (hs : s ∈ Icc r c) :
    (n : ℝ) * mass F (chance F n r c) s = 1 - F.cdf s ^ n := by
  have hrc := hs.1.trans hs.2
  have hc' : c ∈ unit := ⟨hr.trans hrc, hc⟩
  have hi := Continuous.mul_mono_integrable F.le F.integrable (chance_mono F hn r hc')
  have eq := mass_above F n hrc le_rfl hc'
  unfold mass at eq ⊢
  rw [split_tail hi ⟨hr.trans hs.1, hs.2.trans hc⟩ hc', eq,
    intervalIntegral.integral_congr_Ioo_of_le hs.2
      (g := fun t => F.pdf t * F.cdf t ^ (n - 1))
      (fun t ht => congrArg (F.pdf t * ·) (middle F n hs.1 ht)),
    mul_add, integral_power hf n (hr.trans hs.1) hs.2 hc, pool_identity F hn]
  ring

/-- For a continuous unit-interval density, positive bidder count and ordered cutoffs in the
interval, the corrected rule (6.30) satisfies the supply bound at every threshold. -/
theorem tails (hf : ContinuousOn F.pdf unit) (hn : 0 < n)
    (hr : 0 ≤ r) (hrc : r ≤ c) (hc : c ≤ 1) (s : ℝ) (hs : s ∈ unit) :
    (n : ℝ) * mass F (chance F n r c) s ≤ 1 - F.cdf s ^ n := by
  rcases le_total s r with hsr | hrs
  · rw [mass_below F hn hs.1 hsr hrc hc, tight hf hn hr hc (left_mem_Icc.mpr hrc)]
    exact sub_le_sub_left (pow_le_pow_left₀ (cdf_bounds F hs).1
      (cdf_mono F hs ⟨hr, hrc.trans hc⟩ hsr) n) _
  rcases le_total s c with hsc | hcs
  · exact (tight hf hn hr hc ⟨hrs, hsc⟩).le
  rw [mass_above F n hrc hcs hs, ← pool_identity F hn s]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pool_mono F n ⟨hr.trans hrc, hc⟩ hs hcs) (sub_nonneg.mpr (cdf_bounds F hs).2))
    (Nat.cast_nonneg n)

/-- For n ≥ 1 independent draws from one continuous density on [0,1] and cutoffs 0 ≤ r ≤ c ≤ 1,
giving nothing below r, efficient chances for r ≤ t < c and the pooled chance from c onward meets
all one-item program constraints exactly when the top charge in (6.29) fits the budget. -/
theorem feasible_iff {b : ℝ} (hf : ContinuousOn F.pdf unit) (hn : 0 < n)
    (hr : 0 ≤ r) (hrc : r ≤ c) (hc : c ≤ 1) :
    Feasible F n b (chance F n r c) ↔ price F n r c ≤ b := by
  have hc' : c ∈ unit := ⟨hr.trans hrc, hc⟩
  rw [← top_eq_price F hn hr hrc hc]
  exact ⟨fun h => h.budget, fun hb =>
    ⟨fun _ ht => (chance_mem F hn hc' ht r).1, chance_mono F hn r hc',
      hb, tails hf hn hr hrc hc⟩⟩

/-- For n ≥ 1 independent draws from a common positive continuous density on [0,1] with strictly
increasing virtual values, if cutoffs 0 ≤ r ≤ c ≤ 1 give zero adjusted score at r and meet the
budget with equality unless c = 1, the corrected rule (6.30) is feasible, has top charge (6.29) and
exhausts supply on all tails starting in [r,c]. -/
theorem candidate {F : Law} {n : ℕ} {b r c : ℝ} (h : Regular F) (hn : 0 < n)
    (cut : Cutoffs F n b r c) :
    Feasible F n b (chance F n r c) ∧ top (chance F n r c) = price F n r c ∧
    ∀ s ∈ Set.Icc r c, (n : ℝ) * mass F (chance F n r c) s = 1 - F.cdf s ^ n := by
  exact ⟨(feasible_iff h.cont hn cut.low cut.le cut.high).mpr cut.affordable,
    top_eq_price F hn cut.low cut.le cut.high, fun _ hs => tight h.cont hn cut.low cut.high hs⟩

end
end Vohra.BudgetLimit.PoolFeasible
