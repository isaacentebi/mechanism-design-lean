module

public import Vohra.Continuous.Examples

@[expose] public section

/-! Section 6.2.7, p. 134.  A regular law for which optimal auctions
differ on an interval of positive probability, even up to null sets. -/

namespace Vohra.Continuous.Plateau
open MeasureTheory Set IC
noncomputable section

def density (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 1 else if t ≤ 3 / 4 then (1 / 4) / t ^ 2 else 4 / 3

theorem density_pos (t : ℝ) : 0 < density t := by
  unfold density
  split_ifs
  · norm_num
  · have ht : 0 < t := by linarith
    positivity
  norm_num

private theorem first {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    IntervalIntegrable density volume 0 t ∧ (∫ x in (0 : ℝ)..t, density x) = t := by
  have he : density =ᵐ[volume.restrict (uIoc 0 t)] fun _ => 1 := by
    rw [uIoc_of_le ht.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [density, ite_true, hx.2.trans ht.2]
  refine ⟨intervalIntegrable_const.congr_ae he.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae_restrict he]
  simp

private theorem middle {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    IntervalIntegrable density volume 0 t ∧
    (∫ x in (0 : ℝ)..t, density x) = 1 - (1 / 4) / t := by
  have he : density =ᵐ[volume.restrict (uIoc (1 / 2) t)] fun x => (1 / 4) / x ^ 2 := by
    rw [uIoc_of_le ht.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [density, ite_true, ite_false, hx.1.not_ge, hx.2.trans ht.2]
  have hpos (x : ℝ) (hx : x ∈ uIcc (1 / 2) t) : 0 < x := by
    rw [uIcc_of_le ht.1] at hx
    linarith [hx.1]
  have hi : IntervalIntegrable (fun x : ℝ => (1 / 4) / x ^ 2) volume (1 / 2) t :=
    (continuousOn_const.div (continuousOn_id.pow 2) fun x hx => pow_ne_zero _ (hpos x hx).ne').intervalIntegrable
  have hd (x : ℝ) (hx : x ∈ uIcc (1 / 2) t) :
      HasDerivAt (fun y : ℝ => 1 - (1 / 4) / y) ((1 / 4) / x ^ 2) x := by
    have d := ((hasDerivAt_const x (1 / 4 : ℝ)).div (hasDerivAt_id' x) (hpos x hx).ne').const_sub 1
    simpa [neg_div] using d
  obtain ⟨h0,e0⟩ := first (t := 1 / 2) (by norm_num)
  refine ⟨h0.trans (hi.congr_ae he.symm), ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h0 (hi.congr_ae he.symm),
    intervalIntegral.integral_congr_ae_restrict he,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, e0]
  ring

theorem last {t : ℝ} (ht : t ∈ Icc (3 / 4 : ℝ) 1) :
    (∫ x in (0 : ℝ)..t, density x) = 1 - (4 / 3) * (1 - t) := by
  have he : density =ᵐ[volume.restrict (uIoc (3 / 4) t)] fun _ => 4 / 3 := by
    rw [uIoc_of_le ht.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [density, ite_false, hx.1.not_ge, show ¬ x ≤ 1 / 2 by linarith [hx.1]]
  obtain ⟨hi,ei⟩ := middle (t := 3 / 4) (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi (intervalIntegrable_const.congr_ae he.symm),
    intervalIntegral.integral_congr_ae_restrict he, intervalIntegral.integral_const, ei,
    smul_eq_mul]
  ring

def law : Law 0 1 where
  le := zero_le_one
  pdf := density
  nonneg := fun t _ => (density_pos t).le
  total := by rw [last (by norm_num)]; norm_num

theorem positive : law.Positive := Filter.Eventually.of_forall fun t _ => density_pos t

/-- For a value t on [0,1] with density 1 through ½, then 1/(4t²) through ¾ and 4/3 thereafter,
the virtual value is zero on [½,¾] and twice the value minus one elsewhere. -/
theorem score {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    law.virtual t = if t ≤ 1 / 2 then 2 * t - 1 else if t ≤ 3 / 4 then 0 else 2 * t - 1 := by
  change t - (1 - ∫ x in (0 : ℝ)..t, density x) / density t = _
  conv_lhs => rhs; rhs; unfold density
  by_cases h : t ≤ 1 / 2
  · rw [ite_eq_left h, ite_eq_left h, (first ⟨ht.1,h⟩).2]
    ring
  rw [ite_eq_right h, ite_eq_right h]
  by_cases hu : t ≤ 3 / 4
  · rw [ite_eq_left hu, ite_eq_left hu, (middle ⟨(lt_of_not_ge h).le,hu⟩).2]
    have hn : 0 < t := by linarith
    field_simp
    ring
  rw [ite_eq_right hu, ite_eq_right hu, last ⟨(lt_of_not_ge hu).le,ht.2⟩]
  ring

/-- For a value t on [0,1] with density 1 through ½, then 1/(4t²) through ¾ and 4/3 thereafter,
the virtual value is nondecreasing even though it vanishes throughout [½,¾]. -/
theorem regular : MonotoneOn law.virtual (Icc 0 1) := by
  intro t ht u hu htu
  rw [score ht, score hu]
  split_ifs <;> linarith

def sale (c t : ℝ) : ℝ := if c ≤ t then 1 else 0

def charge (c t : ℝ) : ℝ := c * sale c t

theorem truthful (c : ℝ) : HonestOn (Icc 0 1) (sale c) (charge c) := by
  intro t _ s _
  unfold charge sale
  split_ifs <;> linarith

theorem voluntary (c t : ℝ) : 0 ≤ t * sale c t - charge c t := by
  unfold charge sale
  split <;> linarith

theorem feasible (c t : ℝ) : sale c t ∈ Icc (0 : ℝ) 1 := by
  unfold sale
  split <;> norm_num

theorem mean {c : ℝ} (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    (∫ t, sale c t ∂law.μ) = (1 / 4) / c := by
  have h0 : 0 ≤ c := by linarith [hc.1]
  have h1 : c ≤ 1 := by linarith [hc.2]
  have he : (∫ t, sale c t ∂law.μ) = ∫ t in c..(1 : ℝ), law.pdf t := by
    rw [law.integral_eq, intervalIntegral.integral_of_le zero_le_one]
    have e : EqOn (fun t => law.pdf t * sale c t) ((Icc c 1).indicator law.pdf) (Ioc 0 1) := by
      intro t ht
      simp [indicator_apply, sale, ht.2]
    rw [setIntegral_congr_fun measurableSet_Ioc e, setIntegral_indicator measurableSet_Icc]
    have hpos : 0 < c := by linarith [hc.1]
    rw [inter_eq_right.mpr (show Icc c (1 : ℝ) ⊆ Ioc 0 1 from
      fun t ht => ⟨hpos.trans_le ht.1,ht.2⟩),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1]
  have hsub : uIcc c 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le h1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc h0 le_rfl
  obtain ⟨hi,ei⟩ := middle hc
  have h := intervalIntegral.integral_add_adjacent_intervals hi (law.integrable.mono_set hsub)
  rw [he]
  have ht : (∫ t in (0 : ℝ)..1, density t) = 1 := law.total
  change (∫ t in c..(1 : ℝ), density t) = _
  rw [ht, ei] at h
  linarith

theorem surplus {c : ℝ} (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    (∫ t, law.virtual t * sale c t ∂law.μ) = 1 / 4 := by
  have h := law.revenue_eq positive (truthful c)
  have he : charge c 0 = 0 := by
    simp [charge, sale, show ¬ c ≤ 0 by linarith [hc.1]]
  rw [he, zero_mul, sub_zero, sub_zero] at h
  rw [← h]
  unfold charge
  rw [integral_const_mul, mean hc, mul_div_cancel₀ _ (show c ≠ 0 by linarith [hc.1])]

theorem best {c : ℝ} (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 4))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    law.virtual t * q ≤ law.virtual t * sale c t := by
  rw [sale]
  split
  · apply mul_le_mul_of_nonneg_left hq.2
    rw [score ht]
    split_ifs <;> linarith [hc.1]
  apply mul_le_mul_of_nonpos_left hq.1
  rw [score ht]
  split_ifs <;> linarith [hc.2]

theorem sale_integrable (c : ℝ) : Integrable (sale c) law.μ :=
  (law.integrable_iff _).mpr (mul_mono_integrable law.le law.integrable (truthful c).monotone)

/-- For one buyer earning private value t times winning chance minus payment, with density 1
through ½, then 1/(4t²) through ¾ and 4/3 thereafter on [0,1], every posted price from ½ through
¾ is truthful, gives every type nonnegative payoff and earns the maximum of ¼ among truthful
one-item lotteries giving type zero nonnegative payoff. -/
theorem optimal {c : ℝ} (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    HonestOn (Icc 0 1) (sale c) (charge c) ∧ (∀ t, 0 ≤ t * sale c t - charge c t) ∧
    (∫ t, charge c t ∂law.μ) = 1 / 4 ∧
    ∀ q p, HonestOn (Icc 0 1) q p → (∀ t ∈ Icc (0 : ℝ) 1, q t ∈ Icc 0 1) →
      0 ≤ 0 * q 0 - p 0 → (∫ t, p t ∂law.μ) ≤ 1 / 4 := by
  refine ⟨truthful c, voluntary c, ?_, ?_⟩
  · unfold charge
    rw [integral_const_mul, mean hc, mul_div_cancel₀ _ (show c ≠ 0 by linarith [hc.1])]
  intro q p h hq hr
  have hi {x : ℝ → ℝ} (hm : MonotoneOn x (Icc 0 1)) :
      Integrable (fun t => law.virtual t * x t) law.μ := by
    rw [law.integrable_iff]
    simp only [← mul_assoc]
    exact mul_mono_integrable law.le ((law.integrable_iff _).mp (law.virtual_integrable positive)) hm
  rw [law.revenue_eq positive h, ← surplus hc]
  exact (sub_le_self _ hr).trans (integral_mono_ae (hi h.monotone) (hi (truthful c).monotone)
    (law.ae_mem.mono fun t ht => best hc ht (hq t ht)))

/-- For one buyer with private value t on [0,1] and density 1 through ½, then 1/(4t²) through ¾
and 4/3 thereafter, the density is positive and virtual value nondecreasing, yet the winning
chances at prices ½ and ¾ differ by ⅙ on average. -/
theorem separation :
    law.Positive ∧ MonotoneOn law.virtual (Icc 0 1) ∧
    (∫ t, |sale (1 / 2) t - sale (3 / 4) t| ∂law.μ) = 1 / 6 := by
  refine ⟨positive, regular, ?_⟩
  have e (t : ℝ) : |sale (1 / 2) t - sale (3 / 4) t| = sale (1 / 2) t - sale (3 / 4) t := by
    apply abs_of_nonneg
    unfold sale
    split_ifs <;> linarith
  simp_rw [e]
  rw [integral_sub (sale_integrable _) (sale_integrable _), mean (by norm_num), mean (by norm_num)]
  norm_num

end
end Vohra.Continuous.Plateau
