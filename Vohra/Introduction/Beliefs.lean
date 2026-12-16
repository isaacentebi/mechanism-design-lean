module

public import Vohra.Introduction.Participation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! Page 3. The law below can be a party's conditional belief given its
own cost. Both atoms and continuous uncertainty are allowed. -/

namespace Vohra.Introduction
open Party Function MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

def accepting (owner : Party) (p : ℝ≥0) : Set ℝ≥0 :=
  {t | (trade owner p).expense owner.other t ≤ (keep owner).expense owner.other t}

/-- A recipient accepting on indifference agrees precisely up to costs
equal to the nonnegative offer. -/
theorem accepting_eq (owner : Party) (p : ℝ≥0) : accepting owner p = Iic p := by
  ext t
  simp [accepting, trade, keep, Outcome.expense, ← sub_eq_add_neg]

/-- When recipients accept on indifference, a higher nonnegative offer
raises acceptance probability strictly exactly when it reaches new types
of positive probability under the payer's belief. -/
theorem acceptance_probability (owner : Party) (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    {p q : ℝ≥0} (h : p ≤ q) :
    μ (accepting owner p) ≤ μ (accepting owner q) ∧
    (μ (accepting owner p) < μ (accepting owner q) ↔ 0 < μ (Ioc p q)) := by
  rw [accepting_eq, accepting_eq]
  refine ⟨measure_mono (Iic_subset_Iic.mpr h), ?_⟩
  rw [← Iic_union_Ioc_eq_Iic h, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  by_cases z : μ (Ioc p q) = 0
  · simp [z]
  · exact iff_of_true (ENNReal.lt_add_right (measure_ne_top μ _) z) (pos_iff_ne_zero.mpr z)

/-- With equally likely costs 100 and 1,000, offers of 100 and 550 have
the same one-half chance of acceptance if the recipient accepts a tie. -/
theorem flat_acceptance (owner : Party) :
    let μ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (100 : ℝ≥0) +
             (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1000 : ℝ≥0)
    IsProbabilityMeasure μ ∧ μ (accepting owner 100) = 2⁻¹ ∧ μ (accepting owner 550) = 2⁻¹ := by
  refine ⟨⟨?_⟩, ?_⟩
  · simp [ENNReal.inv_two_add_inv_two]
  · norm_num [accepting_eq, add_apply, smul_apply, Measure.dirac_apply,
      indicator, smul_eq_mul]

/-- Given any conditional law for the liable party's cost and truthful
exits, the initially exempt party strictly prefers refusing the auction
exactly when its own cost is positive and it assigns positive probability
to a positive cost for the other party. -/
theorem interim_refusal (tie owner : Party) (t : ℝ≥0)
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] :
    let loss := fun s : ℝ≥0 =>
      (clock tie (update (fun _ => s) owner.other t)).expense owner.other t
    Integrable loss μ ∧
      ((keep owner).expense owner.other t < ∫ s, loss s ∂μ ↔ 0 < t ∧ 0 < μ (Ioi 0)) := by
  let f := fun s : ℝ≥0 => ((min t s : ℝ≥0) : ℝ)
  have hc : Continuous f := NNReal.continuous_coe.comp (continuous_const.min continuous_id)
  have hn : 0 ≤ f := fun s => (min t s).coe_nonneg
  have hi : Integrable f μ :=
    (integrable_const (t : ℝ)).mono_nonneg hc.aestronglyMeasurable
      (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall fun s =>
        NNReal.coe_le_coe.mpr (min_le_left t s))
  have base : (keep owner).expense owner.other t = 0 := by simp [keep, Outcome.expense]
  simp only [optimal_exit, base]
  refine ⟨hi, ?_⟩
  rw [integral_pos_iff_support_of_nonneg hn hi]
  by_cases ht : 0 < t
  · have hs : support f = Ioi 0 := by
      ext s
      simp only [mem_support, f, ne_eq, NNReal.coe_eq_zero, ← pos_iff_ne_zero, lt_min_iff,
        ht, true_and, mem_Ioi]
    simp [hs, ht]
  · have e := not_lt.mp ht
    have z := le_antisymm e zero_le
    simp [f, z]

end
end Vohra.Introduction
