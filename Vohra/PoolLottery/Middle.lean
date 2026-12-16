module

public import Vohra.PoolLottery.Allocation
public import Vohra.Continuous.Border

@[expose] public section

/-! Section 6.3.1. A fixed report in the middle wins exactly when all
opponents bid less, outside a null set of ties with that report. -/

namespace Vohra.BudgetLimit.PoolLottery
open Set MeasureTheory Function
open Vohra.Continuous (interim joint)
open Vohra.Optimal (offers)
noncomputable section

variable (F : Law) {r c t : ℝ}

/-- For a draw from any density on [0,1], the probability of falling strictly below a threshold
in [0,1] equals the distribution function at that threshold. -/
theorem prob_below (ht : t ∈ unit) : F.μ.real (Iio t) = F.cdf t := by
  have he : Iio t =ᵐ[F.μ] Ico 0 t := by
    filter_upwards [F.ae_mem] with s hs
    exact ⟨fun h => ⟨hs.1, h⟩, fun h => h.2⟩
  have hsub : Ico (0 : ℝ) t ⊆ unit := fun _ h => ⟨h.1, h.2.le.trans ht.2⟩
  rw [measureReal_congr he, Continuous.Law.cdf, intervalIntegral.integral_of_le ht.1,
    ← integral_Ico_eq_integral_Ioc]
  simpa using F.setIntegral_eq measurableSet_Ico hsub (fun _ => 1)

/-- For a draw from any density on [0,1], the probability of reaching or exceeding a cutoff
in [0,1] equals one minus the distribution function at that cutoff. -/
theorem prob_above (hc : c ∈ unit) : F.μ.real (Ici c) = 1 - F.cdf c := by
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, prob_below F hc]

variable {I : Type} [Fintype I] [DecidableEq I]

private def lower (i : I) (t : ℝ) : Set (I → ℝ) :=
  univ.pi (fun j => if j = i then univ else Iio t)

omit [Fintype I] in
private theorem mem_lower {z : I → ℝ} {i : I} :
    z ∈ lower i t ↔ ∀ j, j ≠ i → z j < t := by
  rw [lower, mem_univ_pi]
  constructor
  · intro h j hj
    simpa [hj] using h j
  intro h j
  by_cases hj : j = i
  · simp [hj]
  simpa [hj] using h j hj

private theorem lower_prob (i : I) (ht : t ∈ unit) :
    (joint (fun _ : I => F)).real (lower i t) = F.cdf t ^ (Fintype.card I - 1) := by
  rw [lower, measureReal_def, joint, Measure.pi_pi, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl,
    measure_univ, ENNReal.toReal_one, one_mul]
  calc
    _ = ∏ _j ∈ Finset.univ.erase i, F.cdf t := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hj).1]
      exact prob_below F ht
    _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ]

/-- With n i.i.d. bids from a density on the unit interval, a report t there meeting the
reserve and strictly below the upper cutoff wins with probability F(t)^(n−1). -/
theorem interim_middle (i : I) (ht : t ∈ unit) (low : r ≤ t) (high : t < c) :
    interim (fun _ => F) (allocation I r c) i t = F.cdf t ^ (Fintype.card I - 1) := by
  have hm : MeasurableSet (lower i t) := by
    refine MeasurableSet.univ_pi fun j => ?_
    split
    · exact MeasurableSet.univ
    exact measurableSet_Iio
  let _ : NullSingletonClass F.μ := by unfold Continuous.Law.μ; infer_instance
  have ties : ∀ᵐ z ∂joint (fun _ : I => F), ∀ j, z j ≠ t :=
    ae_all_iff.mpr fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : I => F.μ) (i := j)).eventually (F.μ.ae_ne t)
  rw [interim, ← lower_prob F i ht, ← integral_indicator_one hm]
  apply integral_congr_ae
  filter_upwards [ties] with z hz
  by_cases h : z ∈ lower i t
  · rw [indicator_of_mem h]
    exact wins_alone i z low high.le (mem_lower.mp h)
  rw [indicator_of_notMem h]
  rw [mem_lower] at h
  push Not at h
  obtain ⟨j,hj,h⟩ := h
  exact loses_to_higher i z high ⟨j,hj,h.lt_of_ne (hz j).symm⟩

/-- With finite i.i.d. unit-interval bids and ordered cutoffs, a report at the upper cutoff
in the interval wins for sure if a draw has zero probability of reaching that cutoff. -/
theorem interim_empty_pool (i : I) (hc : c ∈ unit) (le : r ≤ c) (empty : F.cdf c = 1) :
    interim (fun _ => F) (allocation I r c) i c = 1 := by
  have hzero : F.μ (Ici c) = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _), prob_above F hc, empty, sub_self]
  have hlt : ∀ᵐ t ∂F.μ, t < c :=
    (measure_eq_zero_iff_ae_notMem.mp hzero).mono fun _ ht => lt_of_not_ge ht
  have all : ∀ᵐ z ∂joint (fun _ : I => F), ∀ j, z j < c :=
    ae_all_iff.mpr fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : I => F.μ) (i := j)).eventually hlt
  calc
    _ = ∫ _z, (1 : ℝ) ∂joint (fun _ : I => F) := by
      apply integral_congr_ae
      filter_upwards [all] with z hz
      exact wins_alone i z le le_rfl (fun j _ => hz j)
    _ = 1 := by simp

end
end Vohra.BudgetLimit.PoolLottery
