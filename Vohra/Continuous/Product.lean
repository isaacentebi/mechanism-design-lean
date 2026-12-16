module

public import Vohra.Continuous.Revenue
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! Section 6.2.7.  The law on a compact type interval and the actual
product distribution of the independent bids. -/

namespace Vohra.Continuous
open MeasureTheory Set Function
noncomputable section

variable {a b : ℝ} {I : Type}

namespace Law
variable (F : Law a b)

def μ : Measure ℝ :=
  (volume.restrict (Ioc a b)).withDensity (fun t => ENNReal.ofReal (F.pdf t))

instance : IsProbabilityMeasure F.μ where
  measure_univ := by
    have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] F.pdf := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using
        F.nonneg t (Ioc_subset_Icc_self ht)
    rw [μ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal F.integrable.1 hn,
      ← intervalIntegral.integral_of_le F.le, F.total, ENNReal.ofReal_one]

theorem ae_mem : ∀ᵐ t ∂F.μ, t ∈ Icc a b := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using Ioc_subset_Icc_self ht

/-- On a compact interval with a normalized nonnegative density, integration under its probability law agrees with density-weighted integration over the interval. -/
theorem integral_eq (g : ℝ → ℝ) :
    (∫ t, g t ∂F.μ) = ∫ t in a..b, F.pdf t * g t := by
  rw [μ, integral_withDensity_eq_integral_toReal_smul₀
    F.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le F.le]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [smul_eq_mul, ENNReal.toReal_ofReal (F.nonneg t (Ioc_subset_Icc_self ht))]

theorem integrable_iff (g : ℝ → ℝ) :
    Integrable g F.μ ↔ IntervalIntegrable (fun t => F.pdf t * g t) volume a b := by
  rw [μ, integrable_withDensity_iff_integrable_smul₀'
    F.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegrable_iff_integrableOn_Ioc_of_le F.le]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [smul_eq_mul, ENNReal.toReal_ofReal (F.nonneg t (Ioc_subset_Icc_self ht))]

/-- A normalized density positive almost everywhere on a compact interval makes the virtual value integrable under its own probability law. -/
theorem virtual_integrable (hf : F.Positive) : Integrable F.virtual F.μ := by
  rw [F.integrable_iff]
  have hi := (F.integrable.continuousOn_mul continuousOn_id).sub
    F.tail_continuous.intervalIntegrable
  apply hi.congr_ae
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hf] with t ht hm
  have hn := (ht (by rw [← uIcc_of_le F.le]; exact uIoc_subset_uIcc hm)).ne'
  simp only [id, virtual]
  field_simp

theorem revenue_eq (hf : F.Positive) {q p : ℝ → ℝ} (h : IC.HonestOn (Icc a b) q p) :
    (∫ t, p t ∂F.μ) = (∫ t, F.virtual t * q t ∂F.μ) - (a * q a - p a) := by
  rw [F.integral_eq, F.integral_eq, F.expected_revenue hf h]

end Law

def InBox (a b : ℝ) (r : I → ℝ) : Prop := ∀ i, r i ∈ Icc a b

theorem InBox.update [DecidableEq I] {r : I → ℝ} (hr : InBox a b r)
    (i : I) {t : ℝ} (ht : t ∈ Icc a b) : InBox a b (Function.update r i t) := by
  intro j
  by_cases hj : j = i
  · simpa [hj] using ht
  simpa [update_of_ne hj] using hr j

variable [Fintype I] (F : I → Law a b)

abbrev joint := Measure.pi fun i => (F i).μ

theorem ae_box : ∀ᵐ r ∂joint F, InBox a b r :=
  ae_all_iff.mpr fun i => Measure.tendsto_eval_ae_ae.eventually (F i).ae_mem

variable [DecidableEq I]

omit [Fintype I] in
theorem measurable_replace (i : I) :
    Measurable (fun z : ℝ × (I → ℝ) => update z.2 i z.1) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j = i
  · simpa [hj] using (measurable_fst : Measurable (@Prod.fst ℝ (I → ℝ)))
  simpa [comp_def, update_of_ne hj] using ((measurable_pi_apply j).comp
    (measurable_snd : Measurable (@Prod.snd ℝ (I → ℝ))))

/-- With finitely many independent draws from probability densities, replacing one bid by a fresh draw from that bidder's law preserves the entire distribution of profiles. -/
theorem replace_preserving (i : I) :
    MeasurePreserving (fun z : ℝ × (I → ℝ) => update z.2 i z.1)
      ((F i).μ.prod (joint F)) (joint F) := by
  refine ⟨measurable_replace i, Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  have pre : (fun z : ℝ × (I → ℝ) => update z.2 i z.1) ⁻¹' univ.pi s =
      s i ×ˢ univ.pi (update s i univ) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · simp [hj]
      simpa [update_of_ne hj] using h j
    rintro ⟨h,hs⟩ j
    by_cases hj : j = i
    · subst j
      simpa using h
    simpa [update_of_ne hj] using hs j
  rw [Measure.map_apply (measurable_replace i) (.univ_pi hs), pre, Measure.prod_prod,
    joint, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ
      (fun j => (F j).μ (update s i univ j)) (Finset.mem_univ i), update_self,
    measure_univ, one_mul, ← Finset.mul_prod_erase Finset.univ
      (fun j => (F j).μ (s j)) (Finset.mem_univ i)]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [update_of_ne (Finset.mem_erase.mp hj).1]

/-- For an integrable function of finitely many independent bids with densities, its expectation equals the average over one bid of its expectation with that bid fixed. -/
theorem resample (i : I) {g : (I → ℝ) → ℝ} (hg : Integrable g (joint F)) :
    (∫ r, g r ∂joint F) = ∫ t, ∫ r, g (update r i t) ∂joint F ∂(F i).μ := by
  have h := replace_preserving F i
  have hi := h.integrable_comp_of_integrable hg
  have he := integral_map h.measurable.aemeasurable (f := g) (by
    rw [h.map_eq]
    exact hg.aestronglyMeasurable)
  rw [h.map_eq] at he
  exact he.trans (integral_prod _ hi)

end
end Vohra.Continuous
