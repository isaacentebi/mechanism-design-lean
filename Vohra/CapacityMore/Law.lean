module

public import Vohra.Continuous.Payments

@[expose] public section

/-! Page 158, continuous types. A report consists of marginal value
then capacity. Draw capacity from any probability measure on [0,C],
then draw value from a conditional density on [a,b]. -/

namespace Vohra.Capacity.Interval
open MeasureTheory Set Function
noncomputable section

abbrev Report := ℝ × ℝ

def domain (a b C : ℝ) : Set Report := Icc a b ×ˢ Icc 0 C

structure Law (a b C : ℝ) where
  capacity : Measure ℝ
  probability : IsProbabilityMeasure capacity
  support : ∀ᵐ c ∂capacity, c ∈ Icc 0 C
  conditional : ℝ → Vohra.Continuous.Law a b
  measurable : Measurable (fun t : Report => (conditional t.2).pdf t.1)

attribute [instance] Law.probability

variable {a b C : ℝ}

namespace Law
variable (F : Law a b C)

include F in
theorem le : a ≤ b := (F.conditional 0).le

include F in
theorem nonneg : 0 ≤ C := by
  obtain ⟨_,h⟩ := F.support.exists
  exact h.1.trans h.2

def density (t : Report) := ENNReal.ofReal ((F.conditional t.2).pdf t.1)

theorem density_measurable : Measurable F.density := F.measurable.ennreal_ofReal

def μ : Measure Report := ((volume.restrict (Ioc a b)).prod F.capacity).withDensity F.density

instance : IsProbabilityMeasure F.μ where
  measure_univ := by
    have hc (c : ℝ) : (∫⁻ v in Ioc a b, F.density (v,c)) = 1 := by
      have h := measure_univ (μ := (F.conditional c).μ)
      rw [Vohra.Continuous.Law.μ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at h
      exact h
    rw [μ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod_symm _ F.density_measurable.aemeasurable]
    simp [hc]

theorem ae_mem : ∀ᵐ t ∂F.μ, t ∈ domain a b C := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have hv : ∀ᵐ v ∂volume.restrict (Ioc a b), v ∈ Icc a b :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h
  exact (Measure.quasiMeasurePreserving_fst.ae hv).and
    (Measure.quasiMeasurePreserving_snd.ae F.support)

def mean (g : Report → ℝ) (c : ℝ) := ∫ v, g (v,c) ∂(F.conditional c).μ

private theorem mean_eq (g : Report → ℝ) (c : ℝ) :
    F.mean g c = ∫ v in Ioc a b, (F.density (v,c)).toReal • g (v,c) := by
  have hm : Measurable (fun v => F.density (v,c)) :=
    F.density_measurable.comp (measurable_id.prodMk measurable_const)
  exact integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun v => g (v,c))

/-- For any integrable function of the type pair, expectation under the joint law is the integral of the conditional means over capacities, and this outer integral exists. -/
theorem conditional_mean {g : Report → ℝ} (hg : Integrable g F.μ) :
    Integrable (F.mean g) F.capacity ∧ (∫ t, g t ∂F.μ) = ∫ c, F.mean g c ∂F.capacity := by
  have hlt : ∀ᵐ t ∂(volume.restrict (Ioc a b)).prod F.capacity, F.density t < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [μ, integrable_withDensity_iff_integrable_smul' F.density_measurable hlt] at hg
  rw [μ, integral_withDensity_eq_integral_toReal_smul F.density_measurable hlt]
  rw [funext (F.mean_eq g)]
  exact ⟨hg.integral_prod_right,integral_prod_symm _ hg⟩

def score (t : Report) := (F.conditional t.2).virtual t.1

def Positive := ∀ᵐ c ∂F.capacity, (F.conditional c).Positive

def Regular := MonotoneOn F.score (domain a b C)

/-- A jointly measurable density of value given capacity makes the conditional virtual score measurable on the report plane. -/
theorem score_measurable : Measurable F.score := by
  have hc : Measurable (fun t : Report => (F.conditional t.2).cdf t.1) :=
    Vohra.Continuous.measurable_interval (l := fun _ => a)
      (g := fun (t : Report) v => (F.conditional t.2).pdf v) measurable_const measurable_fst
      (F.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact measurable_fst.fun_sub ((measurable_const.fun_sub hc).fun_div F.measurable)

private theorem cdf_bounds (G : Vohra.Continuous.Law a b) {v : ℝ} (hv : v ∈ Icc a b) :
    0 ≤ G.cdf v ∧ G.cdf v ≤ 1 := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] G.pdf := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact G.nonneg t (Ioc_subset_Icc_self ht)
  exact ⟨intervalIntegral.integral_nonneg hv.1 fun t ht =>
    G.nonneg t ⟨ht.1,ht.2.trans hv.2⟩,
    (intervalIntegral.integral_mono_interval le_rfl hv.1 hv.2 hn G.integrable).trans_eq G.total⟩

private theorem score_bound (t : Report) (ht : t.1 ∈ Icc a b) :
    ‖(F.density t).toReal • F.score t‖ ≤ (F.density t).toReal * max |a| |b| + 1 := by
  let G := F.conditional t.2
  have nn := G.nonneg _ ht
  change ‖(ENNReal.ofReal (G.pdf t.1)).toReal • G.virtual t.1‖ ≤
    (ENNReal.ofReal (G.pdf t.1)).toReal * max |a| |b| + 1
  rw [ENNReal.toReal_ofReal nn, smul_eq_mul, Real.norm_eq_abs]
  rcases nn.eq_or_lt with hz | hp
  · rw [← hz]
    simp
  obtain ⟨hl,hu⟩ := cdf_bounds G ht
  rw [Vohra.Continuous.Law.virtual, mul_sub, mul_div_cancel₀ _ hp.ne']
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left (abs_le_max_abs_abs ht.1 ht.2) hp.le
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  exact sub_le_self _ hl

/-- On a compact value interval, a jointly measurable conditional density gives an integrable virtual value even if the score is unbounded or irregular. -/
theorem score_integrable : Integrable F.score F.μ := by
  let ν := (volume.restrict (Ioc a b)).prod F.capacity
  have hlt : ∀ᵐ t ∂ν, F.density t < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hd : Integrable (fun t => (F.density t).toReal) ν := by
    have h := (integrable_withDensity_iff_integrable_smul' F.density_measurable hlt).mp
      (integrable_const (1:ℝ) : Integrable _ F.μ)
    simpa only [smul_eq_mul, mul_one] using h
  rw [μ,integrable_withDensity_iff_integrable_smul' F.density_measurable hlt]
  refine ((hd.mul_const (max |a| |b|)).add (integrable_const (1:ℝ))).mono'
    (F.density_measurable.ennreal_toReal.fun_smul F.score_measurable).aestronglyMeasurable ?_
  have hv : ∀ᵐ v ∂volume.restrict (Ioc a b), v ∈ Icc a b :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h
  exact (Measure.quasiMeasurePreserving_fst.ae hv).mono fun t ht => F.score_bound t ht

end Law
end
end Vohra.Capacity.Interval
