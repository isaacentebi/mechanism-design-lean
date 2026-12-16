module

public import Vohra.ReportLaws.Measurable
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-! A fixed prior can hide profitable cycles. With measurable singletons,
it detects every failure for arbitrary tables precisely when every type has
positive mass. Continuous tables on metric spaces allow a weaker condition. -/

namespace Vohra.ReportLaws
open IC MeasureTheory Finset Function
open scoped ENNReal
noncomputable section
variable {T : Type} [MeasurableSpace T] {U : Table T ℝ} {π : Measure T}

/-- Test integrable gains under every joint law with both marginals equal to π. -/
def NoProfitableAt (U : Table T ℝ) (π : Measure T) : Prop :=
  ∀ μ : Measure (T × T), μ.fst = π → μ.snd = π →
    Integrable (gross U) μ → ∫ z, gross U z ∂μ ≤ 0

/-- If every joint probability law with matching truth and report distributions and
integrable gains before charges gives nonpositive expected gain, this holds in particular
when both distributions equal any fixed probability law. -/
theorem NoProfitableLaw.at_prior (h : NoProfitableLaw U) (π : Measure T)
    [IsProbabilityMeasure π] : NoProfitableAt U π := by
  intro μ h₁ h₂ hi
  have hp : IsProbabilityMeasure μ := ⟨by rw [← Measure.fst_univ, h₁, measure_univ]⟩
  exact h μ hp (h₁.trans h₂.symm) hi

-- Leave all residual mass on the diagonal, where the gain vanishes.
/-- If the gain before charges is measurable and its integral is nonpositive whenever it is
integrable under a joint measure with both marginals equal to a fixed finite measure, the
same holds for any equal marginals dominated by that measure. -/
theorem NoProfitableAt.submeasure [IsFiniteMeasure π] (h : NoProfitableAt U π)
    (hg : Measurable (gross U)) {μ : Measure (T × T)} (he : μ.fst = μ.snd)
    (hb : μ.fst ≤ π) (hi : Integrable (gross U) μ) : ∫ z, gross U z ∂μ ≤ 0 := by
  let δ := (π - μ.fst).map (fun t => (t,t))
  have : IsFiniteMeasure μ.fst := isFiniteMeasure_of_le π hb
  have h₁ : (δ + μ).fst = π := by
    rw [Measure.fst_add, show δ.fst = π - μ.fst from
      (Measure.fst_map_prodMk measurable_id measurable_id).trans Measure.map_id,
      Measure.sub_add_cancel_of_le hb]
  have h₂ : (δ + μ).snd = π := by
    rw [Measure.snd_add, show δ.snd = π - μ.fst from
      (Measure.snd_map_prodMk measurable_id measurable_id).trans Measure.map_id,
      ← he, Measure.sub_add_cancel_of_le hb]
  have hz : gross U =ᵐ[δ] (fun _ => 0) := by
    refine (ae_map_iff (measurable_id.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun hg (measurable_const (a := (0 : ℝ))))).mpr ?_
    exact ae_of_all _ fun t => sub_self _
  have hd : Integrable (gross U) δ := (integrable_zero _ _ _).congr hz.symm
  have hsum := h (δ + μ) h₁ h₂ (integrable_add_measure.mpr ⟨hd,hi⟩)
  rwa [integral_add_measure hd hi, integral_congr_ae hz, integral_zero, zero_add] at hsum

-- Draw a finite tuple and choose a coordinate uniformly. Its report is
-- the coordinate selected by σ. The two marginals agree by reindexing.
private theorem permute_sample [IsFiniteMeasure π] (h : NoProfitableAt U π)
    (hg : Measurable (gross U)) {I : Type} [Fintype I] [Nonempty I] (σ : Equiv.Perm I)
    {ν : Measure (I → T)} (hb : ∀ i, ν.map (eval i) ≤ π)
    (hi : ∀ i, Integrable (fun x => gross U (x i, x (σ i))) ν) :
    ∫ x, ∑ i, gross U (x i, x (σ i)) ∂ν ≤ 0 := by
  let pair (i : I) (x : I → T) := (x i, x (σ i))
  have hm (i : I) : Measurable (pair i) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply (σ i))
  let μ := ∑ i, ν.map (pair i)
  have h₁ : μ.fst = ∑ i, ν.map (eval i) := by
    unfold μ Measure.fst
    rw [Measure.map_finset_sum measurable_fst.aemeasurable]
    exact sum_congr rfl fun i _ =>
      Measure.map_map measurable_fst (hm i)
  have h₂ : μ.snd = ∑ i, ν.map (eval i) := by
    unfold μ Measure.snd
    rw [Measure.map_finset_sum measurable_snd.aemeasurable,
      ← Equiv.sum_comp σ (fun i => ν.map (eval i))]
    exact sum_congr rfl fun i _ =>
      Measure.map_map measurable_snd (hm i)
  let c := (Fintype.card I : ℝ≥0∞)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht : c ≠ ∞ := ENNReal.natCast_ne_top _
  have he : (c⁻¹ • μ).fst = (c⁻¹ • μ).snd := by
    unfold Measure.fst Measure.snd
    rw [Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable, show Measure.map Prod.fst μ =
        Measure.map Prod.snd μ from h₁.trans h₂.symm]
  have hle : (c⁻¹ • μ).fst ≤ π := by
    rw [show (c⁻¹ • μ).fst = c⁻¹ • μ.fst from Measure.map_smul _ measurable_fst.aemeasurable, h₁]
    apply Measure.le_iff.mpr
    intro A _
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff hc ht, sum_apply]
    have := sum_le_sum (s := univ) (fun i _ => hb i A)
    simpa [c, nsmul_eq_mul] using this
  have hint (i : I) : Integrable (gross U) (ν.map (pair i)) :=
    (integrable_map_measure hg.aestronglyMeasurable (hm i).aemeasurable).mpr (hi i)
  have hμ : Integrable (gross U) μ :=
    integrable_finsetSum_measure.mpr (fun i _ => hint i)
  have hsum := h.submeasure hg he hle (hμ.smul_measure (ENNReal.inv_ne_top.mpr hc))
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv] at hsum
  have heq : ∫ z, gross U z ∂μ = ∫ x, ∑ i, gross U (x i, x (σ i)) ∂ν := by
    unfold μ
    rw [integral_finsetSum_measure (fun i _ => hint i), integral_finsetSum univ (fun i _ => hi i)]
    exact sum_congr rfl fun i _ => integral_map (hm i).aemeasurable hg.aestronglyMeasurable
  rw [← heq]
  exact le_of_not_gt fun hpos => (mul_pos (inv_pos.mpr (ENNReal.toReal_pos hc ht)) hpos).not_ge hsum

/-- On a second-countable type space with measurable open sets and jointly continuous gross gain,
if a prior gives every nonempty open set positive probability, real charges can make honesty
maximize value minus charge exactly when every joint law with both marginals equal to that prior
and integrable gross gain has nonpositive expected gain. -/
theorem full_support_iff [TopologicalSpace T] [SecondCountableTopology T]
    [OpensMeasurableSpace T] (π : Measure T) [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    (hg : Continuous (gross U)) : Implementable U ↔ NoProfitableAt U π := by
  constructor
  · rintro ⟨p,hp⟩
    exact (noProfitableLaw_of_honest hp
      (continuous_price hp fun _ => hg.continuousAt).measurable).at_prior π
  intro hl
  apply (finite_permutation_iff U).mpr
  intro S σ
  by_contra! hpos
  have : Nonempty S := (nonempty_of_profitable hpos).to_subtype
  let d (i : S) (x : S → T) := gross U (x i,x (σ i))
  let F (x : S → T) := ∑ i, d i x
  let B (x : S → T) := ∑ i, ‖d i x‖
  let a : S → T := Subtype.val
  have hd (i : S) : Continuous (d i) :=
    hg.comp ((continuous_apply i).prodMk (continuous_apply (σ i)))
  have hf : Continuous F := continuous_finsetSum _ fun i _ => hd i
  have hb : Continuous B := continuous_finsetSum _ fun i _ => (hd i).norm
  -- In this open neighborhood all gains are bounded and their sum
  -- stays strictly positive. No integrability away from it is needed.
  let G := {x | F a / 2 < F x} ∩ {x | B x < B a + 1}
  have ho : IsOpen G := (isOpen_lt continuous_const hf).inter (isOpen_lt hb continuous_const)
  have hp : 0 < F a := hpos
  have hG : G.Nonempty := ⟨a, half_lt_self hp, lt_add_of_pos_right (B a) zero_lt_one⟩
  let ρ := Measure.pi (fun _ : S => π)
  let ν := ρ.restrict G
  have hm : ∀ᵐ x ∂ν, x ∈ G := ae_restrict_mem ho.measurableSet
  have hi (i : S) : Integrable (d i) ν := by
    apply Integrable.of_bound (hd i).measurable.aestronglyMeasurable (B a + 1)
    filter_upwards [hm] with x hx
    have hle : ‖d i x‖ ≤ B x := single_le_sum (fun j _ => norm_nonneg (d j x)) (mem_univ i)
    exact hle.trans hx.2.le
  have hν (i : S) : ν.map (eval i) ≤ π :=
    (Measure.map_mono Measure.restrict_le_self (measurable_pi_apply i)).trans
      (measurePreserving_eval (fun _ : S => π) i).map_eq.le
  have hnp : ∫ x, F x ∂ν ≤ 0 := permute_sample hl hg.measurable σ hν hi
  have hle : (∫ _ : S → T, F a / 2 ∂ν) ≤ ∫ x, F x ∂ν :=
    integral_mono_ae (integrable_const _) (integrable_finsetSum _ fun i _ => hi i)
      (hm.mono fun _ hx => hx.1.le)
  rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ] at hle
  exact (mul_pos (ENNReal.toReal_pos (ho.measure_pos ρ hG).ne' (measure_ne_top ρ G))
    (half_pos hp)).not_ge (hle.trans hnp)

private theorem gain_zero_off_null {A : Set T} (hm : MeasurableSet A) (hn : π A = 0)
    (hu : ∀ t ∉ A, ∀ s, U t s = 0) (μ : Measure (T × T)) (hμ : μ.fst = π) :
    gross U =ᵐ[μ] (fun _ => 0) := by
  have hne : ∀ᵐ z ∂μ, z.1 ∉ A := by
    rw [ae_iff]
    simp only [not_not]
    change μ (Prod.fst ⁻¹' A) = 0
    rw [← Measure.fst_apply hm, hμ, hn]
  filter_upwards [hne] with z hz
  simp [gross, hu _ hz]

private theorem at_prior_of_zero (h : ∀ μ : Measure (T × T),
    μ.fst = π → gross U =ᵐ[μ] (fun _ => 0)) : NoProfitableAt U π := by
  intro μ hμ _ _
  rw [integral_congr_ae (h μ hμ), integral_zero]

/-- On a second-countable metric type space with measurable open sets, for jointly continuous real
values and quasilinear payoffs, a prior detects every failure of truthful pricing through positive
expected gross gain under some joint law with integrable gain and both marginals equal to that
prior exactly when every nonempty open set has positive probability (4.2.2). -/
theorem continuous_prior_iff [MetricSpace T] [SecondCountableTopology T]
    [OpensMeasurableSpace T] (π : Measure T) [IsProbabilityMeasure π] :
    (∀ U : Table T ℝ, Continuous (uncurry U) → (Implementable U ↔ NoProfitableAt U π)) ↔
      π.IsOpenPosMeasure := by
  constructor
  · intro h
    constructor
    rintro A hA ⟨a,ha⟩ hzero
    obtain ⟨b,hb⟩ := (Set.ne_univ_iff_exists_notMem A).mp
      (show A ≠ Set.univ by intro he; simp [he] at hzero)
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hA a ha
    -- Only truths inside the missing ball can gain by changing reports.
    let U : Table T ℝ := fun t s => max (r - dist t a) 0 * dist t s
    have hc : Continuous (uncurry U) :=
      ((continuous_const.sub (continuous_fst.dist continuous_const)).max continuous_const).mul
        (continuous_fst.dist continuous_snd)
    have hnull : NoProfitableAt U π := by
      apply at_prior_of_zero
      apply gain_zero_off_null hA.measurableSet hzero
      intro t ht s
      have hd : r ≤ dist t a := not_lt.mp fun hlt => ht (hball (Metric.mem_ball.mpr hlt))
      simp [U, max_eq_right (sub_nonpos.mpr hd)]
    obtain ⟨p,hp⟩ := (h U hc).mpr hnull
    have hpos : 0 < U a b := by
      have hne : a ≠ b := fun he => hb (he ▸ ha)
      simpa [U, max_eq_left hr.le] using mul_pos hr (dist_pos.mpr hne)
    have hn : 0 ≤ U b a := mul_nonneg (le_max_right _ _) dist_nonneg
    have hz (t : T) : U t t = 0 := by simp [U]
    have hcyc := hp.two_cycle a b
    rw [hz, hz, add_zero] at hcyc
    exact (add_pos_of_nonneg_of_pos hn hpos).not_ge hcyc
  · intro hπ U hu
    exact full_support_iff π (hu.sub (hu.comp (continuous_fst.prodMk continuous_fst)))

variable [MeasurableSingletonClass T] [IsProbabilityMeasure π]

private theorem countable_of_positive (hπ : ∀ t, 0 < π {t}) : Countable T := by
  apply Set.countable_univ_iff.mp
  exact (Measure.countable_meas_level_set_pos (μ := π) measurable_id).mono
    fun t _ => hπ t

/-- With measurable singletons and a prior giving every type positive probability, real charges
can make honesty maximize private value minus charge exactly when every joint law with both
marginals equal to that prior and integrable gross gain has nonpositive expected gain. -/
theorem positive_prior_iff (hπ : ∀ t, 0 < π {t}) (U : Table T ℝ) :
    Implementable U ↔ NoProfitableAt U π := by
  have : Countable T := countable_of_positive hπ
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  have : π.IsOpenPosMeasure := by
    constructor
    rintro A _ ⟨a,ha⟩
    exact ((hπ a).trans_le (measure_mono (Set.singleton_subset_iff.mpr ha))).ne'
  exact full_support_iff π continuous_of_discreteTopology

/-- If singletons are measurable and a prior assigns zero probability to some type, a jointly
measurable table of zeros and ones can admit no charges making honesty maximize value minus charge
even though every reporting plan for that prior gives zero gross gain almost surely. -/
theorem missed_type {a : T} (ha : π {a} = 0) :
    ∃ U : Table T ℝ, Measurable (uncurry U) ∧ (∀ t s, U t s = 0 ∨ U t s = 1) ∧
      ¬ Implementable U ∧ ∀ μ : Measure (T × T), μ.fst = π → gross U =ᵐ[μ] (fun _ => 0) := by
  classical
  obtain ⟨b,hb⟩ : ∃ b, b ≠ a := by
    by_contra! h
    have hu : ({a} : Set T) = Set.univ := Set.eq_univ_of_forall h
    simp [hu] at ha
  let U : Table T ℝ := fun t s => if t = a ∧ s = b then 1 else 0
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite
      (((measurableSet_singleton a).preimage measurable_fst).inter
        ((measurableSet_singleton b).preimage measurable_snd)) measurable_const measurable_const
  · intro t s
    unfold U
    split <;> simp
  · rintro ⟨p,hp⟩
    apply (zero_lt_one : (0 : ℝ) < 1).not_ge
    simpa [U, hb, hb.symm] using hp.two_cycle a b
  · apply gain_zero_off_null (measurableSet_singleton a) ha
    intro t ht s
    simp [U, show t ≠ a from ht]

/-- With measurable singletons and payoff equal to any real private value minus charge, a prior
detects every failure of truthful pricing through positive expected gross gain under some joint
law with integrable gain and both marginals equal to that prior exactly when each type has
positive probability (4.2.2). -/
theorem fixed_prior_iff (π : Measure T) [IsProbabilityMeasure π] :
    (∀ U : Table T ℝ, Implementable U ↔ NoProfitableAt U π) ↔ ∀ t, 0 < π {t} := by
  refine ⟨?_, fun hπ => positive_prior_iff hπ⟩
  intro h a
  by_contra! ha
  obtain ⟨U,_,_,hn,hz⟩ := missed_type (nonpos_iff_eq_zero.mp ha)
  exact hn ((h U).mpr (at_prior_of_zero hz))

/-- On any uncountable type space with measurable singletons, every fixed probability prior misses a failure of quasilinear implementation for a jointly measurable table. -/
theorem uncountable_prior [Uncountable T] (π : Measure T) [IsProbabilityMeasure π] :
    ∃ U : Table T ℝ, Measurable (uncurry U) ∧ ¬ Implementable U ∧ NoProfitableAt U π := by
  have hn : ¬ ∀ a, 0 < π {a} := fun h => not_countable (countable_of_positive h)
  push Not at hn
  obtain ⟨a,ha⟩ := hn
  obtain ⟨U,hm,_,hu,hz⟩ := missed_type (nonpos_iff_eq_zero.mp ha)
  exact ⟨U,hm,hu,at_prior_of_zero hz⟩

/-- On an infinite type space with measurable singletons, a probability law assigning equal mass to all types must give each type mass zero. -/
theorem equal_masses_zero [Infinite T] (h : ∀ s t, π {s} = π {t}) (a : T) : π {a} = 0 := by
  by_contra hn
  exact measure_ne_top π Set.univ (Set.infinite_univ.meas_eq_top
    ⟨π {a},hn,fun t _ => (h a t).le⟩)

/-- No probability law on a countably infinite space with measurable singletons assigns equal mass to every type. -/
theorem no_uniform_countable [Infinite T] [Countable T] (π : Measure T)
    [IsProbabilityMeasure π] : ¬ ∀ s t, π {s} = π {t} := by
  intro h
  have : NullSingletonClass π := ⟨equal_masses_zero h⟩
  exact one_ne_zero ((measure_univ (μ := π)).symm.trans (Set.countable_univ.measure_zero π))

end
end Vohra.ReportLaws
