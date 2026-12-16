module

public import Vohra.MonotoneFit.All
public import Vohra.PoolEquality.All
public import Vohra.ScoreVariation.All
public import Vohra.ContinuousCuts.Tails

@[expose] public section

namespace Vohra.ContinuousIron
open MeasureTheory Set Vohra.Continuous
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {v w q : ℝ → ℝ} {a b : ℝ}

omit [IsProbabilityMeasure μ] in
theorem Score.norm_bound (h : Score w) : ∃ K : ℝ, ∀ᵐ t ∂μ, ‖w t‖ ≤ K := by
  obtain ⟨K,hK⟩ := h.bound
  refine ⟨K,Filter.Eventually.of_forall fun t => ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (h.nn t)]
  exact hK t

theorem Score.integrable (h : Score w) : Integrable w μ := by
  obtain ⟨K,hK⟩ := h.norm_bound (μ := μ)
  exact .of_bound h.mono.measurable.aestronglyMeasurable K hK

omit [IsProbabilityMeasure μ] in
theorem Score.weighted (h : Score q) (hv : Integrable v μ) :
    Integrable (fun t => v t * q t) μ := by
  obtain ⟨K,hK⟩ := h.norm_bound (μ := μ)
  exact hv.mul_bdd h.mono.measurable.aestronglyMeasurable hK

theorem residual_eq (hv : Integrable v μ) (hw : Score w) (hq : Score q) :
    residual μ v w q = (∫ t, v t * q t ∂μ) - ∫ t, w t * q t ∂μ := by
  unfold residual
  simp only [sub_mul]
  exact integral_sub (hq.weighted hv) (hq.weighted hw.integrable)

/-- A least-loss nonnegative monotone score for an integrable raw value
bounds expected surplus from above for every bounded nonnegative monotone
allocation, with equality when ties are treated alike and zero never wins. -/
theorem Projection.ironed (hp : Projection μ v w) (hv : Integrable v μ) :
    Ironed μ v w :=
  ⟨hp.score, hp.upper hv, (hp.above hv).pools hv hp.score⟩

/-- Under any probability law on real types, an integrable raw score
bounded above almost surely admits a bounded monotone nonnegative ironed
score, even when the lower tail has no finite bound. -/
theorem exists_ironed (hv : Integrable v μ) (B : ℝ) (hb : ∀ᵐ t ∂μ, v t ≤ B) :
    ∃ w, Ironed μ v w := by
  obtain ⟨w,hw⟩ := exists_projection μ hv B hb
  exact ⟨w,hw.ironed hv⟩

/-- On a compact type interval the virtual value never exceeds the
upper endpoint, including reports with zero density under Lean's division. -/
theorem virtual_le (F : Law a b) {t : ℝ} (ht : t ∈ Icc a b) : F.virtual t ≤ b := by
  have hc : F.cdf t ≤ 1 := (Cuts.tail_miss F ht).symm.le.trans (sub_le_self _ measureReal_nonneg)
  exact (sub_le_self _ (div_nonneg (sub_nonneg.mpr hc) (F.nonneg _ ht))).trans ht.2

/-- Every density positive almost everywhere on a compact type interval
has ironed scores for its virtual value, with no regularity assumption. -/
theorem virtual_ironed (F : Law a b) (hf : F.Positive) : ∃ w, Ironed F.μ F.virtual w :=
  exists_ironed (F.virtual_integrable hf) b (F.ae_mem.mono fun _ h => virtual_le F h)

end
end Vohra.ContinuousIron
