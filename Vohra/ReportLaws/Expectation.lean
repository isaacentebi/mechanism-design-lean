module

public import Vohra.IC.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Reporting laws place the truth first and the report second.
Only the difference in gross values has to be integrable. -/

namespace Vohra.ReportLaws
open IC MeasureTheory Filter Topology
noncomputable section
variable {T : Type}

/-- Increase in gross value from reporting the second coordinate. -/
def gross (U : Table T ℝ) (z : T × T) := U z.1 z.2 - U z.1 z.1

variable [MeasurableSpace T] {U : Table T ℝ} {μ : Measure (T × T)}

/-- Every joint probability law preserving the type distribution is tested. -/
def NoProfitableLaw (U : Table T ℝ) : Prop :=
  ∀ μ : Measure (T × T), IsProbabilityMeasure μ → μ.fst = μ.snd →
    Integrable (gross U) μ → ∫ z, gross U z ∂μ ≤ 0

private def clip (n : ℕ) (x : ℝ) := min (max x (-n : ℝ)) (n : ℝ)

private theorem clip_bound (n : ℕ) (x : ℝ) : ‖clip n x‖ ≤ (n : ℝ) := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_min (le_max_right _ _) (by simp), min_le_right _ _⟩

private theorem clip_eventually (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, clip n x = x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
  obtain ⟨hl,hu⟩ := abs_le.mp hn
  rw [clip, max_eq_left hl, min_eq_left hu]

-- Clipping preserves the one-sided bound with slack |d|. This keeps the
-- negative part of the approximating gain under control even for huge prices.
private theorem clip_domination (n : ℕ) {d a b : ℝ} (hd : d ≤ b - a) :
    ‖min d (clip n b - clip n a)‖ ≤ |d| := by
  have ha : a ≤ b + |d| := by linarith [neg_abs_le d]
  have hc : clip n a ≤ clip n b + |d| := by
    unfold clip
    rw [min_add, max_add]
    exact min_le_min (max_le_max ha (le_add_of_nonneg_right (abs_nonneg d)))
      (le_add_of_nonneg_right (abs_nonneg d))
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_min (neg_abs_le d) (by linarith), (min_le_left _ _).trans (le_abs_self d)⟩

/-- On any measurable type space with a finite joint measure giving truth and report the same
distribution, if honesty maximizes value minus charge and charges are measurable almost everywhere
under that distribution, the integral of any integrable gross gain is nonpositive even if charges
have no finite mean. -/
theorem expected_gain_nonpos [IsFiniteMeasure μ] {p : T → ℝ} (hp : Honest U p)
    (hm : AEMeasurable p μ.fst) (he : μ.fst = μ.snd) (hi : Integrable (gross U) μ) :
    ∫ z, gross U z ∂μ ≤ 0 := by
  have hg (z : T × T) : gross U z ≤ p z.2 - p z.1 := by
    unfold gross
    linarith [hp z.1 z.2]
  let q (n : ℕ) (t : T) := clip n (p t)
  let D (n : ℕ) (z : T × T) := q n z.2 - q n z.1
  let F (n : ℕ) (z : T × T) := min (gross U z) (D n z)
  have hc (n : ℕ) (f : T × T → T) (hf : Measurable f) (h : μ.map f = μ.fst) :
      Integrable (fun z => q n (f z)) μ ∧
        ∫ z, q n (f z) ∂μ = ∫ t, q n t ∂μ.fst := by
    have hq : AEMeasurable (q n) (μ.map f) := by
      rw [h]
      exact (hm.max aemeasurable_const).min aemeasurable_const
    refine ⟨Integrable.of_bound (hq.comp_measurable hf).aestronglyMeasurable (n : ℝ)
      (ae_of_all _ fun z => clip_bound n _), ?_⟩
    rw [← integral_map hf.aemeasurable hq.aestronglyMeasurable, h]
  have hd (n : ℕ) : Integrable (D n) μ ∧ ∫ z, D n z ∂μ = 0 := by
    obtain ⟨h₁,e₁⟩ := hc n Prod.fst measurable_fst rfl
    obtain ⟨h₂,e₂⟩ := hc n Prod.snd measurable_snd he.symm
    exact ⟨h₂.sub h₁, by unfold D; rw [integral_sub h₂ h₁, e₂, e₁, sub_self]⟩
  have hf (n : ℕ) : Integrable (F n) μ := hi.inf (hd n).1
  have hlim : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 (∫ z, gross U z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |gross U z|)
      (fun n => (hf n).aestronglyMeasurable) hi.abs
      (fun n => ae_of_all _ fun z => clip_domination n (hg z)) (ae_of_all _ fun z => ?_)
    apply EventuallyEq.tendsto
    filter_upwards [clip_eventually (p z.1), clip_eventually (p z.2)] with n h₁ h₂
    exact show min (gross U z) (clip n (p z.2) - clip n (p z.1)) = gross U z by
      rw [h₁, h₂, min_eq_left (hg z)]
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun n =>
    (integral_mono (hf n) (hd n).1 (fun _ => min_le_right _ _)).trans (hd n).2.le

/-- On any measurable type space, if measurable charges make honesty maximize value minus charge,
every joint probability law giving truth and report the same distribution and having integrable
gross gain has nonpositive expected gross gain. -/
theorem noProfitableLaw_of_honest {p : T → ℝ} (hp : Honest U p) (hm : Measurable p) :
    NoProfitableLaw U := by
  intro μ hμ he hi
  exact expected_gain_nonpos hp hm.aemeasurable he hi

end
end Vohra.ReportLaws
