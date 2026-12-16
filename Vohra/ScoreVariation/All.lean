module

public import Vohra.ContinuousIron.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Section 6.2.7.  Vary a minimizing score without ever integrating the
square of the virtual value. -/

namespace Vohra.ContinuousIron
open MeasureTheory Set Filter Topology
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {v w : ℝ → ℝ}

namespace Variation

omit [IsProbabilityMeasure μ] in
private theorem weighted {q : ℝ → ℝ} (hq : Score q) (hv : Integrable v μ) :
    Integrable (fun t => v t * q t) μ := by
  obtain ⟨K, hK⟩ := hq.bound
  refine hv.mul_bdd hq.mono.measurable.aestronglyMeasurable (c := K) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (hq.nn t)]
  exact hK t

private theorem integrable (hw : Score w) : Integrable w μ := by
  simpa using weighted hw (integrable_const (μ := μ) (1 : ℝ))

-- Allow either sign of a, provided small positive steps are feasible.
private theorem direction (hp : Projection μ v w) (hv : Integrable v μ)
    {q : ℝ → ℝ} (hq : Score q) (a : ℝ)
    (h : ∀ᶠ e : ℝ in 𝓝[>] 0, Score (fun t => w t + e * a * q t)) :
    a * residual μ v w q ≤ 0 := by
  have hw := integrable (μ := μ) hp.score
  have hwloss : Integrable (fun t => (w t)^2 - 2 * v t * w t) μ := by
    simp only [sq]
    exact (weighted hp.score hw).sub (weighted hp.score (hv.const_mul 2))
  have hq₂ := weighted hq (integrable (μ := μ) hq)
  have hr : Integrable (fun t => (v t - w t) * q t) μ := weighted hq (hv.sub hw)
  let B := ∫ t, q t * q t ∂μ
  have expand (e : ℝ) : loss μ v (fun t => w t + e * a * q t) =
      loss μ v w + ((e * a)^2 * B - (2 * e * a) * residual μ v w q) := by
    unfold loss B residual
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub' (hq₂.const_mul _) (hr.const_mul _),
      ← integral_add hwloss ((hq₂.const_mul _).sub (hr.const_mul _))]
    apply integral_congr_ae
    filter_upwards with t
    simp only [Pi.sub_apply]
    ring
  have lim : Tendsto (fun e : ℝ => e * (a^2 * B)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0 : ℝ)) (a := 0) tendsto_id).mul_const (a^2 * B)
  suffices 2 * (a * residual μ v w q) ≤ 0 by linarith
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with e hz he
  have hmin := hp.minimal _ hz
  rw [expand, le_add_iff_nonneg_right, sub_nonneg] at hmin
  apply le_of_mul_le_mul_left _ (show 0 < e from he)
  linarith only [hmin]

end Variation

/-- For any probability law on real types and integrable virtual value v, if w minimizes the
mean of w² − 2vw among bounded nonnegative nondecreasing scores, replacing v by w cannot lower
expected surplus for any bounded nonnegative nondecreasing allocation. -/
theorem Projection.upper (hp : Projection μ v w) (hv : Integrable v μ)
    (q : ℝ → ℝ) (hq : Score q) : residual μ v w q ≤ 0 := by
  suffices 1 * residual μ v w q ≤ 0 by simpa using this
  apply Variation.direction hp hv hq
  obtain ⟨W, hW⟩ := hp.score.bound
  obtain ⟨Q, hQ⟩ := hq.bound
  simp only [mul_one]
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' := (show 0 < e from he).le
  exact ⟨fun _ _ hst => add_le_add (hp.score.mono hst)
    (mul_le_mul_of_nonneg_left (hq.mono hst) he'),
    fun t => add_nonneg (hp.score.nn t) (mul_nonneg he' (hq.nn t)),
    W + e * Q, fun t => add_le_add (hW t) (mul_le_mul_of_nonneg_left (hQ t) he')⟩

namespace Variation

private def ramp (w : ℝ → ℝ) (c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  min 1 (max 0 (n * (w t - c)))

private theorem ramp_score (hw : Score w) (c : ℝ) (n : ℕ) : Score (ramp w c n) := by
  refine ⟨fun s t hst => ?_, fun _ => le_min zero_le_one (le_max_left _ _),
    1, fun _ => min_le_left _ _⟩
  exact min_le_min le_rfl (max_le_max le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (hw.mono hst) c) (Nat.cast_nonneg n)))

-- As a function of the old score the new score has slopes 1, 1 - e*n and 1
-- below, within and above the ramp, respectively.
private theorem lower (hw : Score w) {c : ℝ} (hc : 0 ≤ c) (n : ℕ)
    {e : ℝ} (he : 0 ≤ e) (hen : e * n ≤ 1) :
    Score (fun t => w t + e * (-1) * ramp w c n t) := by
  have eq (t : ℝ) : w t + e * (-1) * ramp w c n t =
      max (w t - e) (min (w t) ((1 - e * n) * w t + e * n * c)) := by
    rw [ramp, mul_neg_one, neg_mul, ← sub_eq_add_neg, mul_min_of_nonneg _ _ he,
      mul_one, ← max_sub_sub_left, mul_max_of_nonneg _ _ he, mul_zero,
      ← min_sub_sub_left, sub_zero]
    congr 2
    ring
  simp_rw [eq]
  obtain ⟨K, hK⟩ := hw.bound
  have hm := sub_nonneg.mpr hen
  refine ⟨?_, ?_, K, ?_⟩
  · intro s t hst
    have h := hw.mono hst
    exact max_le_max (sub_le_sub_right h e) (min_le_min h
      (add_le_add_left (mul_le_mul_of_nonneg_left h hm) _))
  · intro t
    exact le_max_of_le_right (le_min (hw.nn t) (add_nonneg
      (mul_nonneg hm (hw.nn t)) (mul_nonneg (mul_nonneg he (Nat.cast_nonneg n)) hc)))
  · exact fun t => max_le ((sub_le_self _ he).trans (hK t)) ((min_le_left _ _).trans (hK t))

private theorem ramp_zero (hp : Projection μ v w) (hv : Integrable v μ)
    {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : residual μ v w (ramp w c n) = 0 := by
  have hq := ramp_score hp.score c n
  refine le_antisymm (hp.upper hv _ hq) ?_
  suffices (-1) * residual μ v w (ramp w c n) ≤ 0 by simpa using this
  apply direction hp hv hq
  have small : ∀ᶠ e : ℝ in 𝓝 0, e * n < 1 :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const (by simp)
  filter_upwards [small.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with e hen he
  exact lower hp.score hc n (show 0 < e from he).le hen.le

private theorem ramp_limit (hw : Score w) (hv : Integrable v μ) (c : ℝ) :
    Tendsto (fun n => residual μ v w (ramp w c n)) atTop
      (𝓝 (∫ t in {t | c < w t}, (v t - w t) ∂μ)) := by
  have hi : Integrable (fun t => v t - w t) μ := hv.sub (integrable hw)
  rw [← integral_indicator (measurableSet_lt measurable_const hw.mono.measurable)]
  unfold residual
  refine tendsto_integral_of_dominated_convergence (fun t => ‖v t - w t‖)
    (fun n => (weighted (ramp_score hw c n) hi).aestronglyMeasurable) hi.norm ?_ ?_
  · intro n
    filter_upwards with t
    rw [norm_mul, Real.norm_eq_abs (ramp _ _ _ _), abs_of_nonneg ((ramp_score hw c n).nn t)]
    exact mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _)
  filter_upwards with t
  apply tendsto_const_nhds.congr'
  by_cases ht : c < w t
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1 / (w t - c)))] with n hn
    have h : 1 ≤ (n : ℝ) * (w t - c) := (div_le_iff₀ (sub_pos.mpr ht)).mp hn
    rw [indicator_of_mem ht, ramp, min_eq_left (le_max_of_le_right h), mul_one]
  · filter_upwards with n
    have h := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n)
      (sub_nonpos.mpr (le_of_not_gt ht))
    rw [indicator_of_notMem ht, ramp, max_eq_left h, min_eq_right zero_le_one, mul_zero]

end Variation

/-- For any probability law on real types and integrable virtual value v, if w minimizes the
mean of w² − 2vw among bounded nonnegative nondecreasing scores, v and w have equal integrals
over the types whose score w strictly exceeds any given nonnegative cutoff. -/
theorem Projection.above (hp : Projection μ v w) (hv : Integrable v μ) : Above μ v w := by
  intro c hc
  have h := Variation.ramp_limit hp.score hv c
  simp_rw [Variation.ramp_zero hp hv hc] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end
end Vohra.ContinuousIron
