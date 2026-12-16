module

public import Vohra.Continuous.Approximation

@[expose] public section

/-! Section 6.2.7, p. 134.  A monotone score may put positive probability
on a single level.  At almost every such bid the score has already reached
that level strictly to the left, so lower grid endpoints preserve the tie. -/

namespace Vohra.Continuous.Grid
open MeasureTheory Set Function Filter
open scoped Topology
noncomputable section

private theorem low_eventually_iff (F : Law 0 1) {P : ℝ → Prop}
    (hP : ∀ ⦃x y⦄, x ≤ y → P x → P y) :
    ∀ᵐ t ∂F.μ, ∀ᶠ n in atTop, P (low (index n t)) ↔ P t := by
  let S := {t | P t ∧ ¬ ∃ x < t, P x}
  have hs : S.Subsingleton := by
    intro x hx y hy
    exact le_antisymm (le_of_not_gt fun h => hx.2 ⟨y, h, hy.1⟩)
      (le_of_not_gt fun h => hy.2 ⟨x, h, hx.1⟩)
  have ha : F.μ ≪ volume := (withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [F.ae_mem, measure_eq_zero_iff_ae_notMem.mp (ha (hs.measure_zero volume))]
    with t ht hS
  by_cases hp : P t
  · have hex : ∃ x < t, P x := by_contra fun h => hS ⟨hp, h⟩
    obtain ⟨x, hxt, hx⟩ := hex
    have hl := (low_tendsto ht).mono_right nhdsWithin_le_nhds
    filter_upwards [hl.eventually_const_lt hxt] with n hn
    exact ⟨fun _ => hp, fun _ => hP hn.le hx⟩
  exact Eventually.of_forall fun n => ⟨hP (contains n ht).1, fun h => (hp h).elim⟩

/-- Under a unit-interval density, the lower-endpoint samples of a nondecreasing score almost surely eventually agree with the original score on both weak and strict comparisons to any fixed real level. -/
theorem sampled_cutoff (F : Law 0 1) {w : ℝ → ℝ} (hw : Monotone w) (c : ℝ) :
    ∀ᵐ t ∂F.μ, ∀ᶠ n in atTop, (c ≤ w (low (index n t)) ↔ c ≤ w t) ∧
      (c < w (low (index n t)) ↔ c < w t) := by
  filter_upwards [low_eventually_iff F (P := fun x => c ≤ w x)
      (fun _ _ h hc => hc.trans (hw h)),
    low_eventually_iff F (P := fun x => c < w x)
      (fun _ _ h hc => hc.trans_le (hw h))] with t hle hlt
  exact hle.and hlt

variable {I : Type} [Fintype I] [DecidableEq I] (F : I → Law 0 1)
  (w : I → ℝ → ℝ) (hw : ∀ i, Monotone (w i))

include hw in
private theorem opponent_cutoff {i j : I} (hne : i ≠ j) :
    ∀ᵐ r ∂joint F, ∀ᶠ n in atTop,
      (w j (r j) ≤ w i (low (index n (r i))) ↔ w j (r j) ≤ w i (r i)) ∧
      (w j (r j) < w i (low (index n (r i))) ↔ w j (r j) < w i (r i)) := by
  let p (r : I → ℝ) := ∀ᶠ n in atTop,
    (w j (r j) ≤ w i (low (index n (r i))) ↔ w j (r j) ≤ w i (r i)) ∧
    (w j (r j) < w i (low (index n (r i))) ↔ w j (r j) < w i (r i))
  have hm : MeasurableSet {r | p r} := by
    simp only [p, eventually_atTop]
    refine Measurable.setOf (Measurable.exists fun _ => Measurable.forall fun n =>
      measurable_const.imp ?_)
    have mi := (hw i).measurable.comp (measurable_pi_apply (X := fun _ : I => ℝ) i)
    have mj := (hw j).measurable.comp (measurable_pi_apply (X := fun _ : I => ℝ) j)
    have ml : Monotone fun t => w i (low (index n t)) :=
      (hw i).comp ((low_strict n).monotone.comp (index_mono n))
    have mk := ml.measurable.comp (measurable_pi_apply (X := fun _ : I => ℝ) i)
    exact ((mj.le' mk).iff (mj.le' mi)).and ((mj.lt mk).iff (mj.lt mi))
  have hj := replace_preserving F j
  change ∀ᵐ r ∂joint F, p r
  rw [← hj.map_eq, ae_map_iff hj.measurable.aemeasurable hm]
  apply (Measure.ae_prod_iff_ae_ae (hm.preimage hj.measurable)).mpr
  filter_upwards with t
  have hc := (Measure.tendsto_eval_ae_ae (μ := fun k => (F k).μ) (i := i)).eventually
    (sampled_cutoff (F i) (hw i) (w j t))
  filter_upwards [hc] with r hr
  simpa only [p, update_self, update_of_ne hne] using hr

include hw in
/-- For finitely many independent bids with densities on [0,1] and nondecreasing real scores,
sampling scores at the left endpoints of shrinking equal cells eventually preserves all signs
and pairwise rankings, including ties, at almost every bid profile. -/
theorem sampled_order :
    ∀ᵐ r ∂joint F, ∀ᶠ n in atTop,
      (∀ i, (0 ≤ w i (low (index n (r i))) ↔ 0 ≤ w i (r i)) ∧
        (0 < w i (low (index n (r i))) ↔ 0 < w i (r i))) ∧
      ∀ i j, w i (low (index n (r i))) ≤ w j (low (index n (r j))) ↔
        w i (r i) ≤ w j (r j) := by
  have hz : ∀ᵐ r ∂joint F, ∀ i, ∀ᶠ n in atTop,
      (0 ≤ w i (low (index n (r i))) ↔ 0 ≤ w i (r i)) ∧
      (0 < w i (low (index n (r i))) ↔ 0 < w i (r i)) := by
    refine ae_all_iff.mpr fun i => ?_
    exact (Measure.tendsto_eval_ae_ae (μ := fun k => (F k).μ) (i := i)).eventually
      (sampled_cutoff (F i) (hw i) 0)
  have hrank : ∀ᵐ r ∂joint F, ∀ i j, ∀ᶠ n in atTop,
      w i (low (index n (r i))) ≤ w j (low (index n (r j))) ↔ w i (r i) ≤ w j (r j) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i = j
    · simp [h]
    filter_upwards [ae_box F, opponent_cutoff F w hw h, opponent_cutoff F w hw (Ne.symm h)]
      with r hr hi hj
    filter_upwards [hi, hj] with n hni hnj
    constructor
    · intro he
      exact le_of_not_gt fun ht => ((hni.2.mpr ht).not_ge
        (he.trans (hw j (contains n (hr j)).1)))
    exact fun he => (hw i (contains n (hr i)).1).trans (hnj.1.mpr he)
  filter_upwards [hz, hrank] with r h0 hp
  exact (eventually_all.mpr h0).and
    (eventually_all.mpr fun i => eventually_all.mpr (hp i))

end
end Vohra.Continuous.Grid
