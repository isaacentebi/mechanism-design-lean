module

public import Vohra.CapacityMore.Law

@[expose] public section

/-! The finite product over bidders uses the joint law of both private
coordinates. Integrating out a single bidder resamples the whole pair. -/

namespace Vohra.Capacity.Interval
open MeasureTheory Set Function
noncomputable section

variable {a b C : ℝ} {I : Type}

def InBox (a b C : ℝ) (r : I → Report) := ∀ i, r i ∈ domain a b C

theorem InBox.update [DecidableEq I] {r : I → Report} (hr : InBox a b C r)
    (i : I) {t : Report} (ht : t ∈ domain a b C) : InBox a b C (update r i t) := by
  intro j
  by_cases h : j = i
  · simpa only [h, update_self] using ht
  simpa only [update_of_ne h] using hr j

variable [Fintype I] (F : I → Law a b C)

abbrev joint := Measure.pi fun i => (F i).μ

theorem ae_box : ∀ᵐ r ∂joint F, InBox a b C r :=
  ae_all_iff.mpr fun i => Measure.tendsto_eval_ae_ae.eventually (F i).ae_mem

variable [DecidableEq I]

omit [Fintype I] in
theorem measurable_replace (i : I) :
    Measurable (fun z : Report × (I → Report) => update z.2 i z.1) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j = i
  · simpa [h] using (measurable_fst : Measurable (@Prod.fst Report (I → Report)))
  simpa [comp_def,update_of_ne h] using ((measurable_pi_apply j).comp
    (measurable_snd : Measurable (@Prod.snd Report (I → Report))))

omit [Fintype I] in
theorem measurable_offer (i : I) (t : Report) :
    Measurable (fun r : I → Report => update r i t) :=
  (measurable_replace i).comp (measurable_const.prodMk measurable_id)

/-- Under independent bidder draws the product law is unchanged by replacing one bidder's value and capacity together with an independent pair from that bidder's joint law. -/
theorem replace_preserving (i : I) :
    MeasurePreserving (fun z : Report × (I → Report) => update z.2 i z.1)
      ((F i).μ.prod (joint F)) (joint F) := by
  refine ⟨measurable_replace i, Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  have pre : (fun z : Report × (I → Report) => update z.2 i z.1) ⁻¹' univ.pi s =
      s i ×ˢ univ.pi (update s i univ) := by
    ext z
    simp only [mem_preimage,mem_univ_pi,mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i,fun j => ?_⟩
      by_cases hj : j = i
      · simp [hj]
      simpa [update_of_ne hj] using h j
    rintro ⟨h,hh⟩ j
    by_cases hj : j = i
    · subst j
      simpa using h
    simpa [update_of_ne hj] using hh j
  rw [Measure.map_apply (measurable_replace i) (.univ_pi hs),pre,Measure.prod_prod,
    joint,Measure.pi_pi,← Finset.mul_prod_erase Finset.univ
      (fun j => (F j).μ (update s i univ j)) (Finset.mem_univ i),update_self,
    measure_univ,one_mul,← Finset.mul_prod_erase Finset.univ
      (fun j => (F j).μ (s j)) (Finset.mem_univ i)]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [update_of_ne (Finset.mem_erase.mp hj).1]

/-- An integrable function of the independent bidder pairs has an integrable interim mean with the same expectation. -/
theorem resample (i : I) {g : (I → Report) → ℝ} (hg : Integrable g (joint F)) :
    Integrable (fun t => ∫ r, g (update r i t) ∂joint F) (F i).μ ∧
    (∫ r, g r ∂joint F) = ∫ t, ∫ r, g (update r i t) ∂joint F ∂(F i).μ := by
  have h := replace_preserving F i
  have hi := h.integrable_comp_of_integrable hg
  have he := integral_map h.measurable.aemeasurable (f := g) (by
    rw [h.map_eq]
    exact hg.aestronglyMeasurable)
  rw [h.map_eq] at he
  exact ⟨hi.integral_prod_left,he.trans (integral_prod _ hi)⟩

end
end Vohra.Capacity.Interval
