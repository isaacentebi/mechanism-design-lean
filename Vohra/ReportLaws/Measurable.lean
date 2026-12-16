module

public import Vohra.ReportLaws.Atomic
public import Vohra.BayesMeasure.Selection
public import Vohra.IC.Split

@[expose] public section

/-! Three ways of obtaining measurable truthful charges for the law test. -/

namespace Vohra.ReportLaws
open IC MeasureTheory Function Filter Topology
noncomputable section
variable {T A : Type} {U : Table T ℝ}

/-- If gross gains are continuous at every truthful pair, every honest quasilinear price on the type space is continuous. -/
theorem continuous_price [TopologicalSpace T] {p : T → ℝ} (hp : Honest U p)
    (hg : ∀ t, ContinuousAt (gross U) (t,t)) : Continuous p := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hc : Tendsto (fun _ : T => p t) (𝓝 t) (𝓝 (p t)) := tendsto_const_nhds
  have hl : Tendsto (fun s => gross U (t,s) + p t) (𝓝 t) (𝓝 (p t)) := by
    simpa [Function.comp_def, gross] using
      ((hg t).tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)).add hc
  have hu : Tendsto (fun s => p t - gross U (s,t)) (𝓝 t) (𝓝 (p t)) := by
    simpa [Function.comp_def, gross] using
      hc.sub ((hg t).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  · intro s
    unfold gross
    linarith [hp t s]
  · intro s
    unfold gross
    linarith [hp s t]

variable [MeasurableSpace T]

/-- On standard Borel types, jointly measurable gross gains guarantee measurable truthful prices whenever unrestricted quasilinear implementation is possible. -/
theorem borel_prices [StandardBorelSpace T] (hg : Measurable (gross U))
    (hi : Implementable U) : ∃ p, Measurable p ∧ Honest U p := by
  rcases isEmpty_or_nonempty T with he | hn
  · exact ⟨fun _ => 0, measurable_const, fun t => isEmptyElim t⟩
  have hw : Measurable (uncurry (arc U)) := by
    convert (hg.comp measurable_swap).neg using 1
    funext z
    exact (neg_sub (U z.2 z.1) (U z.2 z.2)).symm
  obtain ⟨p,hm,hp,_⟩ := BayesMeasure.measurable_potential hw (fun t => sub_self _)
    ((rochet U).mp hi) (Classical.choice hn)
  exact ⟨p,hm,honest_iff.mpr hp⟩

/-- For real private values on a standard Borel type space with gross gain jointly measurable in
truth and report, real charges can make honesty maximize value minus charge exactly when every
joint probability law giving truth and report the same distribution and having integrable gross
gain has nonpositive expected gain (4.2.2). -/
theorem standardBorel_iff [StandardBorelSpace T] (hg : Measurable (gross U)) :
    Implementable U ↔ NoProfitableLaw U :=
  laws_iff (.inr hg) (borel_prices hg)

/-- If real value is jointly measurable in true type and report, the gain in value from
changing the truthful report to any proposed report is jointly measurable as well. -/
theorem measurable_gross (hu : Measurable (uncurry U)) : Measurable (gross U) :=
  hu.sub (hu.comp (measurable_fst.prodMk measurable_fst))

/-- When singletons and open sets are measurable and gross gain is continuous at each truthful
pair, real charges can make honesty maximize value minus charge exactly when every joint
probability law giving truth and report the same distribution and having integrable gross gain has
nonpositive expected gain. -/
theorem continuous_iff [TopologicalSpace T] [OpensMeasurableSpace T]
    [MeasurableSingletonClass T] (hg : ∀ t, ContinuousAt (gross U) (t,t)) :
    Implementable U ↔ NoProfitableLaw U := by
  apply laws_iff (.inl inferInstance)
  rintro ⟨p,hp⟩
  exact ⟨p,(continuous_price hp hg).measurable,hp⟩

/-- For arbitrary private values and a measurable rule with at most countably many assigned
outcomes and measurable type and outcome singletons, real charges can make honesty maximize value
minus charge exactly when every joint probability law with identically distributed truths and
reports and integrable gross gain has nonpositive expected gain. -/
theorem countable_menu_iff [MeasurableSingletonClass T] [MeasurableSpace A]
    [MeasurableSingletonClass A] (v : T → A → ℝ) {g : T → A}
    (hg : Measurable g) (hc : (Set.range g).Countable) :
    Implementable (table v g) ↔ NoProfitableLaw (table v g) := by
  apply laws_iff (.inl inferInstance)
  rintro ⟨p,hp⟩
  rcases isEmpty_or_nonempty T with he | hn
  · exact ⟨fun _ => 0, measurable_const, fun t => isEmptyElim t⟩
  obtain ⟨r,hr⟩ := prices_on_range hp
  have : Countable (Set.range g) := hc.to_subtype
  have hm : Measurable (fun t => r (g t)) :=
    (measurable_of_countable (fun a : Set.range g => r a)).comp
      (hg.subtype_mk (h := fun t => Set.mem_range_self t))
  exact ⟨p,funext hr ▸ hm,hp⟩

end
end Vohra.ReportLaws
