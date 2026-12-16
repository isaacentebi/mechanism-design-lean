module

public import Vohra.BargainRevelation.Protocol

@[expose] public section

/-! A deviation to the message prescribed for a different type has the
payoff of that direct report. With independent types the opposing law
is unchanged, so integrability of each chosen payoff also makes these
deviations integrable. -/

namespace Vohra.Bargain
open MeasureTheory Set Vohra.Continuous
noncomputable section

variable {M N : Type*} {a b c d : ℝ}

/-- Under a common opponent law, if every simulated report has the stated
linear payoff with integrable quantity, a voluntary best response makes the
induced menu honest and voluntary and its charges integrable at every report. -/
theorem InterimBest.menu {T : Set ℝ} {μ : Measure ℝ} {u : ℝ → M → ℝ → ℝ} {σ : ℝ → M}
    (h : InterimBest T (fun _ => μ) u σ) (q p : ℝ → ℝ → ℝ)
    (hq : ∀ r ∈ T, Integrable (q r) μ)
    (sim : ∀ t ∈ T, ∀ r ∈ T, u t (σ r) =ᵐ[μ] fun s => t * q r s - p r s) :
    (∀ r ∈ T, Integrable (p r) μ) ∧
    IC.HonestOn T (fun r => ∫ s, q r s ∂μ) (fun r => ∫ s, p r s ∂μ) ∧
    ∀ t ∈ T, (∫ s, p t s ∂μ) ≤ t * ∫ s, q t s ∂μ := by
  have hp (r : ℝ) (hr : r ∈ T) : Integrable (p r) μ := by
    refine (((hq r hr).const_mul r).sub (h.chosen r hr)).congr ?_
    filter_upwards [sim r hr r hr] with s he
    simp only [Pi.sub_apply, he, sub_sub_cancel]
  have payoff (t : ℝ) (ht : t ∈ T) (r : ℝ) (hr : r ∈ T) :
      (∫ s, u t (σ r) s ∂μ) = t * (∫ s, q r s ∂μ) - ∫ s, p r s ∂μ := by
    rw [integral_congr_ae (sim t ht r hr), integral_sub ((hq r hr).const_mul t) (hp r hr),
      integral_const_mul]
  refine ⟨hp, ?_, ?_⟩
  · intro t ht r hr
    rw [← payoff t ht r hr, ← payoff t ht t ht]
    exact h.best t ht (σ r) ((((hq r hr).const_mul t).sub (hp r hr)).congr (sim t ht r hr).symm)
  · intro t ht
    rw [← sub_nonneg, ← payoff t ht t ht]
    exact h.willing t ht

namespace Play
variable (P : Play M N) (B : Law a b) (S : Law c d)

/-- For independent interval laws, voluntary Bayesian play with jointly
integrable transfers induces honest voluntary menus for any trade rule
agreeing almost surely at each report and integrable there. -/
theorem voluntary_of_sections (h : P.Bayesian B S) (q : Rule)
    (hb : ∀ v ∈ Icc a b, Integrable (fun s => q (v,s)) S.μ ∧
      ∀ᵐ s ∂S.μ, q (v,s) = P.x (v,s))
    (hs : ∀ s ∈ Icc c d, Integrable (fun v => q (v,s)) B.μ ∧
      ∀ᵐ v ∂B.μ, q (v,s) = P.x (v,s))
    (hp : Integrable P.p (B.μ.prod S.μ)) (hz : Integrable P.z (B.μ.prod S.μ)) :
    Voluntary B S q P.p P.z := by
  obtain ⟨ip, tb, ib⟩ := h.1.menu (fun v s => q (v,s)) (fun v s => P.p (v,s))
    (fun v hv => (hb v hv).1) (by
      intro t _ r hr
      filter_upwards [(hb r hr).2] with s e
      rw [e]
      rfl)
  obtain ⟨iz, ts, is⟩ := h.2.menu (fun s v => -q (v,s)) (fun s v => -P.z (v,s))
    (fun s hs' => (hs s hs').1.neg) (by
      intro t _ r hr
      filter_upwards [(hs r hr).2] with v e
      change P.z (v,r) - t * P.x (v,r) = t * -q (v,r) - -P.z (v,r)
      rw [e]
      ring)
  refine ⟨⟨hp, hz, ip, ?_⟩, tb, ?_, ib, ?_⟩
  · intro s hs'
    simpa only [Pi.neg_def, neg_neg] using (iz s hs').neg
  · simpa only [sell, integral_neg] using ts
  · intro s hs'
    have h' := is s hs'
    simp only [integral_neg, mul_neg, neg_le_neg_iff] at h'
    exact h'

private theorem integrable_trade (hx : Measurable P.x) {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ × ℝ} (hf : Measurable f) :
    Integrable (fun t => P.x (f t)) μ := by
  refine Integrable.of_bound (hx.comp hf).aestronglyMeasurable 1 ?_
  apply Filter.Eventually.of_forall
  intro t
  have h : P.x (f t) ∈ Icc (0 : ℝ) 1 := P.game.prob _ _
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- Under independent interval laws, a voluntary pure Bayesian equilibrium
with measurable induced trade and jointly integrable transfers gives
an honest voluntary direct rule with the same trade and transfers. -/
theorem voluntary (h : P.Bayesian B S) (hx : Measurable P.x)
    (hp : Integrable P.p (B.μ.prod S.μ)) (hz : Integrable P.z (B.μ.prod S.μ)) :
    Voluntary B S P.x P.p P.z :=
  P.voluntary_of_sections B S h P.x
    (fun _ _ => ⟨P.integrable_trade hx (measurable_const.prodMk measurable_id),
      Filter.Eventually.of_forall fun _ => rfl⟩)
    (fun _ _ => ⟨P.integrable_trade hx (measurable_id.prodMk measurable_const),
      Filter.Eventually.of_forall fun _ => rfl⟩) hp hz

/-- With independent interval densities, measurable trade and jointly
integrable transfers, any voluntary pure Bayesian equilibrium maximizing
gains at every type pair induces the same efficient truthful voluntary trade. -/
theorem revelation (h : P.Bayesian B S) (he : P.NoWaste a b c d) (hx : Measurable P.x)
    (hp : Integrable P.p (B.μ.prod S.μ)) (hz : Integrable P.z (B.μ.prod S.μ)) :
    Efficient a b c d P.x ∧ Voluntary B S P.x P.p P.z :=
  ⟨(P.efficient_iff hx).mpr he, P.voluntary B S h hx hp hz⟩

end Play
end
end Vohra.Bargain
