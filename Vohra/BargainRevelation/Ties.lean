module

public import Vohra.BargainRevelation.Direct

@[expose] public section

/-! A density puts zero mass on every single opposing type. Hence any
efficient decision at a tie can be replaced while keeping the interim
payoff of every own report, including reports of probability zero. -/

namespace Vohra.Bargain.Play
open MeasureTheory Set Vohra.Continuous
noncomputable section

variable {M N : Type*} {a b c d : ℝ} (P : Play M N) (B : Law a b) (S : Law c d)

private theorem distinct (F : Law a b) (t : ℝ) : ∀ᵐ r ∂F.μ, r ≠ t := by
  have ha : F.μ ≪ volume := (withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous
  exact (volume.ae_ne t).filter_mono ha.ae_le

private theorem same_sections (he : P.NoWaste a b c d) {q : Rule} (hq : Efficient a b c d q) :
    (∀ v ∈ Icc a b, ∀ᵐ s ∂S.μ, q (v,s) = P.x (v,s)) ∧
    (∀ s ∈ Icc c d, ∀ᵐ v ∂B.μ, q (v,s) = P.x (v,s)) := by
  have eq {v s : ℝ} (hv : v ∈ Icc a b) (hs : s ∈ Icc c d) (hne : v ≠ s) :
      q (v,s) = P.x (v,s) := by
    rcases lt_or_gt_of_ne hne with lt | lt
    · exact (hq.keep _ ⟨hv, hs⟩ lt).trans (P.keeps he hv hs lt).symm
    · exact (hq.trade _ ⟨hv, hs⟩ lt).trans (P.trades he hv hs lt).symm
  constructor
  · intro v hv
    filter_upwards [S.ae_mem, distinct S v] with s hs hne using eq hv hs hne.symm
  · intro s hs
    filter_upwards [B.ae_mem, distinct B s] with v hv hne using eq hv hs hne

/-- Under independent interval densities, the transfers of voluntary
Bayesian play maximizing gains at every type pair support every measurable
efficient tie rule, provided those transfers are jointly integrable. -/
theorem any_ties (h : P.Bayesian B S) (he : P.NoWaste a b c d)
    (hp : Integrable P.p (B.μ.prod S.μ)) (hz : Integrable P.z (B.μ.prod S.μ))
    {q : Rule} (hq : Efficient a b c d q) : Voluntary B S q P.p P.z := by
  obtain ⟨hb, hs⟩ := P.same_sections B S he hq
  exact P.voluntary_of_sections B S h q
    (fun v hv => ⟨hq.atBuy S hv, hb v hv⟩)
    (fun s hc => ⟨hq.atSell B hc, hs s hc⟩) hp hz

/-- With independent interval densities, voluntary Bayesian equilibrium
and jointly integrable transfers, maximizing gains pointwise gives an
efficient truthful voluntary mechanism with unchanged transfers even if
the original tie decisions are not measurable. -/
theorem efficient_revelation (h : P.Bayesian B S) (he : P.NoWaste a b c d)
    (hp : Integrable P.p (B.μ.prod S.μ)) (hz : Integrable P.z (B.μ.prod S.μ)) :
    ∃ q, Efficient a b c d q ∧ Voluntary B S q P.p P.z := by
  let q : Rule := fun r => if r.2 < r.1 then 1 else 0
  have hq : Efficient a b c d q := by
    refine ⟨Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      measurable_const measurable_const, ?_, fun _ _ ht => ite_eq_left ht,
      fun _ _ ht => ite_eq_right ht.not_gt⟩
    intro r _
    unfold q
    split <;> simp
  exact ⟨q, hq, P.any_ties B S h he hp hz hq⟩

/-- For independent interval densities, voluntary Bayesian equilibrium
and jointly integrable transfers, maximizing gains pointwise makes the
exact original rule honest and voluntary even with arbitrary tie decisions. -/
theorem efficient_voluntary (h : P.Bayesian B S) (he : P.NoWaste a b c d)
    (hp : Integrable P.p (B.μ.prod S.μ)) (hz : Integrable P.z (B.μ.prod S.μ)) :
    Voluntary B S P.x P.p P.z := by
  obtain ⟨_, hq, _⟩ := P.efficient_revelation B S h he hp hz
  obtain ⟨hb, hs⟩ := P.same_sections B S he hq
  exact P.voluntary_of_sections B S h P.x
    (fun v hv => ⟨(hq.atBuy S hv).congr (hb v hv), Filter.EventuallyEq.rfl⟩)
    (fun s hc => ⟨(hq.atSell B hc).congr (hs s hc), Filter.EventuallyEq.rfl⟩) hp hz

end
end Vohra.Bargain.Play
