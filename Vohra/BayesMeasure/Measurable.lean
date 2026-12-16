module

public import Vohra.BayesMeasure.Interim
public import Vohra.BayesMeasure.Selection
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Section 4.6 with measurable reports. A single price per report suffices,
but the price function itself must now be measurable. -/

namespace Vohra.BayesMeasure
open MeasureTheory Network Function
attribute [local instance] Network.complete
noncomputable section

variable {T S : Type} [MeasurableSpace T] [MeasurableSpace S] {μ : Measure S}
  {V : T → T → S → ℝ} {P : T → S → ℝ}

def JointValues (V : T → T → S → ℝ) : Prop :=
  Measurable (fun z : (T × T) × S => V z.1.1 z.1.2 z.2)

/-- For any state measure, gross values jointly measurable in true type, report and state and
integrable over states at every type and report are measurable and integrable in the state
for each fixed comparison. -/
theorem JointValues.values (hj : JointValues V) (hi : ∀ t r, Integrable (V t r) μ) :
    Values μ V := by
  unfold JointValues at hj
  exact fun t r => ⟨hj.comp (measurable_prodMk_left (x := (t,r))), hi t r⟩

/-- A measurable price on reports remains jointly measurable in report and state when it is
charged unchanged in every state of any measurable state space. -/
theorem measurable_fixed {p : T → ℝ} (hp : Measurable p) :
    Measurable (uncurry (fixedCharge (S := S) p)) := hp.comp measurable_fst

variable [IsProbabilityMeasure μ]

/-- Under a fixed probability law on states, a charge jointly measurable in report and state
has a measurable integral as a function of the report, assigning zero to any nonintegrable
section. -/
theorem measurable_expectedPay (hp : Measurable (uncurry P)) :
    Measurable (expectedPay μ P) :=
  (hp.stronglyMeasurable.integral_prod_right (ν := μ)).measurable

/-- Under a fixed probability law on states, jointly measurable gross values give a jointly
measurable table of integrals in true type and report, assigning zero to any nonintegrable
section. -/
theorem JointValues.interim (hj : JointValues V) :
    Measurable (uncurry (interim μ V)) :=
  ((Measurable.stronglyMeasurable hj).integral_prod_right' (ν := μ)).measurable

omit [IsProbabilityMeasure μ] in
/-- For a common state measure, if gross values are measurable and integrable in the state at
each true type and report and their integrals are jointly measurable in those two arguments,
so is the integrated gross loss from misreporting. -/
theorem measurable_length (hv : Values μ V)
    (hu : Measurable (uncurry (interim μ V))) :
    Measurable (uncurry (length μ V)) := by
  have he : uncurry (length μ V) = fun z : T × T =>
      interim μ V z.1 z.1 - interim μ V z.1 z.2 := funext fun _ => length_eq hv _ _
  rw [he]
  exact (hu.comp (measurable_fst.prodMk measurable_fst)).sub hu

/-- Under one probability law and measurable integrable values at each pair of types, jointly measurable implementing transfers exist exactly when a measurable price implements the interim value table. -/
theorem measurable_iff_interim (hv : Values μ V) :
    (∃ P, Measurable (uncurry P) ∧ Bayesian μ V P) ↔
      ∃ p, Measurable p ∧ IC.Honest (interim μ V) p := by
  constructor
  · rintro ⟨P,hm,hp⟩
    exact ⟨expectedPay μ P, measurable_expectedPay hm, ((bayesian_interim hv).mp hp).2⟩
  · rintro ⟨p,hm,hp⟩
    exact ⟨_,measurable_fixed hm,(fixed_iff hv p).mpr hp⟩

/-- Any discrete measurable report space admits jointly measurable implementing charges exactly under the cycle test when the common state law is a probability and values are measurable and integrable in the state. -/
theorem discrete_bayesian_iff [DiscreteMeasurableSpace T] (hv : Values μ V) :
    (∃ P, Measurable (uncurry P) ∧ Bayesian μ V P) ↔ NoNegative (length μ V) := by
  rw [measurable_iff_interim hv, ← interim_iff_cycles hv]
  exact exists_congr fun _ => and_iff_right Measurable.of_discrete

variable [StandardBorelSpace T]

omit [IsProbabilityMeasure μ] in
/-- With standard Borel types, a common measure, measurable integrable values for each pair and jointly measurable arc lengths, a measurable report price implements the interim table exactly under the cycle test. -/
theorem measurable_price_iff (hv : Values μ V) (hw : Measurable (uncurry (length μ V))) :
    (∃ p, Measurable p ∧ IC.Honest (interim μ V) p) ↔ NoNegative (length μ V) := by
  constructor
  · rintro ⟨p,_,hp⟩
    exact (interim_iff_cycles hv).mp ⟨p,hp⟩
  · intro hc
    rcases isEmpty_or_nonempty T with he | hne
    · exact ⟨fun _ => 0, measurable_const, fun t => isEmptyElim t⟩
    obtain ⟨u,hm,hu,_⟩ := measurable_potential hw (length_self μ V) hc (Classical.choice hne)
    exact ⟨-u, hm.neg, (honest_iff_potential hv _).mpr (by simpa using hu)⟩

/-- For one risk-neutral quasilinear agent with standard Borel types and a probability law on
truthful opponent states independent of own type, if gross values are jointly measurable in true
type, report and state and integrable over states for each comparison, jointly measurable charges
integrable over states at every report can make truth optimal in expectation exactly when no finite
cycle of misreports has negative total expected gross loss. -/
theorem measurable_bayesian_iff (hj : JointValues V) (hi : ∀ t r, Integrable (V t r) μ) :
    (∃ P, Measurable (uncurry P) ∧ Bayesian μ V P) ↔ NoNegative (length μ V) := by
  have hv := hj.values hi
  exact (measurable_iff_interim hv).trans (measurable_price_iff hv (measurable_length hv hj.interim))

end
end Vohra.BayesMeasure
