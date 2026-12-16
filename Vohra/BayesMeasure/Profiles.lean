module

public import Vohra.BayesMeasure.Measurable
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-! The allocation and the agents' payments are functions of one full report
profile. The true profile used to evaluate a deviation keeps the agent's real
type and the opponents' truthful reports. -/

namespace Vohra.BayesMeasure.Profiles
open MeasureTheory Network Function
attribute [local instance] Network.complete
noncomputable section

variable {I A : Type} {T : I → Type} [DecidableEq I]

abbrev Profile (T : I → Type) := ∀ j, T j
abbrev Others (T : I → Type) (i : I) := ∀ j : {k : I // k ≠ i}, T j.val

def join (i : I) (t : T i) (s : Others T i) : Profile T :=
  fun j => if h : j = i then h.symm ▸ t else s ⟨j,h⟩

/-- Combining one agent’s report with any opponents’ reports places that agent’s own report
in the corresponding coordinate of the full profile. -/
@[simp] theorem join_self (i : I) (t : T i) (s : Others T i) :
    join i t s i = t := by simp [join]

/-- Combining one agent’s report with any opponents’ reports leaves each other agent’s
coordinate equal to that opponent’s report. -/
@[simp] theorem join_other (i : I) (t : T i) (s : Others T i) (j : {k // k ≠ i}) :
    join i t s j.val = s j := by simp [join, j.property]

def gross (v : I → Profile T → A → ℝ) (g : Profile T → A) (i : I)
    (t r : T i) (s : Others T i) : ℝ :=
  v i (join i t s) (g (join i r s))

def charge (P : I → Profile T → ℝ) (i : I) (r : T i) (s : Others T i) : ℝ :=
  P i (join i r s)

def ownPrice (p : ∀ i, T i → ℝ) (i : I) (r : Profile T) : ℝ := p i (r i)

/-- When every agent pays a real price depending only on their own report, the charge for
each fixed report equals that price for every combination of opposing reports. -/
theorem charge_ownPrice (p : ∀ i, T i → ℝ) (i : I) :
    charge (ownPrice p) i = fixedCharge (p i) := by
  funext r s
  simp [charge, ownPrice, fixedCharge]

variable [∀ i, MeasurableSpace (T i)] {μ : ∀ i, Measure (Others T i)}
  {g : Profile T → A} {v : I → Profile T → A → ℝ}

/-- The opponents' law is fixed for each agent and independent of that agent's own type. -/
def IBN (μ : ∀ i, Measure (Others T i)) (v : I → Profile T → A → ℝ)
    (g : Profile T → A) (P : I → Profile T → ℝ) : Prop :=
  ∀ i, Bayesian (μ i) (gross v g i) (charge P i)

/-- With measurable type spaces and the product measurable structure on profiles, combining
an agent’s report with the opponents’ reports is jointly measurable. -/
theorem measurable_join (i : I) : Measurable (uncurry (join (T := T) i)) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j = i
  · subst j
    simpa only [comp_def, uncurry, join_self] using
      (measurable_fst : Measurable (@Prod.fst (T i) (Others T i)))
  · simpa only [comp_def, uncurry, join, dite_eq_right h] using
      ((measurable_pi_apply (⟨j,h⟩ : {k // k ≠ i})).comp
        (measurable_snd : Measurable (@Prod.snd (T i) (Others T i))))

/-- With measurable type and outcome spaces, a measurable allocation and each agent’s value
jointly measurable in the full true profile and outcome, the agent’s gross value from
reporting is jointly measurable in true type, report and truthful opponents’ reports. -/
theorem joint_gross [MeasurableSpace A] (hv : ∀ i, Measurable (uncurry (v i)))
    (hg : Measurable g) (i : I) : JointValues (gross v g i) := by
  have hj := measurable_join (T := T) i
  exact (hv i).comp ((hj.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    (hg.comp (hj.comp (measurable_fst.snd.prodMk measurable_snd))))

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- For risk-neutral quasilinear agents with measurable types and a probability law for each agent’s
truthful opponents independent of own type, if gross values are measurable and integrable over
opponents’ reports for each comparison, prices based only on each agent’s report support truthful
Bayes–Nash equilibrium exactly when honesty maximizes each type’s expected value minus its price. -/
theorem ownPrice_iff (hv : ∀ i, Values (μ i) (gross v g i)) (p : ∀ i, T i → ℝ) :
    IBN μ v g (ownPrice p) ↔ ∀ i, IC.Honest (interim (μ i) (gross v g i)) (p i) := by
  apply forall_congr'
  intro i
  rw [charge_ownPrice, fixed_iff (hv i)]

/-- For any number of risk-neutral quasilinear agents with measurable types and a probability law
for each agent’s truthful opponents independent of own type, if values and charges are measurable
and integrable over opponents’ reports for each comparison, profile charges can support truthful
Bayes–Nash equilibrium exactly when no agent has a negative finite cycle of expected gross losses,
and charges based only on own reports suffice (Theorem 4.6.1). -/
theorem ibn_iff (hv : ∀ i, Values (μ i) (gross v g i)) :
    (∃ P, IBN μ v g P) ↔ ∀ i, NoNegative (length (μ i) (gross v g i)) := by
  constructor
  · rintro ⟨P,hP⟩ i
    exact (bayesian_iff (hv i)).mp ⟨_,hP i⟩
  · intro h
    choose p hp using fun i => (interim_iff_cycles (hv i)).mpr (h i)
    exact ⟨_,(ownPrice_iff hv p).mpr hp⟩

variable [∀ i, StandardBorelSpace (T i)]

/-- For risk-neutral quasilinear agents with standard Borel types and a probability law for each
agent’s truthful opponents independent of own type, if gross values are jointly measurable in true
type, report and opponents’ reports and integrable over opponents for each comparison, some jointly
measurable charges integrable over opponents at every report support truthful Bayes–Nash equilibrium
exactly when no agent has a negative finite cycle of expected gross losses. -/
theorem measurable_ibn_iff (hj : ∀ i, JointValues (gross v g i))
    (hi : ∀ i t r, Integrable (gross v g i t r) (μ i)) :
    (∃ P, (∀ i, Measurable (P i)) ∧ IBN μ v g P) ↔
      ∀ i, NoNegative (length (μ i) (gross v g i)) := by
  have hv := fun i => (hj i).values (hi i)
  constructor
  · rintro ⟨P,_,hP⟩
    exact (ibn_iff hv).mp ⟨P,hP⟩
  · intro h
    choose p hm hp using fun i =>
      (measurable_price_iff (hv i) (measurable_length (hv i) (hj i).interim)).mpr (h i)
    exact ⟨ownPrice p, fun i => (hm i).comp (measurable_pi_apply i), (ownPrice_iff hv p).mpr hp⟩

variable [Fintype I] (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)]

/-- The product law on just the opponents, allowing a different marginal for each agent. -/
abbrev opponents (i : I) : Measure (Others T i) :=
  Measure.pi (fun j : {k : I // k ≠ i} => π j.val)

/-- For finitely many risk-neutral quasilinear agents with independent standard Borel types drawn
from possibly different laws, a measurable allocation and jointly measurable valuations with gross
values integrable over truthful opponents’ reports for every comparison, some jointly measurable
charges integrable over opponents at every report support truthful Bayes–Nash equilibrium exactly
when no agent has a negative finite cycle of expected gross losses. -/
theorem independent_iff [MeasurableSpace A] (hv : ∀ i, Measurable (uncurry (v i)))
    (hg : Measurable g) (hi : ∀ i t r, Integrable (gross v g i t r) (opponents π i)) :
    (∃ P, (∀ i, Measurable (P i)) ∧ IBN (opponents π) v g P) ↔
      ∀ i, NoNegative (length (opponents π i) (gross v g i)) :=
  measurable_ibn_iff (joint_gross hv hg) hi

end
end Vohra.BayesMeasure.Profiles
