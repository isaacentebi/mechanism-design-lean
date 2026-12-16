module

public import Vohra.IC.Bayesian
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-! Section 4.6. A state records the opponents' truthful reports. The same
probability law is used at every own type. Values may depend on the state.
The first argument of a value is the true type, the second is the report.
In (4.31) the arrow goes from the truth to the report. -/

namespace Vohra.BayesMeasure
open MeasureTheory Network
attribute [local instance] Network.complete
noncomputable section

variable {T S : Type} [MeasurableSpace S] {μ : Measure S}
  {V : T → T → S → ℝ} {P : T → S → ℝ}

/-- The gross value has a finite expectation for every truth and report. -/
def Values (μ : Measure S) (V : T → T → S → ℝ) : Prop :=
  ∀ t r, Measurable (V t r) ∧ Integrable (V t r) μ

/-- Each report gives a measurable, integrable charge as a function of the state. -/
def Charges (μ : Measure S) (P : T → S → ℝ) : Prop :=
  ∀ r, Measurable (P r) ∧ Integrable (P r) μ

def interim (μ : Measure S) (V : T → T → S → ℝ) : IC.Table T ℝ :=
  fun t r => ∫ s, V t r s ∂μ

def expectedPay (μ : Measure S) (P : T → S → ℝ) (r : T) : ℝ :=
  ∫ s, P r s ∂μ

def payoff (μ : Measure S) (V : T → T → S → ℝ) (P : T → S → ℝ) (t r : T) : ℝ :=
  ∫ s, V t r s - P r s ∂μ

def Bayesian (μ : Measure S) (V : T → T → S → ℝ) (P : T → S → ℝ) : Prop :=
  Charges μ P ∧ ∀ t r, payoff μ V P t r ≤ payoff μ V P t t

def length (μ : Measure S) (V : T → T → S → ℝ) (t r : T) : ℝ :=
  ∫ s, V t t s - V t r s ∂μ

/-- For measurable integrable gross values, requiring every net payoff to be measurable and integrable is equivalent to the same requirement on each report's charge. -/
theorem charges_iff_net (hv : Values μ V) :
    Charges μ P ↔ Values μ (fun t r s => V t r s - P r s) := by
  constructor
  · intro hp t r
    exact ⟨(hv t r).1.sub (hp r).1, (hv t r).2.sub (hp r).2⟩
  · intro hn r
    have H := (hv r r).1.sub (hn r r).1
    have K := (hv r r).2.sub (hn r r).2
    simpa only [Pi.sub_def, sub_sub_cancel] using And.intro H K

/-- For one quasilinear agent under a common measure on truthful opponents’ reports, if gross values
and charges are measurable and integrable in those reports for every true type and report, the
integral of each payoff equals the integral of gross value minus the integral of the charge
(Equation 4.28). -/
theorem payoff_eq (hv : Values μ V) (hp : Charges μ P) (t r : T) :
    payoff μ V P t r = interim μ V t r - expectedPay μ P r :=
  integral_sub (hv t r).2 (hp r).2

/-- For one risk-neutral quasilinear agent with the same law of truthful opponents’ reports at every
own type and gross values measurable and integrable in those reports for every comparison, a
contingent charge rule satisfies Equation 4.29 exactly when its charges are measurable and
integrable for each report and their means make honesty optimal for the expected gross values. -/
theorem bayesian_interim (hv : Values μ V) :
    Bayesian μ V P ↔ Charges μ P ∧ IC.Honest (interim μ V) (expectedPay μ P) := by
  apply and_congr_right
  intro hp
  simp only [IC.Honest, payoff_eq hv hp]

/-- With measurable integrable values and charges, truthfulness almost surely for each comparison implies truthfulness in expectation. -/
theorem exPost_to_bayesian (hv : Values μ V) (hp : Charges μ P)
    (h : ∀ t r, ∀ᵐ s ∂μ, V t r s - P r s ≤ V t t s - P t s) :
    Bayesian μ V P :=
  ⟨hp, fun t r => integral_mono_ae ((hv t r).2.sub (hp r).2)
    ((hv t t).2.sub (hp t).2) (h t r)⟩

/-- For one agent under the same measure on truthful opponents’ reports at every own type and gross
values measurable and integrable in those reports for each comparison, the loss from truth to report
in Equation 4.31 equals the reverse arc cost in the table of integrated gross values. -/
theorem length_eq (hv : Values μ V) (t r : T) :
    length μ V t r = IC.arc (interim μ V) r t :=
  integral_sub (hv t t).2 (hv t r).2

/-- For any measure on truthful opponents’ reports and any real gross values, the integrated
loss from reporting one’s own true type is zero. -/
@[simp] theorem length_self (μ : Measure S) (V : T → T → S → ℝ) (t : T) :
    length μ V t t = 0 := by simp [length]

/-- With measurable integrable gross values, a price implements the interim table exactly when its negative is a potential for the arrows of 4.31. -/
theorem honest_iff_potential (hv : Values μ V) (p : T → ℝ) :
    IC.Honest (interim μ V) p ↔ Potential (length μ V) (-p) := by
  rw [IC.honest_iff]
  constructor
  · intro h i j _
    rw [length_eq hv, Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
    exact h (show j ⟶ i from ())
  · intro h i j _
    simpa only [length_eq hv, Pi.neg_apply, neg_sub_neg] using h (show j ⟶ i from ())

/-- For measurable integrable gross values, the absence of a negative finite cycle in 4.31 is exactly implementability of the expected gross value table. -/
theorem interim_iff_cycles (hv : Values μ V) :
    IC.Implementable (interim μ V) ↔ NoNegative (length μ V) := by
  constructor
  · rintro ⟨p,hp⟩
    exact ((honest_iff_potential hv p).mp hp).noNegative
  · intro h
    obtain ⟨u,hu⟩ := (feasible_iff (connected_complete T)).mpr h
    exact ⟨-u, (honest_iff_potential hv _).mpr (by simpa using hu)⟩

/-- For one agent with arbitrary types and gross values measurable and integrable in truthful
opponents’ reports under one common measure for every comparison, reversing all the arrows of
Equation 4.31 to use the interim table’s direction preserves the absence of negative finite cycles. -/
theorem cycles_iff_reversed (hv : Values μ V) :
    NoNegative (length μ V) ↔ NoNegative (IC.arc (interim μ V)) :=
  (interim_iff_cycles hv).symm.trans (IC.rochet _)

/-- With one law and measurable integrable values and charges, the sum of expected gains from lying along a finite walk equals the fall in expected charges minus the walk's cost in 4.31. -/
theorem walk_gain (hv : Values μ V) (hp : Charges μ P) {a b : T} (w : Route a b) :
    cost (fun t r => payoff μ V P t r - payoff μ V P t t) w =
      expectedPay μ P a - expectedPay μ P b - cost (length μ V) w := by
  induction w with
  | nil => simp
  | cons w e ih =>
    rw [cost_cons, cost_cons, ih, payoff_eq hv hp, payoff_eq hv hp, length_eq hv, IC.arc]
    ring

/-- For measurable integrable values under one law, a negative finite cycle in 4.31 forces some type to gain strictly in expectation from a lie under every measurable integrable charge schedule. -/
theorem profitable (hv : Values μ V) (hp : Charges μ P) {a : T} {w : Route a a}
    (hn : cost (length μ V) w < 0) : ∃ t r, payoff μ V P t t < payoff μ V P t r := by
  by_contra! h
  have ho := ((bayesian_interim (P := P) hv).mp ⟨hp,h⟩).2
  exact hn.not_ge ((interim_iff_cycles hv).mp ⟨_,ho⟩ a w)

/-- For one risk-neutral quasilinear agent with the same law of truthful opponents’ reports at every
own type and gross values and charges measurable and integrable in those reports for each
comparison, truthfulness in expectation implies that swapping two reports never raises the two
types’ combined expected gross value. -/
theorem Bayesian.two_cycle (h : Bayesian μ V P) (hv : Values μ V) (t r : T) :
    (∫ s, V r t s - V r r s ∂μ) ≤ ∫ s, V t t s - V t r s ∂μ := by
  rw [integral_sub (hv r t).2 (hv r r).2, integral_sub (hv t t).2 (hv t r).2]
  have hc := ((bayesian_interim hv).mp h).2.two_cycle t r
  unfold interim at hc
  linarith

variable [IsProbabilityMeasure μ]

def fixedCharge (p : T → ℝ) : T → S → ℝ := fun r _ => p r

/-- Under a probability law for opponents’ reports, any real price depending only on the
agent’s report is measurable and integrable over opponents’ reports for each own report. -/
theorem charges_fixed (p : T → ℝ) : Charges μ (fixedCharge p) :=
  fun r => ⟨measurable_const, integrable_const (p r)⟩

/-- Under any probability law for opponents’ reports, the expected charge at each own report
equals its fixed price whenever that price depends only on the own report. -/
@[simp] theorem expectedPay_fixed (p : T → ℝ) : expectedPay μ (fixedCharge p) = p := by
  funext r
  simp [expectedPay, fixedCharge]

/-- Under a common probability law and measurable integrable gross values, charging each reported price in every state implements precisely the honest prices of the interim table. -/
theorem fixed_iff (hv : Values μ V) (p : T → ℝ) :
    Bayesian μ V (fixedCharge p) ↔ IC.Honest (interim μ V) p := by
  rw [bayesian_interim hv, expectedPay_fixed, and_iff_right (charges_fixed p)]

/-- For one risk-neutral quasilinear agent with arbitrary types and one probability law for truthful
opponents’ reports independent of own type, if possibly interdependent values and truthful charges
are measurable and integrable in those reports for every comparison, replacing each report’s charge
by its mean preserves truthfulness and every expected payoff. -/
theorem Bayesian.replace (h : Bayesian μ V P) (hv : Values μ V) :
    Bayesian μ V (fixedCharge (expectedPay μ P)) ∧
      ∀ t r, payoff μ V (fixedCharge (expectedPay μ P)) t r = payoff μ V P t r := by
  refine ⟨(fixed_iff hv _).mpr ((bayesian_interim hv).mp h).2, fun t r => ?_⟩
  rw [payoff_eq hv (charges_fixed _), expectedPay_fixed, payoff_eq hv h.1]

/-- Under one probability law for truthful opponents’ reports and gross values measurable and
integrable over those reports for each comparison, some charges measurable and integrable at
each own report make truth maximize expected value minus charge exactly when some fixed
report prices do so. -/
theorem exists_iff_interim (hv : Values μ V) :
    (∃ P, Bayesian μ V P) ↔ IC.Implementable (interim μ V) := by
  constructor
  · rintro ⟨P,hP⟩
    exact ⟨_, ((bayesian_interim hv).mp hP).2⟩
  · rintro ⟨p,hp⟩
    exact ⟨_, (fixed_iff hv p).mpr hp⟩

/-- For one risk-neutral quasilinear agent with arbitrary types and one probability law for truthful
opponents’ reports independent of own type, if possibly interdependent gross values are measurable
and integrable in those reports for every comparison, measurable integrable charges for each report
can make truth optimal in expectation exactly when no finite cycle of misreports has negative total
expected gross loss (Theorem 4.6.1). -/
theorem bayesian_iff (hv : Values μ V) :
    (∃ P, Bayesian μ V P) ↔ NoNegative (length μ V) :=
  (exists_iff_interim hv).trans (interim_iff_cycles hv)

/-- With the same probability law at every type, measurable integrable values and no negative finite cycle, charging minus the infimum of walk costs from a fixed base report implements the rule and charges zero there. -/
theorem distance_implements (hv : Values μ V) (hc : NoNegative (length μ V)) (a : T) :
    Bayesian μ V (fixedCharge (-Network.dist (length μ V) a)) ∧
      ∀ s : S, fixedCharge (-Network.dist (length μ V) a) a s = 0 := by
  rw [fixed_iff hv, honest_iff_potential hv, neg_neg]
  exact ⟨hc.dist_potential (connected_complete T) a, fun s => by
    simp [fixedCharge, dist_self hc]⟩

section Finite
variable [Fintype S] [MeasurableSingletonClass S]

/-- For any true type and report under one probability law on finitely many truthful opponent states
with measurable singletons, the integral of any real gross value equals the sum of its values in
each state weighted by that state’s probability. -/
theorem finite_interim (V : T → T → S → ℝ) :
    interim μ V = IC.interim (fun s => μ.real {s}) V := by
  funext t r
  simp only [interim, integral_fintype Integrable.of_finite, smul_eq_mul, IC.interim]

/-- For any report under one probability law on finitely many truthful opponent states with
measurable singletons, the integral of any real charge equals the sum of its charges in each state
weighted by that state’s probability. -/
theorem finite_expectedPay (P : T → S → ℝ) :
    expectedPay μ P = IC.expectedPay (fun s => μ.real {s}) P := by
  funext r
  simp only [expectedPay, integral_fintype Integrable.of_finite, smul_eq_mul, IC.expectedPay]

/-- For one risk-neutral quasilinear agent with arbitrary types, any real values and charges and a
common probability law on finitely many truthful opponent states with measurable singletons, truth
is optimal in expectation under the integral test exactly when it is optimal using sums weighted by
each state’s probability. -/
theorem finite_bayesian (V : T → T → S → ℝ) (P : T → S → ℝ) :
    Bayesian μ V P ↔ IC.Bayesian (fun s => μ.real {s}) V P := by
  have hv : Values μ V := fun _ _ => ⟨measurable_of_countable _, Integrable.of_finite⟩
  have hp : Charges μ P := fun _ => ⟨measurable_of_countable _, Integrable.of_finite⟩
  rw [bayesian_interim hv, and_iff_right hp, finite_interim, finite_expectedPay,
    IC.bayesian_interim]

end Finite

/-- For one risk-neutral quasilinear agent whose binary type always matches a truthful opponent’s,
with private gross value 0 for honesty and 1 for lying, charging 0 for matching reports and 2 for a
mismatch makes honesty strictly optimal even though the two conditional expected gross losses sum to
−2. -/
theorem correlated_counterexample :
    ∃ (V : Bool → Bool → Bool → ℝ) (P : Bool → Bool → ℝ),
      (∀ t, Values (Measure.dirac t) V ∧ Charges (Measure.dirac t) P) ∧
      (∀ t r, t ≠ r → payoff (Measure.dirac t) V P t r < payoff (Measure.dirac t) V P t t) ∧
      ¬ NoNegative (fun t r => length (Measure.dirac t) V t r) := by
  let v (t r _ : Bool) : ℝ := if t = r then 0 else 1
  let p (r s : Bool) : ℝ := if r = s then 0 else 2
  refine ⟨v,p,fun _ => ⟨fun _ _ => ⟨measurable_of_countable _,Integrable.of_finite⟩,
    fun _ => ⟨measurable_of_countable _,Integrable.of_finite⟩⟩, ?_, ?_⟩
  · intro t r h
    norm_num [payoff, v, p, h, Ne.symm h]
  · intro h
    have hc := h false ((Quiver.Path.nil.cons (show false ⟶ true from ())).cons
      (show true ⟶ false from ()))
    norm_num [length, v] at hc

end
end Vohra.BayesMeasure
