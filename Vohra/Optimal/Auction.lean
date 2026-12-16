module

public import Vohra.Optimal.Prior
public import Vohra.IC.Bayesian

@[expose] public section

/-! Chapter 6.2.2. Expected payments of any Bayesian feasible mechanism are
bounded by virtual surplus. A monotone allocation with discrete envelope
charges attains that bound, even with ex-post incentives and participation. -/

namespace Vohra.Optimal
open Finset Function IC
noncomputable section
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]

/-- At each profile agent i receives probability x r i, with one object available. -/
def Feasible (x : Rule I T) : Prop :=
  (∀ r i, 0 ≤ x r i) ∧ ∀ r, ∑ i, x r i ≤ 1

/-- At every profile, honesty maximizes expected payoff over the allocation lottery. -/
def Dominant (v : I → T → ℝ) (x p : Rule I T) : Prop :=
  ∀ i r, Honest (table (linear (v i)) (offers x i r)) (offers p i r)

/-- At every report profile, expected honest payoff over the allocation lottery is nonnegative. -/
def ExPostIR (v : I → T → ℝ) (x p : Rule I T) : Prop :=
  ∀ i r, IR (table (linear (v i)) (offers x i r)) (offers p i r)

def BIC (F : Prior I T) (v : I → T → ℝ) (x p : Rule I T) : Prop :=
  ∀ i, Honest (table (linear (v i)) (F.interim x i)) (F.interim p i)

def InterimIR (F : Prior I T) (v : I → T → ℝ) (x p : Rule I T) : Prop :=
  ∀ i, IR (table (linear (v i)) (F.interim x i)) (F.interim p i)

variable {v : I → T → ℝ} {x p : Rule I T} {F : Prior I T}

theorem expected_payoff (F : Prior I T) (v : I → T → ℝ) (x p : Rule I T) (i : I) (t s : T) :
    ∑ r, F.prob r * (v i t * x (update r i s) i - p (update r i s) i) =
      v i t * F.interim x i s - F.interim p i s := by
  simp only [Prior.interim, offers, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro r _
  ring

/-- Under independent finite type draws and risk-neutral linear private values, checking truthfulness on expected quantities and payments is exactly checking each type’s expected payoff against every report. -/
theorem bic_iff (F : Prior I T) (v : I → T → ℝ) (x p : Rule I T) :
    BIC F v x p ↔ ∀ i t s,
      (∑ r, F.prob r * (v i t * x (update r i s) i - p (update r i s) i)) ≤
        ∑ r, F.prob r * (v i t * x (update r i t) i - p (update r i t) i) := by
  simp only [BIC, Honest, table, linear, expected_payoff]

theorem Dominant.bic (h : Dominant v x p) (F : Prior I T) : BIC F v x p := by
  rw [bic_iff]
  intro i t s
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h i r t s) (F.prob_pos r).le

theorem ExPostIR.interim (h : ExPostIR v x p) (F : Prior I T) : InterimIR F v x p := by
  intro i t
  unfold table linear
  rw [← expected_payoff]
  exact sum_nonneg fun r _ => mul_nonneg (F.prob_pos r).le (h i r t)

variable [LinearOrder T]

def MonotoneRule (x : Rule I T) : Prop := ∀ i r, Monotone (offers x i r)

def charges (v : I → T → ℝ) (x : Rule I T) : Rule I T :=
  fun r i => price (v i) (offers x i r) (r i)

def scores (F : Prior I T) (v : I → T → ℝ) : I → T → ℝ :=
  fun i => virtual (F.mass i) (v i)

omit [Fintype I] in
theorem offers_charges (v : I → T → ℝ) (x : Rule I T) (r : I → T) (i : I) :
    offers (charges v x) i r = price (v i) (offers x i r) := by
  funext t
  change price (v i) (offers x i (update r i t)) ((update r i t) i) = _
  rw [offers_update, update_self]

omit [Fintype I] in
theorem charges_dominant (hv : ∀ i, StrictMono (v i)) (hx : MonotoneRule x) :
    Dominant v x (charges v x) := by
  intro i r
  rw [offers_charges]
  exact price_IC (hv i) (hx i r)

theorem charges_IR (hv : ∀ i, StrictMono (v i)) (hx : Feasible x) :
    ExPostIR v x (charges v x) := by
  intro i r
  rw [offers_charges]
  exact price_IR (hv i) (fun _ => hx.1 _ _)

/-- For finitely many risk-neutral bidders with independent full-support draws on a common finite
ordered type set, strictly increasing private unit values and payoffs equal to unit value times
quantity minus payment, unrestricted charges can make honesty optimal in expectation exactly when
each bidder’s expected quantity never falls with type (6.2.1). -/
theorem bic_monotone (hv : ∀ i, StrictMono (v i)) :
    (∃ p, BIC F v x p) ↔ ∀ i, Monotone (F.interim x i) := by
  constructor
  · rintro ⟨p,hp⟩ i
    exact (hp i).monotone (linear_dd (hv i))
  · intro hm
    let P : Rule I T := fun r i => price (v i) (F.interim x i) (r i)
    refine ⟨P, fun i => ?_⟩
    have he : F.interim P i = price (v i) (F.interim x i) := by
      funext t
      simp [Prior.interim, offers, P, ← sum_mul, F.prob_sum]
    rw [he]
    exact price_IC (hv i) (hm i)

/-- For finitely many risk-neutral bidders with independent full-support draws on a common finite
ordered type set and payoffs equal to private unit value times quantity minus payment, Bayesian
truth and interim participation at zero bound expected revenue by expected virtual surplus (§6.2.2). -/
theorem revenue_bound (h : BIC F v x p) (hr : InterimIR F v x p) :
    F.expected p ≤ F.weighted (scores F v) x := by
  rw [F.expected_eq, F.weighted_eq]
  exact sum_le_sum fun i _ => virtual_upper (F.pos i) (h i) (hr i)

/-- For any allocation to finitely many bidders with linear private values and independent draws
giving each type in a common finite order positive probability, discrete envelope charges that leave
the lowest type zero rent and make each downward step a tie yield expected revenue equal to expected
virtual surplus (§6.2.2). -/
theorem revenue_identity (F : Prior I T) (v : I → T → ℝ) (x : Rule I T) :
    F.expected (charges v x) = F.weighted (scores F v) x := by
  rw [F.expected_eq, F.weighted_eq]
  apply sum_congr rfl
  intro i _
  unfold Prior.interim
  simp only [offers_charges, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset T)) (t := (univ : Finset (I → T)))
    (f := fun t r => F.mass i t * scores F v i t * (F.prob r * offers x i r t))]
  apply sum_congr rfl
  intro r _
  have hh := congrArg (fun z => F.prob r * z) (virtual_identity (F.pos i) (v i) (offers x i r))
  simp only [mul_sum] at hh
  unfold scores
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hh

def OptimalAuction (F : Prior I T) (v : I → T → ℝ) (x p : Rule I T) : Prop :=
  Feasible x ∧ Dominant v x p ∧ ExPostIR v x p ∧ BIC F v x p ∧ InterimIR F v x p ∧
  ∀ y z, Feasible y → BIC F v y z → InterimIR F v y z → F.expected z ≤ F.expected p

end
end Vohra.Optimal
