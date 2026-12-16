module

public import Vohra.SymmetryLaw.Interim

@[expose] public section

/-! Pages 110–114. Bidders compare expected private value less expected
charge. Values are applied to realized allocations before either lottery
is averaged. -/

namespace Vohra.SymmetryLaw
open Finset Optimal
noncomputable section

variable {I T A : Type} [Fintype I] [DecidableEq I]

def gross (D : Lottery T) (v : T → A → ℝ) (M : Mechanism I T A) (i : I) : IC.Table T ℝ :=
  fun t => interim D M (fun z => v t z.1) i

def payment (D : Lottery T) (M : Mechanism I T A) := interim D M Prod.snd

def BIC (D : Lottery T) (v : T → A → ℝ) (M : Mechanism I T A) : Prop :=
  ∀ i, IC.Honest (gross D v M i) (payment D M i)

def InterimIR (D : Lottery T) (v : T → A → ℝ) (M : Mechanism I T A) : Prop :=
  ∀ i, IC.IR (gross D v M i) (payment D M i)

def revenue (D : Lottery T) (M : Mechanism I T A) : ℝ :=
  (D.iid I).expected (fun r => score M Prod.snd (D.draw ∘ r))

structure Admissible (K : Set (I → A)) (D : Lottery T) (v : T → A → ℝ)
    (M : Mechanism I T A) : Prop where
  feasible : Feasible K M
  truthful : BIC D v M
  voluntary : InterimIR D v M

variable {K : Set (I → A)} {D : Lottery T} {v : T → A → ℝ} {M : Mechanism I T A}

/-- For each true type and report, expected value less expected charge equals the expected net
payoff on the realized allocation and charge. -/
theorem interim_payoff (D : Lottery T) (v : T → A → ℝ) (M : Mechanism I T A)
    (i : I) (t r : T) :
    gross D v M i t r - payment D M i r = interim D M (fun z => v t z.1 - z.2) i r := by
  simp only [gross, payment, interim, atReport, score, Lottery.expect, mul_sub, sum_sub_distrib]

/-- With identical independent draws and common private values, the shuffled expected payoff for
each true type and every possible report equals the average of the original bidders' expected
payoffs for that pair. -/
theorem payoff_symmetrize (D : Lottery T) (v : T → A → ℝ) (M : Mechanism I T A)
    (i : I) (t r : T) :
    gross D v (symmetrize M) i t r - payment D (symmetrize M) i r =
      (∑ j, (gross D v M j t r - payment D M j r)) / Fintype.card I := by
  simp only [interim_payoff, interim_symmetrize]

/-- When bidders draw independently from one distribution and share a private value function, the
shuffle preserves truthfulness in expected value minus payment. -/
theorem bic_symmetrize (h : BIC D v M) : BIC D v (symmetrize M) := by
  intro i t r
  rw [payoff_symmetrize, payoff_symmetrize]
  exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => h j t r) (Nat.cast_nonneg _)

/-- With identical independent draws and common private values, shuffling preserves nonnegative
expected truthful payoff at every type. -/
theorem ir_symmetrize (h : InterimIR D v M) : InterimIR D v (symmetrize M) := by
  intro i t
  rw [payoff_symmetrize]
  exact div_nonneg (sum_nonneg fun j _ => h j t) (Nat.cast_nonneg _)

/-- Total expected revenue under independent draws from one finite type distribution is the sum of
the bidders' expected interim charges. -/
theorem revenue_eq (D : Lottery T) (M : Mechanism I T A) :
    revenue D M = ∑ i, D.expect (payment D M i) := by
  rw [revenue, Prior.expected_eq]
  exact sum_congr rfl fun i _ => sum_congr rfl fun s _ =>
    congrArg (D.mass s * ·) (atReport_draw D (score M Prod.snd) i s).symm

/-- With independent draws from one finite type distribution, a uniform shuffle preserves expected
revenue even when the original bidders faced different charges. -/
theorem revenue_symmetrize (D : Lottery T) (M : Mechanism I T A) :
    revenue D (symmetrize M) = revenue D M := by
  rw [revenue_eq, revenue_eq]
  simp only [Lottery.expect, payment]
  rw [sum_comm, sum_comm (s := (univ : Finset I))]
  simp only [← mul_sum, total_symmetrize]

/-- In an anonymous mechanism with identical independent draws, revenue per bidder equals the
expected interim charge of any one bidder. -/
theorem Anonymous.per_capita (h : Anonymous M) (D : Lottery T) (i : I) :
    revenue D M / Fintype.card I = D.expect (payment D M i) := by
  let : Nonempty I := ⟨i⟩
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have same (j : I) : payment D M j = payment D M i := funext (h.common D Prod.snd j i)
  rw [revenue_eq]
  simp only [same, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ pos.ne']

/-- For finitely many bidders with common private values and identical independent finite type
draws, a uniform shuffle under symmetric feasibility makes a finite lottery anonymous and preserves
feasibility, Bayesian truthfulness, interim participation at zero and expected revenue when
bidders maximize expected value less payment. -/
theorem symmetrization (hk : Symmetric K) (hm : Admissible K D v M) :
    Anonymous (symmetrize M) ∧ Admissible K D v (symmetrize M) ∧
    revenue D (symmetrize M) = revenue D M ∧
    ∀ (i : I) (r : T) (g : A × ℝ → ℝ),
      interim D (symmetrize M) g i r = (∑ j, interim D M g j r) / Fintype.card I :=
  ⟨symmetrize_anonymous M,
    ⟨symmetrize_feasible hk hm.feasible, bic_symmetrize hm.truthful,
      ir_symmetrize hm.voluntary⟩,
    revenue_symmetrize D M, fun i r g => interim_symmetrize D M g i r⟩

/-- For finitely many bidders with identical independent finite type draws and common private
values, symmetric feasibility lets anonymous finite lotteries attain every expected revenue
possible under Bayesian truthfulness and interim participation at zero for expected value minus
payment. -/
theorem attainable_iff (hk : Symmetric K) (D : Lottery T) (v : T → A → ℝ) (R : ℝ) :
    (∃ M, Admissible K D v M ∧ revenue D M = R) ↔
      ∃ M, Anonymous M ∧ Admissible K D v M ∧ revenue D M = R := by
  constructor
  · rintro ⟨M, hm, eq⟩
    obtain ⟨ha, ok, rev, _⟩ := symmetrization hk hm
    exact ⟨symmetrize M, ha, ok, rev.trans eq⟩
  · rintro ⟨M, _, hm, eq⟩
    exact ⟨M, hm, eq⟩

end
end Vohra.SymmetryLaw
