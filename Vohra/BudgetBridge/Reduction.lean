module

public import Vohra.BudgetLimit.Basic
public import Vohra.Continuous.Border

@[expose] public section

/-! Section 6.3.1. Average the bidders' interim menus before applying the
envelope formula, so that a subsidy at zero is counted in both the cap and revenue. -/

namespace Vohra.BudgetLimit.BudgetBridge
open MeasureTheory Set
open Vohra.Continuous (interim joint ae_box InBox BIC InterimIR IntegrablePayments expected)
open Vohra.Optimal (Rule)
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {F : Law} {x p : Rule I ℝ} {b : ℝ}

/-- The arithmetic mean across bidders of their interim allocations or charges at report t. -/
def average (F : Law) (y : Rule I ℝ) (t : ℝ) :=
  (∑ i, interim (fun _ => F) y i t) / (Fintype.card I : ℝ)

/-- A zero type values the object at zero, so its utility is minus its charge. -/
def bottom (F : Law) (p : Rule I ℝ) :=
  (∑ i, -interim (fun _ => F) p i 0) / (Fintype.card I : ℝ)

private theorem bottom_eq (F : Law) (p : Rule I ℝ) : bottom F p = -average F p 0 := by
  rw [bottom, average, Finset.sum_neg_distrib, neg_div]

/-- With interim participation at every type on [0,1], the mean utility at zero is nonnegative. -/
theorem bottom_nonneg (hir : InterimIR (fun _ => F) x p) : 0 ≤ bottom F p := by
  refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (Nat.cast_nonneg _)
  simpa only [zero_mul, zero_sub] using hir i 0 (left_mem_Icc.mpr F.le)

private theorem average_honest (hic : BIC (fun _ => F) x p) :
    IC.HonestOn unit (average F x) (average F p) := by
  intro t ht s hs
  simp only [average, ← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hic i t ht s hs)
    (Nat.cast_nonneg _)

variable [Nonempty I]

private theorem integral_average (F : Law) (y : Rule I ℝ) {μ : Measure ℝ} (hμ : μ ≤ F.μ)
    (hy : ∀ i, Integrable (fun r => y r i) (joint (fun _ => F))) :
    (Fintype.card I : ℝ) * (∫ t, average F y t ∂μ) =
      ∑ i, ∫ t, interim (fun _ => F) y i t ∂μ := by
  have hi (i : I) : Integrable (interim (fun _ => F) y i) μ :=
    ((Continuous.replace_preserving (fun _ => F) i).integrable_comp_of_integrable
      (hy i)).integral_prod_left.mono_measure hμ
  unfold average
  rw [integral_div, integral_finsetSum _ (fun i _ => hi i),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- With a positive finite number of i.i.d. bids drawn from a density on [0,1], the mean
interim chance in any feasible one-object allocation satisfies every upper-tail supply bound. -/
theorem average_tails (F : Law) (hx : Continuous.Feasible 0 1 x) (s : ℝ) (hs : s ∈ unit) :
    (Fintype.card I : ℝ) * mass F (average F x) s ≤ 1 - F.cdf s ^ Fintype.card I := by
  have sub : Ioc s 1 ⊆ unit := fun _ ht => ⟨hs.1.trans ht.1.le, ht.2⟩
  have miss : 1 - F.μ.real (Ioc s 1) = F.cdf s := by
    have pr : F.μ.real (Ioc s 1) = ∫ t in s..1, F.pdf t := by
      rw [intervalIntegral.integral_of_le hs.2]
      simpa using F.setIntegral_eq measurableSet_Ioc sub (fun _ => 1)
    obtain ⟨l,r⟩ := (IntervalIntegrable.trans_iff (show s ∈ uIcc (0:ℝ) 1 by
      rwa [uIcc_of_le F.le])).mp F.integrable
    rw [pr, sub_eq_iff_eq_add]
    exact ((intervalIntegral.integral_add_adjacent_intervals l r).trans F.total).symm
  rw [mass, intervalIntegral.integral_of_le hs.2, ← F.setIntegral_eq measurableSet_Ioc sub,
    integral_average F x Measure.restrict_le_self (hx.integrable _)]
  simpa only [miss, Finset.prod_const, Finset.card_univ] using
    Continuous.border (fun _ => F) hx (fun _ => Ioc s 1) (fun _ => measurableSet_Ioc)

private theorem average_cap (hp : IntegrablePayments (fun _ => F) p)
    (cap : ∀ r, InBox 0 1 r → ∀ i, p r i ≤ b) : average F p 1 ≤ b := by
  have ht := right_mem_Icc.mpr F.le
  have bound (i : I) : interim (fun _ => F) p i 1 ≤ b := by
    have h := integral_mono_ae (hp.2 i 1 ht) (integrable_const b)
      ((ae_box (fun _ : I => F)).mono fun _ hr => cap _ (hr.update i ht) i)
    simpa [interim] using h
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card I : ℝ))).mpr
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm b] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)

/-- For n ≥ 1 private values drawn independently from one density on [0,1], if a measurable one-item
auction makes truth maximize expected value won minus payment and charges are integrable jointly and
at each own report and capped at every profile, the average interim chances are feasible at the cap
plus mean utility at value zero. -/
theorem average_feasible (hx : Continuous.Feasible 0 1 x)
    (hp : IntegrablePayments (fun _ => F) p) (hic : BIC (fun _ => F) x p)
    (cap : ∀ r, InBox 0 1 r → ∀ i, p r i ≤ b) :
    Feasible F (Fintype.card I) (b + bottom F p) (average F x) := by
  have h := average_honest hic
  refine ⟨?_, h.monotone, ?_, average_tails F hx⟩
  · intro t ht
    refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (Nat.cast_nonneg _)
    exact integral_nonneg_of_ae ((ae_box (fun _ : I => F)).mono fun _ hr =>
      (hx.2 _ (hr.update i ht)).1 i)
  · have eq := ((IC.payment_formula ordConnected_Icc (left_mem_Icc.mpr F.le)).mp h).2
      1 (right_mem_Icc.mpr F.le)
    apply sub_le_iff_le_add.mp
    simpa only [eq, one_mul, zero_mul, zero_sub, top, bottom_eq] using average_cap hp cap

/-- For n ≥ 1 private values drawn independently from one density positive almost everywhere on
[0,1], if payments are integrable jointly and at every own report and truth maximizes expected value
won minus payment, revenue per bidder equals the virtual surplus of the average interim chances
minus mean utility at value zero. -/
theorem average_revenue (hf : F.Positive) (hp : IntegrablePayments (fun _ => F) p)
    (hic : BIC (fun _ => F) x p) :
    expected (fun _ => F) p = (Fintype.card I : ℝ) * (revenue F (average F x) - bottom F p) := by
  have eq (i : I) : (∫ r, p r i ∂joint (fun _ => F)) =
      ∫ t, interim (fun _ => F) p i t ∂F.μ :=
    Continuous.resample (fun _ => F) i (hp.1 i)
  have virt : (∫ t, F.virtual t * average F x t ∂F.μ) = revenue F (average F x) := by
    rw [F.integral_eq]
    exact intervalIntegral.integral_congr fun t _ => mul_left_comm _ _ _
  rw [expected, integral_finsetSum _ (fun i _ => hp.1 i)]
  simp_rw [eq]
  rw [← integral_average F p le_rfl hp.1, F.revenue_eq hf (average_honest hic), virt,
    zero_mul, zero_sub, bottom_eq]

/-- For n ≥ 1 independent private values from a common positive continuous density on [0,1] with
strictly increasing virtual values, a measurable one-item auction with Bayesian truthfulness,
nonnegative interim payoffs and charges integrable jointly and at each own report under a common
hard cap has average interim chances feasible at the cap plus mean utility at zero and earns their
virtual surplus less that utility per bidder. -/
theorem reduce (hf : Regular F) (hx : Continuous.Feasible 0 1 x)
    (hp : IntegrablePayments (fun _ => F) p) (hic : BIC (fun _ => F) x p)
    (hir : InterimIR (fun _ => F) x p) (cap : ∀ r, InBox 0 1 r → ∀ i, p r i ≤ b) :
    ∃ (A : ℝ → ℝ) (u : ℝ), 0 ≤ u ∧ Feasible F (Fintype.card I) (b + u) A ∧
      expected (fun _ : I => F) p = (Fintype.card I : ℝ) * (revenue F A - u) :=
  ⟨average F x, bottom F p, bottom_nonneg hir, average_feasible hx hp hic cap,
    average_revenue (Filter.Eventually.of_forall hf.pos) hp hic⟩

end
end Vohra.BudgetLimit.BudgetBridge
