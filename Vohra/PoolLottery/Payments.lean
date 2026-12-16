module

public import Vohra.PoolLottery.Top

@[expose] public section

/-! Section 6.3.1. Charge the envelope of the interim probability once
for the bidder's own report, regardless of the other reports or the draw.
Outside the report space use the same constant extension as in §6.2.7. -/

namespace Vohra.BudgetLimit.PoolLottery
open Set MeasureTheory Function
open Vohra.IC (envelope envelope_honest)
open Vohra.Continuous (interim joint InBox BIC InterimIR IntegrablePayments expected)
open Vohra.Optimal (Rule offers)
noncomputable section

def collect (I : Type) (A : ℝ → ℝ) : Rule I ℝ :=
  fun z i => Continuous.extend 0 1 (fun _ => envelope A 0 0) i (z i)

variable {I : Type} {A : ℝ → ℝ} {F : Law} {r c b t : ℝ}

/-- For any allocation schedule, a bidder whose report lies in [0,1] pays the normalized
envelope charge at that report. -/
theorem collect_eq (A : ℝ → ℝ) (z : I → ℝ) (i : I) (ht : z i ∈ unit) :
    collect I A z i = envelope A 0 0 (z i) :=
  Continuous.extend_eq (fun _ => envelope A 0 0) i ht

/-- For any common allocation schedule, relabeling bidders just relabels their envelope charges. -/
theorem collect_anonymous (I : Type) (A : ℝ → ℝ) : Border.Anonymous (collect I A) := by
  intro e
  funext z i
  simp [Border.relabel, collect, Continuous.extend]

/-- If the allocation schedule is nondecreasing on [0,1], each bidder’s envelope charge is a
measurable function of the report profile. -/
theorem collect_measurable (hm : MonotoneOn A unit) (i : I) :
    Measurable fun z => collect I A z i := by
  have ic := envelope_honest ordConnected_Icc (left_mem_Icc.mpr zero_le_one) hm 0
  have mono := Continuous.extend_monotone (w := fun _ : I => envelope A 0 0)
    zero_le_one i (Budget.Continuous.charge_mono ic)
  exact mono.measurable.comp (measurable_pi_apply i)

/-- For a nondecreasing interim probability on the unit interval whose top envelope charge
fits the budget, each bidder pays a nonnegative amount within budget regardless of the other
bids or who wins. -/
theorem collect_bound (hm : MonotoneOn A unit) (hb : top A ≤ b) (z : I → ℝ) (i : I) :
    collect I A z i ∈ Icc 0 b := by
  have ic := envelope_honest ordConnected_Icc (left_mem_Icc.mpr zero_le_one) hm 0
  have mono := Budget.Continuous.charge_mono ic
  have ht : max 0 (min 1 (z i)) ∈ unit := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have h0 : envelope A 0 0 0 = 0 := by simp [envelope]
  have h1 : envelope A 0 0 1 = top A := by simp [envelope, top]
  exact ⟨h0.symm.trans_le (mono (left_mem_Icc.mpr zero_le_one) ht ht.1),
    (mono ht (right_mem_Icc.mpr zero_le_one) ht.2).trans (h1.trans_le hb)⟩

variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- For any allocation schedule, reporting a value in [0,1] incurs its normalized envelope
charge regardless of the other bids. -/
theorem offer_collect (A : ℝ → ℝ) (i : I) (z : I → ℝ) (ht : t ∈ unit) :
    offers (collect I A) i z t = envelope A 0 0 t := by
  rw [offers, collect_eq _ _ _ (by rwa [update_self]), update_self]

/-- With finitely many independent draws from a common density on [0,1], each report in [0,1]
has interim payment equal to its normalized envelope charge for any allocation schedule. -/
theorem interim_collect (F : Law) (A : ℝ → ℝ) (i : I) (ht : t ∈ unit) :
    interim (fun _ => F) (collect I A) i t = envelope A 0 0 t := by
  simp [interim, fun z => offer_collect A i z ht]

/-- With finitely many independent draws from a common density on [0,1] and a nondecreasing
allocation whose top charge fits the budget, each bidder’s envelope payment is integrable over
all reports and with that bidder’s report fixed at any value in [0,1]. -/
theorem collect_integrable (I : Type) [Fintype I] [DecidableEq I] (F : Law)
    (hm : MonotoneOn A unit) (hb : top A ≤ b) :
    IntegrablePayments (fun _ => F) (collect I A) := by
  constructor
  · intro i
    refine .of_bound (collect_measurable hm i).aestronglyMeasurable b ?_
    filter_upwards with z
    have h := collect_bound hm hb z i
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  intro i t ht
  simp_rw [fun z => offer_collect A i z ht]
  exact integrable_const _

/-- For finite i.i.d. bidders with a unit-interval density positive almost everywhere and
a nondecreasing interim allocation satisfying the top budget test, the envelope charges
with zero bottom rent earn the bidder count times the allocation's virtual revenue. -/
theorem collect_revenue (I : Type) [Fintype I] [DecidableEq I] (hf : F.Positive)
    (hm : MonotoneOn A unit) (hb : top A ≤ b) :
    expected (fun _ => F) (collect I A) = (Fintype.card I : ℝ) * revenue F A := by
  have ic := envelope_honest ordConnected_Icc (left_mem_Icc.mpr zero_le_one) hm 0
  have hp := collect_integrable I F hm hb
  have each (i : I) : (∫ z, collect I A z i ∂joint (fun _ => F)) = revenue F A := by
    calc
      _ = ∫ t, interim (fun _ => F) (collect I A) i t ∂F.μ :=
        Continuous.resample (fun _ => F) i (hp.1 i)
      _ = ∫ t, envelope A 0 0 t ∂F.μ := integral_congr_ae
        (F.ae_mem.mono fun _ ht => interim_collect F A i ht)
      _ = _ := by
        rw [F.revenue_eq hf ic, F.integral_eq, show envelope A 0 0 0 = 0 by simp [envelope],
          zero_mul, sub_zero, sub_zero]
        exact intervalIntegral.integral_congr fun _ _ => mul_left_comm _ _ _
  rw [expected, integral_finsetSum _ (fun i _ => hp.1 i)]
  simp_rw [each]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- For n independent private values from a common positive continuous density on [0,1] with
strictly increasing virtual values, if cutoffs 0 ≤ r ≤ c ≤ 1 make (6.30) feasible with c in the
pool, charging the normalized price of each report even on losses respects the common budget, makes
truth maximize expected value won minus payment with nonnegative payoff and earns n times the
program objective. -/
theorem implement (I : Type) [Fintype I] [DecidableEq I] (hf : Regular F)
    (hr : 0 ≤ r) (le : r ≤ c) (hc : c ≤ 1)
    (h : Feasible F (Fintype.card I) b (chance F (Fintype.card I) r c)) :
    let A := chance F (Fintype.card I) r c
    let x := allocation I r c
    let p := collect I A
    Continuous.Feasible 0 1 x ∧ IntegrablePayments (fun _ => F) p ∧
    BIC (fun _ => F) x p ∧ InterimIR (fun _ => F) x p ∧
    (∀ z, InBox 0 1 z → ∀ i, p z i ≤ b) ∧
    expected (fun _ => F) p = (Fintype.card I : ℝ) * revenue F A := by
  intro A x p
  have ic := envelope_honest ordConnected_Icc (left_mem_Icc.mpr F.le) h.mono 0
  have hx (i : I) := interim_eq F hr le hc i
  refine ⟨(allocation_feasible I r c).1, collect_integrable I F h.mono h.budget, ?_, ?_,
    fun z _ i => (collect_bound h.mono h.budget z i).2,
    collect_revenue I (Filter.Eventually.of_forall hf.pos) h.mono h.budget⟩
  · intro i t ht s hs
    rw [hx i ht, hx i hs, interim_collect F A i ht, interim_collect F A i hs]
    exact ic t ht s hs
  intro i t ht
  rw [hx i ht, interim_collect F A i ht, envelope, sub_zero, sub_sub_cancel]
  exact intervalIntegral.integral_nonneg ht.1 fun _ hu => h.nn _ ⟨hu.1, hu.2.trans ht.2⟩

end
end Vohra.BudgetLimit.PoolLottery
