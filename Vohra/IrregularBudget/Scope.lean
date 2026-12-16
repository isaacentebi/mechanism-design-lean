module

public import Vohra.IrregularBudget.Auction

@[expose] public section

/-! Any admissible implementation of the proposed allocation loses,
including subsidies and changes on reports of probability zero. -/

namespace Vohra.BudgetLimit.Irregular
open MeasureTheory Set
open Vohra.Optimal (Rule)
open Vohra.Continuous (expected interim)
noncomputable section

variable {A : ℝ → ℝ} {r c u : ℝ}

private theorem posted_ae (h : A =ᵐ[law.μ] chance law 1 r c) :
    A =ᵐ[volume.restrict (Ioc 0 1)] posted r := by
  rw [chance_one,Filter.EventuallyEq,Continuous.Law.μ] at h
  have hm : Measurable (fun t => ENNReal.ofReal (law.pdf t)) :=
    density_continuous.measurable.ennreal_ofReal
  rw [ae_withDensity_iff hm] at h
  exact h.mono fun t ht => ht (ENNReal.ofReal_ne_zero_iff.mpr (density_positive t))

private theorem top_lower (hr : r ∈ unit) (hlt : r < 1) (hm : MonotoneOn A unit)
    (h : A =ᵐ[volume.restrict (Ioc 0 1)] posted r) : r ≤ top A := by
  have tail : volume (Ioc r (1:ℝ)) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hlt)
  have he : A =ᵐ[volume.restrict (Ioc r 1)] posted r :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hr.1 le_rfl) le_rfl) h
  obtain ⟨t,ht,heq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae tail he
  have ht' : t ∈ unit := ⟨hr.1.trans ht.1.le,ht.2⟩
  have h₁ := hm ht' (right_mem_Icc.mpr zero_le_one) ht.2
  rw [heq,posted,ite_eq_right (not_lt.mpr ht.1.le)] at h₁
  have hi : (∫ t in (0:ℝ)..1, A t) = ∫ t in (0:ℝ)..1, posted r t := by
    apply intervalIntegral.integral_congr_ae_restrict
    rwa [uIoc_of_le zero_le_one]
  have hp := (top_one law hr.1 hr.2 le_rfl).2
  rw [chance_one,top,show posted r 1 = 1 from ite_eq_right (not_lt.mpr hr.2)] at hp
  rw [top,hi]
  linarith

/-- With one bidder under this law, any feasible interim allocation agreeing with (6.30) almost everywhere earns at most 357/4096 net of nonnegative bottom utility, allowing that utility to relax the 7/32 budget constraint. -/
theorem allocation_bound (hr : r ∈ unit) (hu : 0 ≤ u)
    (hf : Feasible law 1 (budget + u) A) (ha : A =ᵐ[law.μ] chance law 1 r c) :
    revenue law A - u ≤ 357/4096 := by
  have h := posted_ae ha
  have eq : revenue law A = revenue law (posted r) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le zero_le_one]
    filter_upwards [h] with t ht
    rw [ht]
  rw [eq,posted_revenue positive hr]
  rcases hr.2.eq_or_lt with h1|hlt
  · rw [h1,cdf_one]
    linarith
  exact (posted_bound hr hu ((top_lower hr hlt hf.mono h).trans hf.budget)).1

/-- The example lottery strictly beats every feasible one-bidder LR entry whose allocation agrees almost everywhere with the conjectured form at any unit-interval reserve, even if its own declared cutoffs differ. -/
theorem LR_strict {a d : ℝ} (hr : r ∈ unit) (hf : LR law 1 budget a d A)
    (ha : A =ᵐ[law.μ] chance law 1 r c) :
    objective law a d A < objective law (3/16) (1/4) lottery := by
  rw [← revenue_eq_objective positive hf,lottery_objective]
  have h := allocation_bound hr (u := 0) le_rfl (by simpa using hf.feasible) ha
  linarith

variable {x p : Rule Unit ℝ}

/-- For one bidder drawn from this law, every feasible Bayesian truthful interim-voluntary auction with integrable charges capped at 7/32 and interim allocation (6.30) almost everywhere earns at most 357/4096, even allowing subsidies, and is strictly beaten by the feasible lottery. -/
theorem auction_bound (hr : r ∈ unit) (h : Rival law budget x p)
    (ha : interim (fun _ => law) x () =ᵐ[law.μ] chance law 1 r c) :
    expected (fun _ => law) p ≤ 357/4096 ∧
      expected (fun _ => law) p < expected (fun _ => law) charges := by
  have hu := BudgetBridge.bottom_nonneg h.participation
  have hf := BudgetBridge.average_feasible h.feasible h.integrable h.honest h.budget
  have he := BudgetBridge.average_revenue positive h.integrable h.honest
  have ha' : BudgetBridge.average law x =ᵐ[law.μ] chance law 1 r c := by
    filter_upwards [ha] with t ht
    simpa [BudgetBridge.average] using ht
  rw [Fintype.card_unit] at hf
  have hb := allocation_bound hr hu hf ha'
  rw [he,Fintype.card_unit,Nat.cast_one,one_mul,lottery_auction.2.2]
  exact ⟨hb,hb.trans_lt (by norm_num)⟩

/-- Under the example law no Bayesian truthful, interim-voluntary, hard-budget implementation of the one-bidder (6.30) lottery at any ordered cutoffs can be revenue-maximizing, regardless of the charge rule. -/
theorem no_best (hr : 0 ≤ r) (hrc : r ≤ c) (hc : c ≤ 1) (p : Rule Unit ℝ) :
    ¬Best law budget (PoolLottery.allocation Unit r c) p := by
  intro h
  have he : EqOn (interim (fun _ => law) (PoolLottery.allocation Unit r c) ())
      (chance law 1 r c) unit := by
    simpa using PoolLottery.interim_eq law hr hrc hc ()
  have bound := auction_bound ⟨hr,hrc.trans hc⟩ h.toRival
    (law.ae_mem.mono fun _ ht => he ht)
  exact bound.2.not_ge (h.best _ _ lottery_auction.1)

end
end Vohra.BudgetLimit.Irregular
