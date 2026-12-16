module

public import Vohra.PoolLottery.Middle

@[expose] public section

/-! Section 6.3.1. The probability of a nonempty pool is split equally
in expectation among the bidders, by invariance of the product law. -/

namespace Vohra.BudgetLimit.PoolLottery
open Set MeasureTheory Function
open Vohra.Continuous (interim joint weighted_eq weighted_integrable)
open Vohra.Optimal (Rule)
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (F : Law) {r c t : ℝ}

private theorem symmetric {x : Rule I ℝ} (anon : Border.Anonymous x) (w : ℝ → ℝ)
    (i j : I) :
    (∫ z, w (z i) * x z i ∂joint (fun _ => F)) =
      ∫ z, w (z j) * x z j ∂joint (fun _ => F) := by
  let e := Equiv.swap i j
  let E := MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) e
  have he : MeasurePreserving E (joint (fun _ => F)) (joint (fun _ => F)) :=
    measurePreserving_piCongrLeft (α := fun _ : I => ℝ) (fun _ => F.μ) e
  have eq (z : I → ℝ) : E z = z ∘ e.symm := by
    funext k
    obtain ⟨l,rfl⟩ := e.surjective k
    simp only [E, MeasurableEquiv.piCongrLeft_apply_apply, comp_apply, e.symm_apply_apply]
  have swap : e i = j := Equiv.swap_apply_left i j
  rw [← he.integral_comp' (fun z => w (z j) * x z j)]
  apply integral_congr_ae
  filter_upwards with z
  have ha : x (z ∘ e.symm) (e i) = x z i := congrFun (congrFun (anon e.symm) z) i
  rw [eq, ← swap, ha, comp_apply, e.symm_apply_apply]

private theorem weighted_pool (i : I) (hc : c ∈ unit) :
    (∫ z, (Ici c).indicator (1 : ℝ → ℝ) (z i) * allocation I r c z i
      ∂joint (fun _ => F)) =
    (1 - F.cdf c) * interim (fun _ => F) (allocation I r c) i c := by
  have hw : Integrable ((Ici c).indicator (1 : ℝ → ℝ)) F.μ :=
    (integrable_const _).indicator measurableSet_Ici
  rw [weighted_eq (fun _ => F) (allocation_feasible I r c).1 i hw,
    ← prob_above F hc, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : c ≤ t
  · rw [indicator_of_mem (mem_Ici.mpr ht), Pi.one_apply, one_mul,
      indicator_of_mem (mem_Ici.mpr ht)]
    apply integral_congr_ae
    filter_upwards with z using same_offer_top i z ht
  simp [indicator_of_notMem (show t ∉ Ici c from ht)]

/-- For finite i.i.d. bids with a density on the unit interval and an upper cutoff there
weakly above the reserve, total winning probability in the pool equals the probability that
some bidder enters it. -/
theorem pool_mass (i : I) (hc : c ∈ unit) (le : r ≤ c) :
    (Fintype.card I : ℝ) * ((1 - F.cdf c) * interim (fun _ => F) (allocation I r c) i c) =
      1 - F.cdf c ^ Fintype.card I := by
  let miss := univ.pi (fun _ : I => Iio c)
  have hm : MeasurableSet miss := .univ_pi fun _ => measurableSet_Iio
  have hp : (joint (fun _ : I => F)).real miss = F.cdf c ^ Fintype.card I := by
    rw [measureReal_def, joint, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const,
      Finset.card_univ, ← prob_below F hc]
    rfl
  let w := (Ici c).indicator (1 : ℝ → ℝ)
  have hw : Integrable w F.μ := (integrable_const _).indicator measurableSet_Ici
  obtain ⟨hx,anon⟩ := allocation_feasible I r c
  calc
    _ = ∑ j : I, ∫ z, w (z j) * allocation I r c z j ∂joint (fun _ => F) := by
      have he (j : I) := (symmetric F anon w j i).trans (weighted_pool F (r := r) i hc)
      simp_rw [he]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (joint (fun _ : I => F)).real missᶜ := by
      rw [← integral_finsetSum _ (fun j _ => weighted_integrable (fun _ => F) hx j hw),
        ← integral_indicator_one hm.compl]
      apply integral_congr_ae
      filter_upwards with z using pool_filled le z
    _ = _ := by rw [probReal_compl_eq_one_sub hm, hp]

/-- With n i.i.d. bids from a density on the unit interval and a pooling cutoff c there
weakly above the reserve, every report at or above c gets the average of the first n powers
of F(c) starting at exponent zero, even when the pool has zero mass. -/
theorem interim_top (i : I) (hc : c ∈ unit) (le : r ≤ c) (high : c ≤ t) :
    interim (fun _ => F) (allocation I r c) i t = pool F (Fintype.card I) c := by
  have hn : (Fintype.card I : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have he : interim (fun _ => F) (allocation I r c) i t =
      interim (fun _ => F) (allocation I r c) i c := by
    apply integral_congr_ae
    filter_upwards with z using same_offer_top i z high
  rw [he, pool]
  by_cases empty : F.cdf c = 1
  · rw [interim_empty_pool F i hc le empty]
    simp [empty, hn]
  apply (eq_div_iff hn).mpr
  apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm empty))
  rw [geom_sum_mul_neg, ← pool_mass F i hc le]
  ring

/-- For n ≥ 1 bids drawn independently from one density on [0,1] and cutoffs 0 ≤ r ≤ c ≤ 1, sharing
the item equally among bids at least c or, if none qualify, among the highest bids meeting r and
otherwise withholding it gives every report in [0,1] its winning chance in (6.30). -/
theorem interim_eq (hr : 0 ≤ r) (le : r ≤ c) (hc : c ≤ 1) (i : I) :
    EqOn (interim (fun _ => F) (allocation I r c) i) (chance F (Fintype.card I) r c) unit := by
  intro t ht
  unfold chance
  split
  · rename_i h
    apply integral_eq_zero_of_ae
    filter_upwards with z
    exact below_reserve (update z i t) i (by rwa [update_self])
  rename_i h
  split
  · rename_i high
    exact interim_middle F i ht (le_of_not_gt h) high
  rename_i high
  exact interim_top F i ⟨hr.trans le, hc⟩ le (le_of_not_gt high)

end
end Vohra.BudgetLimit.PoolLottery
