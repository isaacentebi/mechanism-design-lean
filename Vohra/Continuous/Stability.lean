module

public import Vohra.Continuous.Unique
public import Vohra.Continuous.Convergence
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-! Section 6.2.7.  Under strict regularity, near-optimal virtual surplus
forces convergence in mean of allocation probabilities.  The compact set
used in this argument is just the simplex of feasible lotteries at one
profile, with no compactness assumption on a space of auction rules. -/

namespace Vohra.Continuous
open MeasureTheory Set Function Filter
open Vohra.Optimal (Rule share)
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (F : I → Law 0 1)

private def scoreSum (x : Rule I ℝ) (r : I → ℝ) := ∑ i, (F i).virtual (r i) * x r i

private theorem scoreSum_converges (hf : ∀ i, (F i).Positive) (ha : Feasible 0 1 (auction F))
    {x : ℕ → Rule I ℝ} (hx : ∀ n, Feasible 0 1 (x n))
    (hval : Tendsto (fun n => surplus F (x n)) atTop (𝓝 (surplus F (auction F)))) :
    TendstoInMeasure (joint F) (fun n => scoreSum F (x n)) atTop (scoreSum F (auction F)) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have he (n : ℕ) :
      eLpNorm (scoreSum F (x n) - scoreSum F (auction F)) 1 (joint F) =
        ENNReal.ofReal (surplus F (auction F) - surplus F (x n)) := by
    have hi : Integrable (scoreSum F (x n)) (joint F) := surplus_integrable F hf (hx n)
    have hj : Integrable (scoreSum F (auction F)) (joint F) := surplus_integrable F hf ha
    rw [eLpNorm_one_eq_lintegral_eNorm (hi.sub hj).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hi.sub hj)]
    congr 1
    change _ = (∫ r, scoreSum F (auction F) r ∂joint F) - ∫ r, scoreSum F (x n) r ∂joint F
    rw [← integral_sub hj hi]
    apply integral_congr_ae
    filter_upwards [ae_box F] with r hr
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm, scoreSum, scoreSum, abs_of_nonneg
      (sub_nonneg.mpr (Grid.upper_profile F (hx n) hr))]
  simp_rw [he]
  simpa only [sub_self, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
    ((tendsto_const_nhds (x := surplus F (auction F))).sub hval)

/-- For finitely many independent private values with densities positive almost everywhere and
strictly increasing virtual values on [0,1], if measurable allocations of at most one item
approach Myerson’s expected virtual surplus, each bidder’s mean absolute difference in winning
chance from Myerson’s rule tends to zero. -/
theorem allocation_tendsto (hf : ∀ i, (F i).Positive)
    (hreg : ∀ i, StrictMonoOn (F i).virtual (Icc 0 1))
    {x : ℕ → Rule I ℝ} (hx : ∀ n, Feasible 0 1 (x n))
    (hval : Tendsto (fun n => surplus F (x n)) atTop (𝓝 (surplus F (auction F)))) (i : I) :
    Tendsto (fun n => ∫ r, |x n r i - auction F r i| ∂joint F) atTop (𝓝 0) := by
  have ha := (myerson_regular F hf (fun j => (hreg j).monotoneOn)).1
  have hm := scoreSum_converges F hf ha hx hval
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms,_,hms⟩ := (hm.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hlim : ∀ᵐ r ∂joint F, Tendsto (fun n => |x (ns (ms n)) r i - auction F r i|)
      atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_box F, scores_distinct F hreg, hms] with r hr hs h
    let s (j : I) := (F j).virtual (r j)
    let R (y : I → ℝ) := ∑ j, s j * y j
    have hc : Continuous R :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    have he : auction F r = share s := by
      unfold auction Optimal.award
      exact congrArg share (funext fun j => extend_eq _ j (hr j))
    have hu : ∀ y ∈ lotteries I, y ≠ auction F r → R y < R (auction F r) := by
      rw [he]
      exact fun _ hy hn => unique_share hs.1 hs.2 hy hn
    have hy : Tendsto (fun n => x (ns (ms n)) r) atTop (𝓝 (auction F r)) :=
      tendsto_of_unique_optimum (lotteries_compact I) hc.continuousOn (ha.mem hr) hu
        (fun n => (hx (ns (ms n))).mem hr) h
    simpa only [sub_self, abs_zero] using
      (((tendsto_pi_nhds.mp hy) i).sub_const (auction F r i)).abs
  have hD (n : ℕ) : ∀ᵐ r ∂joint F, ‖|x (ns (ms n)) r i - auction F r i|‖ ≤ (2 : ℝ) := by
    filter_upwards [ae_box F] with r hr
    rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (by
      linarith [(hx (ns (ms n))).norm_le hr i, ha.norm_le hr i])
  have hi (n : ℕ) := (((hx (ns (ms n))).integrable F i).sub (ha.integrable F i)).abs
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F := fun n r => |x (ns (ms n)) r i - auction F r i|) (f := fun _ => (0 : ℝ))
    (fun _ => 2) (fun n => (hi n).aestronglyMeasurable) (integrable_const _) hD hlim

/-- For independent unit-interval types and transfers integrable jointly and at each report, averaging over opponents cannot increase mean absolute transfer errors. -/
theorem interim_contraction {x y : Rule I ℝ}
    (hx : IntegrablePayments F x) (hy : IntegrablePayments F y)
    (i : I) : (∫ t, |interim F x i t - interim F y i t| ∂(F i).μ) ≤
      ∫ r, |x r i - y r i| ∂joint F := by
  have hp := replace_preserving F i
  have hi : Integrable (fun r => |x r i - y r i|) (joint F) :=
    ((hx.1 i).sub (hy.1 i)).abs
  have hJ (z : Rule I ℝ) (hz : IntegrablePayments F z) : Integrable (interim F z i) (F i).μ :=
    (hp.integrable_comp_of_integrable (hz.1 i)).integral_prod_left
  rw [resample F i hi]
  apply integral_mono_ae (((hJ x hx).sub (hJ y hy)).abs)
    (hp.integrable_comp_of_integrable hi).integral_prod_left
  filter_upwards [(F i).ae_mem] with t ht
  change |interim F x i t - interim F y i t| ≤ _
  unfold interim
  rw [← integral_sub (hx.2 i t ht) (hy.2 i t ht)]
  exact abs_integral_le_integral_abs

/-- For two measurable feasible allocations under independent unit-interval laws, averaging over opponents cannot increase mean absolute allocation error. -/
theorem interim_distance_le {x y : Rule I ℝ} (hx : Feasible 0 1 x) (hy : Feasible 0 1 y)
    (i : I) : (∫ t, |interim F x i t - interim F y i t| ∂(F i).μ) ≤
      ∫ r, |x r i - y r i| ∂joint F :=
  interim_contraction F
    ⟨hx.integrable F, fun j _ ht => hx.offers_integrable F j ht⟩
    ⟨hy.integrable F, fun j _ ht => hy.offers_integrable F j ht⟩ i

namespace Grid

/-- For finitely many bidders earning private value times winning chance minus payment, with
independent values having densities positive almost everywhere and strictly increasing virtual
values on [0,1], any sequence of revenue-optimal Bayesian truthful one-item auctions with
nonnegative interim payoffs, winning chances nondecreasing in each own report and normalized
right-endpoint charges on shrinking equal grids with exact cell probabilities gives winning
chances converging to Myerson’s in mean absolute error before and after averaging over rivals. -/
theorem optimal_allocations_tendsto (hf : ∀ i, (F i).Positive)
    (hreg : ∀ i, StrictMonoOn (F i).virtual (Icc 0 1))
    {x : ∀ n, Rule I (Fin (n + 1))} (hm : ∀ n, Optimal.MonotoneRule (x n))
    (ho : ∀ n, Optimal.OptimalAuction (prior F hf n) (fun _ => high) (x n)
      (Optimal.charges (fun _ => high) (x n))) (i : I) :
    Tendsto (fun n => ∫ r, |lift (x n) r i - auction F r i| ∂joint F) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ t, |interim F (lift (x n)) i t - interim F (auction F) i t| ∂(F i).μ)
      atTop (𝓝 0) := by
  have hr := fun i => (hreg i).monotoneOn
  have ha := (myerson_regular F hf hr).1
  have hx := fun n => lift_feasible (ho n).1
  have hv : Tendsto (fun n => surplus F (lift (x n))) atTop (𝓝 (surplus F (auction F))) := by
    have hl := (step_surplus_tendsto F hf hr).sub mesh_tendsto
    rw [sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
    · intro n
      have hR : Optimum F hf n ((prior F hf n).expected (Optimal.charges (fun _ => high) (x n))) :=
        ⟨_, _, ho n, rfl⟩
      have hb := (revenue_bounds F hf hr hR).1
      rw [grid_revenue F hf (ho n).1 (hm n)] at hb
      exact sub_le_iff_le_add.mpr (hb.trans (add_le_add le_rfl
        (mul_le_of_le_one_right (mesh_pos n).le (expected_quantity _ (ho n).1).2)))
    intro n
    exact integral_mono_ae (surplus_integrable F hf (hx n)) (surplus_integrable F hf ha)
      ((ae_box F).mono fun _ hr => upper_profile F (hx n) hr)
  have he := allocation_tendsto F hf hreg hx hv i
  refine ⟨he, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he ?_
    (fun n => interim_distance_le F (hx n) ha i)⟩
  exact fun _ => integral_nonneg fun _ => abs_nonneg _

end Grid
end
end Vohra.Continuous
