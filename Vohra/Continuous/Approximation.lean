module

public import Vohra.Continuous.GridPayments
public import Mathlib.Topology.Order.Monotone
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Section 6.2.7.  Approximate each score by its value at the lower end of
the cell.  The estimates compare virtual surplus and do not require winner
convergence at ties or continuity of the virtual values. -/

namespace Vohra.Continuous.Grid
open MeasureTheory Set Function Filter
open Vohra.Optimal (Rule award share)
open scoped Topology
noncomputable section

variable {I : Type}

theorem low_mem {n : ℕ} (k : Fin (n + 1)) : low k ∈ Icc (0 : ℝ) 1 :=
  ⟨low_nonneg k, (low_lt k).le.trans (high_le k)⟩

theorem low_tendsto {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => low (index n t)) atTop (𝓝[Icc (0 : ℝ) 1] t) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ => low_mem _⟩
  have hlim : Tendsto (fun n => t - mesh n) atTop (𝓝 t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub mesh_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (contains n ht).2) (fun n => (contains n ht).1)

theorem score_tendsto (F : Law 0 1) (hm : MonotoneOn F.virtual (Icc 0 1)) :
    ∀ᵐ t ∂F.μ, Tendsto (fun n => F.virtual (low (index n t))) atTop (𝓝 (F.virtual t)) := by
  have ha : F.μ ≪ volume := (withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous
  have hn := ha (hm.countable_not_continuousWithinAt.measure_zero (μ := volume))
  filter_upwards [F.ae_mem, measure_eq_zero_iff_ae_notMem.mp hn] with t ht hc
  have hc' : ContinuousWithinAt F.virtual (Icc 0 1) t := by
    by_contra he
    exact hc ⟨ht, he⟩
  exact hc'.tendsto.comp (low_tendsto ht)

variable [Fintype I] [DecidableEq I] (F : I → Law 0 1)

def sampled (n : ℕ) (i : I) (k : Fin (n + 1)) := (F i).virtual (low k)

def step (n : ℕ) : Rule I ℝ := lift (award (sampled F n))

theorem step_feasible (n : ℕ) : Feasible 0 1 (step F n) :=
  lift_feasible (Optimal.award_feasible _)

omit [Fintype I] [DecidableEq I] in
theorem sampled_monotone (hreg : ∀ i, MonotoneOn (F i).virtual (Icc 0 1))
    (n : ℕ) (i : I) : Monotone (sampled F n i) :=
  fun k j h => hreg i (low_mem k) (low_mem j) ((low_strict n).monotone h)

theorem upper_profile {x : Rule I ℝ} (hx : Feasible 0 1 x) {r : I → ℝ} (hr : InBox 0 1 r) :
    ∑ i, (F i).virtual (r i) * x r i ≤
      ∑ i, (F i).virtual (r i) * auction F r i := by
  have he : (fun i => extend 0 1 (fun j => (F j).virtual) i (r i)) =
      fun i => (F i).virtual (r i) := funext fun i => extend_eq _ i (hr i)
  unfold auction award
  rw [he]
  exact Optimal.share_best _ (x r) (hx.2 r hr).1 (hx.2 r hr).2

theorem lower_profile (hreg : ∀ i, MonotoneOn (F i).virtual (Icc 0 1))
    (n : ℕ) {r : I → ℝ} (hr : InBox 0 1 r) :
    ∑ i, (F i).virtual (low (index n (r i))) * auction F r i ≤
      ∑ i, (F i).virtual (r i) * step F n r i := by
  have hx : Optimal.Feasible (auction F) := Optimal.award_feasible _
  calc
    _ ≤ ∑ i, (F i).virtual (low (index n (r i))) * step F n r i :=
      Optimal.share_best (fun i => (F i).virtual (low (index n (r i))))
        (auction F r) (hx.1 r) (hx.2 r)
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hreg i (low_mem _) (hr i) (contains n (hr i)).1)
        (((step_feasible F n).2 r hr).1 i)

/-- For independent unit-interval bids with densities positive almost everywhere and nondecreasing virtual values, awarding by the highest nonnegative lower-endpoint score gives step allocations whose expected virtual surplus converges to the continuous optimum, even with score jumps and ties. -/
theorem step_surplus_tendsto (hf : ∀ i, (F i).Positive)
    (hreg : ∀ i, MonotoneOn (F i).virtual (Icc 0 1)) :
    Tendsto (fun n => surplus F (step F n)) atTop (𝓝 (surplus F (auction F))) := by
  let B := ∑ i, max |(F i).virtual 0| |(F i).virtual 1|
  unfold surplus
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (surplus_integrable F hf (step_feasible F n)).aestronglyMeasurable)
    (integrable_const _)
  · intro n
    filter_upwards [ae_box F] with r hr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ((step_feasible F n).norm_le hr i)).trans ?_
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs
      (hreg i (left_mem_Icc.mpr zero_le_one) (hr i) (hr i).1)
      (hreg i (hr i) (right_mem_Icc.mpr zero_le_one) (hr i).2)
  have he : ∀ᵐ r ∂joint F, ∀ i, Tendsto (fun n => (F i).virtual (low (index n (r i))))
      atTop (𝓝 ((F i).virtual (r i))) :=
    ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := fun j => (F j).μ)
      (i := i)).eventually (score_tendsto _ (hreg i))
  filter_upwards [ae_box F, he] with r hr he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_finsetSum _ fun i _ => (he i).mul_const (auction F r i)) tendsto_const_nhds
    (fun n => lower_profile F hreg n hr) (fun n => upper_profile F (step_feasible F n) hr)

end
end Vohra.Continuous.Grid
