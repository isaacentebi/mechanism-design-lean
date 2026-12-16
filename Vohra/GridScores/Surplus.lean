module

public import Vohra.GridScores.Order

@[expose] public section

/-! Section 6.2.7, p. 134.  Sampling arbitrary monotone scores recovers the
same winners almost surely.  The virtual values used to evaluate a rule may
themselves fail monotonicity and need not be bounded below. -/

namespace Vohra.Continuous.Grid
open MeasureTheory Set Filter
open Vohra.Optimal (Rule award winners share)
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (F : I → Law 0 1)

/-- For finitely many independent bids with densities on [0,1] and nondecreasing scores, sharing
one item equally at the highest nonnegative score sampled at the left endpoints of shrinking
equal cells eventually gives exactly the same allocation as scoring the bids themselves at
almost every profile, including ties at zero. -/
theorem sampled_award_eventually (w : I → ℝ → ℝ) (hw : ∀ i, Monotone (w i)) :
    ∀ᵐ r ∂joint F, ∀ᶠ n in atTop,
      lift (award (fun i (k : Fin (n + 1)) => w i (low k))) r = award w r := by
  filter_upwards [sampled_order F w hw] with r hr
  filter_upwards [hr] with n hn
  have he : winners (fun i => w i (low (index n (r i)))) =
      winners (fun i => w i (r i)) := by
    ext i
    simp only [Optimal.mem_winners, (hn.1 i).1, hn.2]
  change share (fun i => w i (low (index n (r i)))) = share (fun i => w i (r i))
  unfold share
  rw [he]

/-- For finitely many independent bids with densities positive almost everywhere on [0,1] and
nondecreasing scores, the expected virtual surplus from sharing one item equally at the highest
nonnegative score sampled at the left endpoints of shrinking equal cells converges to that from
scoring the bids themselves. -/
theorem sampled_surplus_tendsto (hf : ∀ i, (F i).Positive)
    (w : I → ℝ → ℝ) (hw : ∀ i, Monotone (w i)) :
    Tendsto (fun n => surplus F (lift (award (fun i (k : Fin (n + 1)) => w i (low k)))))
      atTop (𝓝 (surplus F (award w))) := by
  let B (r : I → ℝ) := ∑ i, ‖(F i).virtual (r i)‖
  have hi : Integrable B (joint F) := by
    refine integrable_finsetSum _ fun i _ => ?_
    exact ((measurePreserving_eval (fun j => (F j).μ) i).integrable_comp_of_integrable
      ((F i).virtual_integrable (hf i))).norm
  have hx (n : ℕ) : Feasible 0 1 (lift (award (fun i (k : Fin (n + 1)) => w i (low k)))) :=
    lift_feasible (Optimal.award_feasible _)
  unfold surplus
  apply tendsto_integral_of_dominated_convergence B
    (fun n => (surplus_integrable F hf (hx n)).aestronglyMeasurable) hi
  · intro n
    filter_upwards [ae_box F] with r hr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hx n).norm_le hr i)
  filter_upwards [sampled_award_eventually F w hw] with r hr
  apply tendsto_const_nhds.congr'
  filter_upwards [hr] with n hn
  rw [hn]

/-- For finitely many independent bids with densities positive almost everywhere on [0,1] and
nondecreasing scores, sharing one item equally at the highest nonnegative score sampled at left
endpoints on shrinking equal grids with exact cell probabilities gives expected revenue from
normalized right-endpoint charges converging to the continuous auction’s envelope revenue. -/
theorem sampled_revenue_tendsto (hf : ∀ i, (F i).Positive)
    (w : I → ℝ → ℝ) (hw : ∀ i, Monotone (w i)) :
    Tendsto (fun n => (prior F hf n).expected (Optimal.charges (fun _ => high)
      (award (fun i (k : Fin (n + 1)) => w i (low k))))) atTop
      (𝓝 (expected F (charges 0 (award w)))) := by
  have hx : Feasible 0 1 (award w) := share_feasible (s := fun r i => w i (r i))
    (fun i => (hw i).measurable.comp (measurable_pi_apply i))
  have hd : Dominant 0 1 (award w) (charges 0 (award w)) :=
    charges_dominant fun i r _ => (Optimal.award_monotone hw i r).monotoneOn _
  rw [charges_revenue F hf hx hd]
  let x (n : ℕ) := award (fun i (k : Fin (n + 1)) => w i (low k))
  have hy (n : ℕ) : Optimal.Feasible (x n) := Optimal.award_feasible _
  have hm (n : ℕ) : Optimal.MonotoneRule (x n) :=
    Optimal.award_monotone fun i => (hw i).comp (low_strict n).monotone
  have he : Tendsto (fun n => mesh n * (prior F hf n).expected (x n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds mesh_tendsto
      (fun n => mul_nonneg (mesh_pos n).le (expected_quantity _ (hy n)).1)
      (fun n => mul_le_of_le_one_right (mesh_pos n).le (expected_quantity _ (hy n)).2)
  have hl := (sampled_surplus_tendsto F hf w hw).add he
  rw [add_zero] at hl
  exact hl.congr fun n => (grid_revenue F hf (hy n) (hm n)).symm

end
end Vohra.Continuous.Grid
