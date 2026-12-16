module

public import Vohra.Continuous.Approximation

@[expose] public section

/-! Section 6.2.7, p. 134.  Compare genuine finite optimal revenues, with
ironing if necessary, to the continuous optimum. -/

namespace Vohra.Continuous.Grid
open MeasureTheory Set Filter
open Vohra.Optimal (Rule award)
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (F : I → Law 0 1)
    (hf : ∀ i, (F i).Positive)

def Optimum (n : ℕ) (R : ℝ) : Prop :=
  ∃ x p, Optimal.OptimalAuction (prior F hf n) (fun _ => high) x p ∧
    (prior F hf n).expected p = R

private theorem finite_auction (n : ℕ) :
    ∃ x : Rule I (Fin (n + 1)), Optimal.MonotoneRule x ∧
      Optimal.OptimalAuction (prior F hf n) (fun _ => high) x
        (Optimal.charges (fun _ => high) x) := by
  obtain ⟨w,hw,hopt⟩ := Optimal.myerson (prior F hf n) (v := fun _ => high)
    (fun _ => high_strict n)
  exact ⟨award w, Optimal.award_monotone fun i => (hw i).mono, hopt⟩

/-- Independent densities positive almost everywhere on the unit interval give a sequence of monotone optimal grid auctions with normalized right-endpoint payments. -/
theorem normalized_optima_exist :
    ∃ x : ∀ n, Rule I (Fin (n + 1)), (∀ n, Optimal.MonotoneRule (x n)) ∧
      ∀ n, Optimal.OptimalAuction (prior F hf n) (fun _ => high) (x n)
        (Optimal.charges (fun _ => high) (x n)) := by
  choose x hm ho using finite_auction F hf
  exact ⟨x, hm, ho⟩

/-- For independent unit-interval densities positive almost everywhere, a finite optimal revenue exists at every grid resolution. -/
theorem optima_exist : ∃ R : ℕ → ℝ, ∀ n, Optimum F hf n (R n) := by
  obtain ⟨x,_,ho⟩ := normalized_optima_exist F hf
  exact ⟨fun n => (prior F hf n).expected (Optimal.charges (fun _ => high) (x n)),
    fun n => ⟨_, _, ho n, rfl⟩⟩

/-- For independent unit-interval densities positive almost everywhere with nondecreasing virtual values, finite optimal revenue using equal-cell right endpoints and exact masses lies between the lower-score step surplus and continuous optimal revenue plus one cell width. -/
theorem revenue_bounds (hreg : ∀ i, MonotoneOn (F i).virtual (Icc 0 1))
    {n : ℕ} {R : ℝ} (hR : Optimum F hf n R) :
    surplus F (step F n) ≤ R ∧ R ≤ surplus F (auction F) + mesh n := by
  obtain ⟨y,z,⟨hy,_,_,hybic,hyir,hybest⟩,rfl⟩ := hR
  constructor
  · have hm := Optimal.award_monotone (sampled_monotone F hreg n)
    have hx := Optimal.award_feasible (sampled F n)
    have hv : ∀ _i : I, StrictMono (@high n) := fun _ => high_strict n
    have hd := Optimal.charges_dominant (v := fun _ => high) hv hm
    have hr := Optimal.charges_IR (v := fun _ => high) hv hx
    refine le_trans ?_ (hybest _ _ hx (hd.bic _) (hr.interim _))
    rw [grid_revenue F hf hx hm]
    exact le_add_of_nonneg_right (mul_nonneg (mesh_pos n).le (expected_quantity _ hx).1)
  obtain ⟨x,hm,hx,_,_,_,_,hxbest⟩ := finite_auction F hf n
  refine (hxbest _ _ hy hybic hyir).trans ?_
  rw [grid_revenue F hf hx hm]
  apply add_le_add _ (mul_le_of_le_one_right (mesh_pos n).le (expected_quantity _ hx).2)
  have hc := (myerson_regular F hf hreg).1
  apply integral_mono_ae (surplus_integrable F hf (lift_feasible hx)) (surplus_integrable F hf hc)
  exact (ae_box F).mono fun _ hr => upper_profile F (lift_feasible hx) hr

/-- For finitely many bidders earning private value times winning chance minus payment, with
independent values having densities positive almost everywhere and nondecreasing virtual values
on [0,1], optimal revenues on shrinking equal grids with exact cell probabilities and
right-endpoint values converge to Myerson’s continuous revenue for Bayesian truthful sales of at
most one item with nonnegative interim payoffs, measurable allocations and payments integrable
jointly and at each own report. -/
theorem optimal_revenue_tendsto (hreg : ∀ i, MonotoneOn (F i).virtual (Icc 0 1))
    {R : ℕ → ℝ} (hR : ∀ n, Optimum F hf n (R n)) :
    Tendsto R atTop (𝓝 (expected F (charges 0 (auction F)))) := by
  obtain ⟨hx,_,hd,_⟩ := myerson_regular F hf hreg
  rw [charges_revenue F hf hx hd]
  have hi : Tendsto (fun n => surplus F (auction F) + mesh n) atTop
      (𝓝 (surplus F (auction F))) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := surplus F (auction F))).add mesh_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (step_surplus_tendsto F hf hreg) hi
    (fun n => (revenue_bounds F hf hreg (hR n)).1) (fun n => (revenue_bounds F hf hreg (hR n)).2)

end
end Vohra.Continuous.Grid
