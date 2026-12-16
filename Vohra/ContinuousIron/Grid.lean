module

public import Vohra.ContinuousIron.Auction
public import Vohra.GridScores.Surplus
public import Vohra.Continuous.Convergence

@[expose] public section

/-! Page 134. Even for irregular independent distributions, every
sequence of exact grid optima converges in revenue. The mechanisms
themselves need not be unique. -/

namespace Vohra.Continuous.Grid
open MeasureTheory Set Filter Vohra.ContinuousIron
open Vohra.Optimal (Rule award)
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (F : I → Law 0 1)
    (hf : ∀ i, (F i).Positive) {n : ℕ} {R : ℝ} {x p : Rule I ℝ}

/-- For finitely many bidders earning private value times winning chance minus payment, with
independent values having densities positive almost everywhere on [0,1], optimal revenue on any
equal grid with exact cell probabilities and right-endpoint values is at most one cell width
above the continuous optimum for Bayesian truthful sales of at most one item with nonnegative
interim payoffs, measurable allocations and payments integrable jointly and at each own report. -/
theorem mesh_upper (opt : OptimalAuction F x p) (hR : Optimum F hf n R) :
    R ≤ expected F p + mesh n := by
  obtain ⟨y,z,⟨hy,_,_,hybic,hyir,_⟩,rfl⟩ := hR
  obtain ⟨X,hm,ho⟩ := normalized_optima_exist F hf
  obtain ⟨hx,_,_,_,_,hxbest⟩ := ho n
  refine (hxbest _ _ hy hybic hyir).trans ?_
  rw [grid_revenue F hf hx (hm n)]
  apply add_le_add _ (mul_le_of_le_one_right (mesh_pos n).le (expected_quantity _ hx).2)
  have hc := lift_feasible hx
  have hd := lift_dominant (hm n)
  have hp := charges_integrable F hc
  rw [← charges_revenue F hf hc hd]
  exact opt.2.2.2.2.2.2 _ _ hc hp (hd.bic F hc hp) ((charges_IR hc).interim F hc hp)

/-- Any monotone score auction sampled at left endpoints gives a lower
bound on optimal revenue on the exact-mass right-endpoint grid when
its charges are computed by the finite envelope. -/
theorem grid_lower (w : I → ℝ → ℝ) (hw : ∀ i, Monotone (w i))
    (hR : Optimum F hf n R) :
    (prior F hf n).expected (Optimal.charges (fun _ => high)
      (award (fun i (k : Fin (n+1)) => w i (low k)))) ≤ R := by
  obtain ⟨_,_,⟨_,_,_,_,_,best⟩,rfl⟩ := hR
  let z := fun i (k : Fin (n+1)) => w i (low k)
  have hz := Optimal.award_feasible z
  have hm : Optimal.MonotoneRule (award z) :=
    Optimal.award_monotone fun i => (hw i).comp (low_strict n).monotone
  have hv : ∀ _i : I, StrictMono (@high n) := fun _ => high_strict n
  have hd := Optimal.charges_dominant (v := fun _ => high) hv hm
  have hr := Optimal.charges_IR (v := fun _ => high) hv hz
  exact best _ _ hz (hd.bic _) (hr.interim _)

/-- For finitely many bidders earning private value times winning chance minus payment, with
independent values having densities positive almost everywhere on [0,1], optimal revenues on
shrinking equal grids with exact cell probabilities and right-endpoint values converge to the
continuous optimum for Bayesian truthful sales of at most one item with nonnegative interim
payoffs, measurable allocations and payments integrable jointly and at each own report, even for
irregular distributions. -/
theorem optimal_revenue_tendsto_any (opt : OptimalAuction F x p)
    {R : ℕ → ℝ} (hR : ∀ n, Optimum F hf n (R n)) :
    Tendsto R atTop (𝓝 (expected F p)) := by
  obtain ⟨w, hw, ho⟩ := myerson F hf
  let W := fun i => positive ∘ w i
  have hm : ∀ i, Monotone (W i) := fun i => positive_mono.comp (hw i).score.mono
  have rev : expected F (charges 0 (award W)) = expected F p :=
    le_antisymm (opt.2.2.2.2.2.2 _ _ ho.1 ho.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2.1)
      (ho.2.2.2.2.2.2 _ _ opt.1 opt.2.1 opt.2.2.2.2.1 opt.2.2.2.2.2.1)
  have hlo := sampled_revenue_tendsto F hf W hm
  rw [rev] at hlo
  have hhi : Tendsto (fun n => expected F p + mesh n) atTop (𝓝 (expected F p)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := expected F p)).add mesh_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun n => grid_lower F hf W hm (hR n)) (fun n => mesh_upper F hf opt (hR n))

end
end Vohra.Continuous.Grid
