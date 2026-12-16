module

public import Vohra.GridScores.Surplus

@[expose] public section

/-! Section 6.2.7, p. 134.  Almost-sure convergence of grid allocations
gives convergence of the integrals in their envelopes.  This argument uses
positivity of the density to transfer null sets to Lebesgue measure. -/

namespace Vohra.Continuous.Grid
open MeasureTheory Set Function Filter
open Vohra.Optimal (Rule award offers)
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (F : I → Law 0 1)
  {x : ∀ n : ℕ, Rule I (Fin (n + 1))} {y : Rule I ℝ}

omit [Fintype I] in
private theorem high_price_eq {n : ℕ} {a : Rule I (Fin (n + 1))}
    (hm : Optimal.MonotoneRule a) {r : I → ℝ} (hr : InBox 0 1 r) (i : I) :
    lift (Optimal.charges (fun _ => high) a) r i =
      charges 0 (lift a) r i + mesh n * lift a r i := by
  rw [← lift_price_eq hm hr]
  simp only [lift, Optimal.charges, shift_price, offers, update_eq_self]

/-- With independent unit-interval densities and a bidder's density positive almost everywhere, almost-sure convergence of that bidder's feasible monotone grid allocations implies almost-sure convergence of normalized right-endpoint payments to the limiting envelope charge. -/
theorem grid_payment_ae_of_allocation (i : I) (hf : (F i).Positive)
    (hx : ∀ n, Optimal.Feasible (x n)) (hm : ∀ n, Optimal.MonotoneRule (x n))
    (hl : ∀ᵐ r ∂joint F, Tendsto (fun n => lift (x n) r i) atTop (𝓝 (y r i))) :
    ∀ᵐ r ∂joint F, Tendsto (fun n => lift (Optimal.charges (fun _ => high) (x n)) r i)
      atTop (𝓝 (charges 0 y r i)) := by
  have ha : volume.restrict (Ioc (0 : ℝ) 1) ≪ (F i).μ := by
    refine withDensity_absolutelyContinuous'
      (F i).integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hf] with t ht ht'
    exact (ENNReal.ofReal_pos.mpr (ht (Ioc_subset_Icc_self ht'))).ne'
  have hu := (replace_preserving F i).comp Measure.measurePreserving_swap
  have he : ∀ᵐ r ∂joint F, ∀ᵐ t ∂(F i).μ,
      Tendsto (fun n => offers (lift (x n)) i r t) atTop (𝓝 (offers y i r t)) :=
    Measure.ae_ae_of_ae_prod (hu.quasiMeasurePreserving.ae hl)
  filter_upwards [ae_box F, hl, he] with r hr h₁ h₂
  have ht := hr i
  have hm' : Measurable fun t : ℝ => update r i t :=
    (measurable_replace i).comp (measurable_id.prodMk measurable_const)
  have he' : volume.restrict (Ioc 0 (r i)) ≪ (F i).μ :=
    (Measure.restrict_mono_set _ (Ioc_subset_Ioc le_rfl ht.2)).absolutelyContinuous.trans ha
  have hi : Tendsto (fun n => ∫ t in (0 : ℝ)..r i, offers (lift (x n)) i r t) atTop
      (𝓝 (∫ t in (0 : ℝ)..r i, offers y i r t)) := by
    simp only [intervalIntegral.integral_of_le ht.1]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((lift_measurable (x n) i).comp hm').aestronglyMeasurable)
      (integrable_const _) ?_ (h₂.filter_mono he'.ae_le)
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact (lift_feasible (hx n)).norm_le (hr.update i ⟨h.1.le, h.2.trans ht.2⟩) i
  have hc : Tendsto (fun n => charges 0 (lift (x n)) r i) atTop (𝓝 (charges 0 y r i)) := by
    simp only [charges, IC.envelope, offers, update_eq_self, sub_zero]
    exact (h₁.const_mul (r i)).sub hi
  have hp := hc.add (mesh_tendsto.mul h₁)
  rw [zero_mul, add_zero] at hp
  exact hp.congr fun n => (high_price_eq (hm n) hr i).symm

/-- For finitely many independent bids with densities positive almost everywhere on [0,1] and
nondecreasing scores, sharing one item equally at the highest nonnegative score sampled at the
left endpoints of shrinking equal cells makes each bidder’s normalized right-endpoint payment
converge almost surely to the continuous envelope payment. -/
theorem sampled_payments_tendsto (hf : ∀ i, (F i).Positive)
    (w : I → ℝ → ℝ) (hw : ∀ i, Monotone (w i)) (i : I) :
    ∀ᵐ r ∂joint F, Tendsto (fun n => lift (Optimal.charges (fun _ => high)
      (award (fun j (k : Fin (n + 1)) => w j (low k)))) r i) atTop
      (𝓝 (charges 0 (award w) r i)) := by
  refine grid_payment_ae_of_allocation F i (hf i) (fun _ => Optimal.award_feasible _)
    (fun n => Optimal.award_monotone fun j => (hw j).comp (low_strict n).monotone) ?_
  filter_upwards [sampled_award_eventually F w hw] with r hr
  exact tendsto_const_nhds.congr' (hr.mono fun _ h => congrFun h.symm i)

/-- For independent unit-interval densities positive almost everywhere, a uniformly bounded sequence of bidder-specific grid outcomes converging almost surely after lifting also converges in interim expectations at almost every own type. -/
theorem grid_interim_ae_of_lift (hf : ∀ i, (F i).Positive) (i : I) (B : ℝ)
    (hb : ∀ n r, InBox 0 1 r → ‖lift (x n) r i‖ ≤ B)
    (hl : ∀ᵐ r ∂joint F, Tendsto (fun n => lift (x n) r i) atTop (𝓝 (y r i))) :
    ∀ᵐ t ∂(F i).μ, Tendsto (fun n => (prior F hf n).interim (x n) i (index n t))
      atTop (𝓝 (interim F y i t)) := by
  have he := Measure.ae_ae_of_ae_prod ((replace_preserving F i).quasiMeasurePreserving.ae hl)
  filter_upwards [(F i).ae_mem, he] with t ht ht'
  simp only [← lift_interim F hf, interim]
  refine tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => ((lift_measurable (x n) i).comp (measurable_offer i t)).aestronglyMeasurable)
    (integrable_const _) ?_ ht'
  intro n
  exact (ae_box F).mono fun _ hr => hb n _ (hr.update i ht)

/-- For finitely many independent bids with densities positive almost everywhere on [0,1] and
nondecreasing scores, sharing one item equally at the highest nonnegative score sampled at left
endpoints on shrinking equal grids with exact cell probabilities makes each bidder’s winning
chance and normalized right-endpoint payment, averaged over rivals, converge to their continuous
counterparts at almost every own type. -/
theorem sampled_interim_tendsto (hf : ∀ i, (F i).Positive)
    (w : I → ℝ → ℝ) (hw : ∀ i, Monotone (w i)) (i : I) :
    ∀ᵐ t ∂(F i).μ,
      Tendsto (fun n => (prior F hf n).interim
        (award (fun j (k : Fin (n + 1)) => w j (low k))) i (index n t))
          atTop (𝓝 (interim F (award w) i t)) ∧
      Tendsto (fun n => (prior F hf n).interim (Optimal.charges (fun _ => high)
        (award (fun j (k : Fin (n + 1)) => w j (low k)))) i (index n t))
          atTop (𝓝 (interim F (charges 0 (award w)) i t)) := by
  let a (n : ℕ) := award (fun j (k : Fin (n + 1)) => w j (low k))
  have ha (n : ℕ) : Feasible 0 1 (lift (a n)) := lift_feasible (Optimal.award_feasible _)
  have hm (n : ℕ) : Optimal.MonotoneRule (a n) :=
    Optimal.award_monotone fun j => (hw j).comp (low_strict n).monotone
  apply Eventually.and
  · refine grid_interim_ae_of_lift F hf i 1 (fun n _ hr => (ha n).norm_le hr i) ?_
    filter_upwards [sampled_award_eventually F w hw] with r hr
    exact tendsto_const_nhds.congr' (hr.mono fun _ h => congrFun h.symm i)
  refine grid_interim_ae_of_lift F hf i 3 ?_ (sampled_payments_tendsto F hf w hw i)
  intro n r hr
  rw [high_price_eq (hm n) hr i]
  refine (norm_add_le _ _).trans ((add_le_add (charges_bound (ha n) hr i)
    (show ‖mesh n * lift (a n) r i‖ ≤ 1 from ?_)).trans (by norm_num))
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (mesh_pos n)]
  refine (mul_le_of_le_one_right (mesh_pos n).le ((ha n).norm_le hr i)).trans ?_
  exact (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))

end
end Vohra.Continuous.Grid
