module

public import Vohra.Continuous.Stability
public import Vohra.Continuous.Conditional

@[expose] public section

/-! Section 6.2.7.  The survival term in the envelope also controls
errors in normalized payments when allocations are close in mean. -/

namespace Vohra.Continuous
open MeasureTheory Set Function Filter IC
open Vohra.Optimal (Rule offers)
open scoped Topology
noncomputable section

namespace Law

/-- Under any normalized density on a compact type interval, every truthful linear private-value menu has integrable payments. -/
theorem truthful_integrable {a b : ℝ} (F : Law a b) {q p : ℝ → ℝ}
    (h : HonestOn (Icc a b) q p) : Integrable p F.μ := by
  obtain ⟨hm,hp⟩ := (payment_formula ordConnected_Icc (left_mem_Icc.mpr F.le)).mp h
  have hq := mul_mono_integrable F.le F.integrable hm
  have hr := F.integrable.mul_continuousOn
    ((integrable_mono F.le hm).absolutelyContinuousOnInterval_intervalIntegral
      (c := a) (by simp)).continuousOn
  rw [F.integrable_iff]
  apply (((hq.continuousOn_mul continuousOn_id).sub hr).sub
    (F.integrable.mul_const (a * q a - p a))).congr
  intro t ht
  have ht' := uIoc_subset_uIcc ht
  rw [uIcc_of_le F.le] at ht'
  dsimp
  rw [hp t ht']
  ring

variable (F : Law 0 1)

/-- For a unit-interval density positive almost everywhere with nondecreasing virtual value, the mean absolute difference between normalized truthful payments is at most the mean absolute quantity difference multiplied by (2 − the lowest type's virtual value). -/
theorem envelope_distance_le (hf : F.Positive) (hreg : MonotoneOn F.virtual (Icc 0 1))
    {q y : ℝ → ℝ} (hq : MonotoneOn q (Icc 0 1)) (hy : MonotoneOn y (Icc 0 1)) :
    (∫ t, |envelope q 0 0 t - envelope y 0 0 t| ∂F.μ) ≤
      (2 - F.virtual 0) * ∫ t, |q t - y t| ∂F.μ := by
  let D := fun x => |q x - y x|
  have iq := integrable_mono F.le hq
  have iy := integrable_mono F.le hy
  have hi : IntervalIntegrable D volume 0 1 := (iq.sub iy).abs
  have hd : Integrable D F.μ :=
    (((F.integrable_iff q).mpr (mul_mono_integrable F.le F.integrable hq)).sub
     ((F.integrable_iff y).mpr (mul_mono_integrable F.le F.integrable hy))).abs
  have hr : Integrable (fun t => ∫ x in (0 : ℝ)..t, D x) F.μ := by
    rw [F.integrable_iff]
    exact F.integrable.mul_continuousOn
      (hi.absolutelyContinuousOnInterval_intervalIntegral (by simp)).continuousOn
  have hpt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      |envelope q 0 0 t - envelope y 0 0 t| ≤ D t + ∫ x in (0 : ℝ)..t, D x := by
    have sub : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl ht.2
    have he : envelope q 0 0 t - envelope y 0 0 t =
        t * (q t - y t) - ∫ x in (0 : ℝ)..t, q x - y x := by
      rw [intervalIntegral.integral_sub (iq.mono_set sub) (iy.mono_set sub)]
      unfold envelope
      ring
    rw [he, sub_eq_add_neg (t * _)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    rw [abs_neg]
    exact intervalIntegral.abs_integral_le_integral_abs ht.1
  have hrent : (∫ t, (∫ x in (0 : ℝ)..t, D x) ∂F.μ) ≤
      (1 - F.virtual 0) * ∫ t, D t ∂F.μ := by
    rw [F.integral_eq, F.rent_integral hi, F.integral_eq,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_ae_restrict F.le (hi.continuousOn_mul F.tail_continuous)
      (((F.integrable_iff _).mp hd).const_mul _)
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hf] with t hp ht
    have he : 1 - F.cdf t = (t - F.virtual t) * F.pdf t := by
      unfold virtual
      rw [sub_sub_cancel, div_mul_cancel₀ _ (hp ht).ne']
    change (1 - F.cdf t) * D t ≤ (1 - F.virtual 0) * (F.pdf t * D t)
    rw [he, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub ht.2 (hreg (left_mem_Icc.mpr F.le) ht ht.1))
      (mul_nonneg (hp ht).le (abs_nonneg _))
  have hp {z : ℝ → ℝ} (hz : MonotoneOn z (Icc 0 1)) := F.truthful_integrable
    (envelope_honest ordConnected_Icc (left_mem_Icc.mpr F.le) hz 0)
  refine (integral_mono_ae ((hp hq).sub (hp hy)).abs (hd.add hr)
    (F.ae_mem.mono fun _ ht => hpt ht)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hd hr]
  change _ ≤ (2 - F.virtual 0) * ∫ t, D t ∂F.μ
  linarith

end Law

variable {I : Type} [Fintype I] [DecidableEq I] (F : I → Law 0 1)

/-- For independent unit-interval types, a bidder with positive density almost everywhere and nondecreasing virtual value has the same mean error bound for normalized payments under any two feasible dominant-strategy auctions. -/
theorem charges_distance_le {x y : Rule I ℝ} (hx : Feasible 0 1 x) (hy : Feasible 0 1 y)
    (hd : Dominant 0 1 x (charges 0 x)) (he : Dominant 0 1 y (charges 0 y))
    (i : I) (hf : (F i).Positive) (hreg : MonotoneOn (F i).virtual (Icc 0 1)) :
    (∫ r, |charges 0 x r i - charges 0 y r i| ∂joint F) ≤
      (2 - (F i).virtual 0) * ∫ r, |x r i - y r i| ∂joint F := by
  have hi := (((charges_integrable F hx).1 i).sub ((charges_integrable F hy).1 i)).abs
  have hj := ((hx.integrable F i).sub (hy.integrable F i)).abs
  have avg (g : (I → ℝ) → ℝ) (hg : Integrable g (joint F)) :
      Integrable (fun r => ∫ t, g (update r i t) ∂(F i).μ) (joint F) ∧
      (∫ r, g r ∂joint F) = ∫ r, ∫ t, g (update r i t) ∂(F i).μ ∂joint F :=
    (Signal.independent F).average i _ hg
  obtain ⟨ip,ep⟩ := avg (fun r => |charges 0 x r i - charges 0 y r i|) hi
  obtain ⟨iq,eq⟩ := avg (fun r => |x r i - y r i|) hj
  rw [ep, eq, ← integral_const_mul]
  apply integral_mono_ae ip (iq.const_mul _)
  filter_upwards [ae_box F] with r hr
  change (∫ t, |offers (charges 0 x) i r t - offers (charges 0 y) i r t| ∂(F i).μ) ≤ _
  rw [offers_charges, offers_charges]
  exact (F i).envelope_distance_le hf hreg (hd i r hr).monotone (he i r hr).monotone

namespace Grid

/-- For finitely many bidders earning private value times winning chance minus payment, with
independent values having densities positive almost everywhere and strictly increasing virtual
values on [0,1], each bidder’s normalized right-endpoint charges converge in mean absolute error
to Myerson’s envelope charges on shrinking equal grids with exact cell probabilities when the
one-item auctions maximize revenue under Bayesian truthfulness and nonnegative interim payoffs
and winning chances never decrease with own report. -/
theorem optimal_payments_tendsto (hf : ∀ i, (F i).Positive)
    (hreg : ∀ i, StrictMonoOn (F i).virtual (Icc 0 1))
    {x : ∀ n, Rule I (Fin (n + 1))} (hm : ∀ n, Optimal.MonotoneRule (x n))
    (ho : ∀ n, Optimal.OptimalAuction (prior F hf n) (fun _ => high) (x n)
      (Optimal.charges (fun _ => high) (x n))) (i : I) :
    Tendsto (fun n => ∫ r, |lift (Optimal.charges (fun _ => high) (x n)) r i -
      charges 0 (auction F) r i| ∂joint F) atTop (𝓝 0) := by
  obtain ⟨ha,hp,hd,_⟩ := myerson_regular F hf (fun j => (hreg j).monotoneOn)
  have he := (optimal_allocations_tendsto F hf hreg hm ho i).1
  have hl := mesh_tendsto.add (he.const_mul (2 - (F i).virtual 0))
  rw [mul_zero, add_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun n => integral_nonneg fun _ => abs_nonneg _) ?_
  intro n
  have hx := lift_feasible (ho n).1
  have hi : Integrable (fun r => |charges 0 (lift (x n)) r i - charges 0 (auction F) r i|)
      (joint F) := (((charges_integrable F hx).1 i).sub (hp.1 i)).abs
  refine le_trans ?_ (add_le_add le_rfl (charges_distance_le F hx ha (lift_dominant (hm n))
    hd i (hf i) (hreg i).monotoneOn))
  have hc : (∫ _ : I → ℝ, mesh n ∂joint F) = mesh n := by simp
  rw [← hc, ← integral_add (integrable_const _) hi]
  apply integral_mono_ae (((lift_integrable F _).1 i).sub (hp.1 i)).abs
    ((integrable_const _).add hi)
  filter_upwards [ae_box F] with r hr
  have hs : lift (Optimal.charges (fun _ => high) (x n)) r i =
      mesh n * lift (x n) r i + charges 0 (lift (x n)) r i := by
    rw [← lift_price_eq (hm n) hr]
    simp only [lift, Optimal.charges, shift_price, offers, update_eq_self, add_comm]
  change |lift (Optimal.charges (fun _ => high) (x n)) r i - charges 0 (auction F) r i| ≤ _
  rw [hs, add_sub_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul, abs_of_pos (mesh_pos n), ← Real.norm_eq_abs]
  exact mul_le_of_le_one_right (mesh_pos n).le (hx.norm_le hr i)

/-- For finitely many bidders earning private value times winning chance minus payment, with
independent values having densities positive almost everywhere and strictly increasing virtual
values on [0,1], each bidder’s normalized right-endpoint charges averaged over rivals converge
in mean absolute error to Myerson’s interim charges on shrinking equal grids with exact cell
probabilities when the one-item auctions maximize revenue under Bayesian truthfulness and
nonnegative interim payoffs and winning chances never decrease with own report. -/
theorem optimal_interim_payments_tendsto (hf : ∀ i, (F i).Positive)
    (hreg : ∀ i, StrictMonoOn (F i).virtual (Icc 0 1))
    {x : ∀ n, Rule I (Fin (n + 1))} (hm : ∀ n, Optimal.MonotoneRule (x n))
    (ho : ∀ n, Optimal.OptimalAuction (prior F hf n) (fun _ => high) (x n)
      (Optimal.charges (fun _ => high) (x n))) (i : I) :
    Tendsto (fun n => ∫ t, |(prior F hf n).interim (Optimal.charges (fun _ => high) (x n))
      i (index n t) - interim F (charges 0 (auction F)) i t| ∂(F i).μ) atTop (𝓝 0) := by
  have hp := (myerson_regular F hf (fun j => (hreg j).monotoneOn)).2.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (optimal_payments_tendsto F hf hreg hm ho i)
    (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro n
  simp_rw [← lift_interim]
  exact interim_contraction F (lift_integrable F _) hp i

end Grid
end
end Vohra.Continuous
