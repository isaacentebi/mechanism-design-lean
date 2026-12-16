module

public import Vohra.CapacityMore.Revenue

@[expose] public section

/-! The continuous tariff is computed holding the other reports fixed.
Measurability and integrability hold at every admissible report. -/

namespace Vohra.Capacity.Interval
open MeasureTheory Set Function
open Optimal (Rule offers)
noncomputable section

variable {a b C Q : ℝ} {I : Type} [DecidableEq I] {x : Rule I Report}

def charges (a : ℝ) (x : Rule I Report) : Rule I Report :=
  fun r i => tariff a (offers x i r) (r i)

theorem offers_charges (a : ℝ) (x : Rule I Report) (i : I) (r : I → Report) :
    offers (charges a x) i r = tariff a (offers x i r) := by
  funext t
  change tariff a (offers x i (update r i t)) (update r i t i) = _
  rw [Optimal.offers_update, update_self]

theorem charges_dominant (hm : ∀ i r, InBox a b C r →
    MonotoneOn (offers x i r) (domain a b C)) :
    Dominant a b C x (charges a x) := by
  intro i r hr
  rw [offers_charges]
  exact tariff_honest (hm i r hr)

variable [Fintype I]

theorem charges_voluntary (hx : Feasible a b C Q x) :
    ExPostIR a b C x (charges a x) := by
  intro i r hr
  rw [offers_charges]
  exact tariff_voluntary fun _ ht => ((hx.2 _ (hr.update i ht)).1 i).1

theorem charges_measurable (hx : Feasible a b C Q x) (i : I) :
    Measurable fun r => charges a x r i := by
  have hm : Measurable (uncurry (fun r t => offers x i r (t,(r i).2))) :=
    (hx.1 i).comp ((measurable_replace i).comp
      ((measurable_snd.prodMk (measurable_snd.comp ((measurable_pi_apply i).comp
        measurable_fst))).prodMk measurable_fst))
  have he (r : I → Report) : charges a x r i =
      (r i).1 * x r i - ∫ t in a..(r i).1, offers x i r (t,(r i).2) := by
    simp [charges,tariff,IC.envelope,offers]
  simp_rw [he]
  have hv := measurable_fst.comp (measurable_pi_apply i (X := fun _ => Report))
  exact (hv.fun_mul (hx.1 i)).fun_sub
    (Vohra.Continuous.measurable_interval measurable_const hv hm)

theorem charges_bound (hx : Feasible a b C Q x) {r : I → Report}
    (hr : InBox a b C r) (i : I) :
    ‖charges a x r i‖ ≤ max |a| |b| * C + C * (b - a) := by
  have ht := (hr i).1
  have hc := (hr i).2
  have hn := hc.1.trans hc.2
  have h1 : ‖(r i).1 * offers x i r (r i)‖ ≤ max |a| |b| * C := by
    rw [norm_mul, offers, update_eq_self, Real.norm_eq_abs]
    exact mul_le_mul (abs_le_max_abs_abs ht.1 ht.2) (hx.norm_le hr i)
      (norm_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))
  have h2 : ‖∫ t in a..(r i).1, offers x i r (t,(r i).2)‖ ≤ C * |(r i).1 - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t h
    rw [uIoc_of_le ht.1] at h
    exact hx.norm_le (hr.update i (t := (t,(r i).2)) ⟨⟨h.1.le,h.2.trans ht.2⟩,hc⟩) i
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h2
  rw [charges,tariff,IC.envelope,sub_zero]
  exact (norm_sub_le _ _).trans (add_le_add h1
    (h2.trans (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 le_rfl) hn)))

variable (F : I → Law a b C)

/-- On the compact rectangle the integral charges of any feasible measurable rule have finite expectations both before reporting and after every fixed report. -/
theorem charges_integrable (hx : Feasible a b C Q x) :
    IntegrablePayments F (charges a x) := by
  constructor
  · intro i
    exact .of_bound (charges_measurable hx i).aestronglyMeasurable _
      ((ae_box F).mono fun _ e => charges_bound hx e i)
  intro i t ht
  exact .of_bound ((charges_measurable hx i).comp (measurable_offer i t)).aestronglyMeasurable _
    ((ae_box F).mono fun _ e => charges_bound hx (e.update i ht) i)

/-- For independent pairs with positive conditional densities almost everywhere and a feasible measurable allocation implemented by the normalized ex-post charges, expected revenue attains conditional virtual surplus. -/
theorem charges_revenue (hf : ∀ i, (F i).Positive)
    (hx : Feasible a b C Q x) (hd : Dominant a b C x (charges a x)) :
    expected F (charges a x) = surplus F x := by
  have hp := charges_integrable F hx
  rw [revenue_identity F hf hx hp (hd.bic F hx hp)]
  simp [bottom,interim,offers_charges,tariff,IC.envelope,integral_const_mul]

end
end Vohra.Capacity.Interval
