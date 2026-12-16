module

public import Vohra.Continuous.Interim

@[expose] public section

/-! Section 6.2.7.  The ex-post envelope is a measurable, integrable
transfer rule, including at a bidder's zero-probability reports. -/

namespace Vohra.Continuous
open MeasureTheory Set Function IC
open Vohra.Optimal (Rule offers)
noncomputable section

variable {a b : ℝ} {I : Type} [DecidableEq I] {x : Rule I ℝ}

theorem measurable_interval {α : Type} [MeasurableSpace α] {l u : α → ℝ} {g : α → ℝ → ℝ}
    (hl : Measurable l) (hu : Measurable u) (hg : Measurable (uncurry g)) :
    Measurable fun r => ∫ t in l r..u r, g r t := by
  have trunc {s t : α → ℝ} (hs : Measurable s) (ht : Measurable t) :
      Measurable fun r => ∫ y in Ioc (s r) (t r), g r y := by
    let h := fun r y => (Ioc (s r) (t r)).indicator (g r) y
    have hm : Measurable (uncurry h) := by
      have hset : MeasurableSet {z : α × ℝ | s z.1 < z.2 ∧ z.2 ≤ t z.1} := by
        rw [ofPred_and]
        exact (measurableSet_lt (hs.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd (ht.comp measurable_fst))
      exact hg.indicator hset
    simpa only [h, integral_indicator measurableSet_Ioc] using
      (hm.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  exact (trunc hl hu).fun_sub (trunc hu hl)

def charges (a : ℝ) (x : Rule I ℝ) : Rule I ℝ :=
  fun r i => envelope (offers x i r) a 0 (r i)

theorem offers_charges (a : ℝ) (x : Rule I ℝ) (i : I) (r : I → ℝ) :
    offers (charges a x) i r = envelope (offers x i r) a 0 := by
  funext t
  change envelope (offers x i (update r i t)) a 0 (update r i t i) = _
  rw [Optimal.offers_update, update_self]

/-- For linear private values on a nonempty compact interval, the ex-post envelope makes honesty dominant whenever each bidder's allocation is nondecreasing in its own report at every fixed profile of other reports. -/
theorem charges_dominant
    (hx : ∀ i r, InBox a b r → MonotoneOn (offers x i r) (Icc a b)) :
    Dominant a b x (charges a x) := by
  intro i r hr
  rw [offers_charges]
  have hab := (hr i).1.trans (hr i).2
  exact envelope_honest ordConnected_Icc (left_mem_Icc.mpr hab) (hx i r hr) 0

variable [Fintype I]

theorem charges_IR (hx : Feasible a b x) : ExPostIR a b x (charges a x) := by
  intro i r hr t ht
  rw [offers_charges, envelope, sub_zero, sub_sub_cancel]
  exact intervalIntegral.integral_nonneg ht.1 fun y hy =>
    (hx.2 _ (hr.update i ⟨hy.1, hy.2.trans ht.2⟩)).1 i

/-- Measurable feasible allocations of a single object give measurable ex-post envelope payments. -/
theorem charges_measurable (hx : Feasible a b x) (i : I) :
    Measurable fun r => charges a x r i := by
  have hm : Measurable (uncurry (offers x i)) :=
    (hx.1 i).comp ((measurable_replace i).comp measurable_swap)
  have he (r : I → ℝ) :
      charges a x r i = r i * x r i - ∫ t in a..r i, offers x i r t := by
    simp [charges, envelope, offers]
  simp_rw [he]
  exact ((measurable_pi_apply i).fun_mul (hx.1 i)).fun_sub
    (measurable_interval measurable_const (measurable_pi_apply i) hm)

theorem charges_bound (hx : Feasible a b x) {r : I → ℝ} (hr : InBox a b r) (i : I) :
    ‖charges a x r i‖ ≤ max |a| |b| + (b - a) := by
  have ht := hr i
  have h1 : ‖r i * offers x i r (r i)‖ ≤ max |a| |b| := by
    rw [norm_mul, offers, update_eq_self]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hx.norm_le hr i)).trans ?_
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs ht.1 ht.2
  have h2 : ‖∫ t in a..r i, offers x i r t‖ ≤ 1 * |r i - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht'
    rw [uIoc_of_le ht.1] at ht'
    exact hx.norm_le (hr.update i ⟨ht'.1.le, ht'.2.trans ht.2⟩) i
  rw [one_mul, abs_of_nonneg (sub_nonneg.mpr ht.1)] at h2
  rw [charges, envelope, sub_zero]
  exact (norm_sub_le _ _).trans (add_le_add h1 (h2.trans (sub_le_sub ht.2 le_rfl)))

/-- For independent bids with densities on a compact interval and a measurable feasible allocation, normalized envelope payments are integrable jointly and at each admissible report. -/
theorem charges_integrable (F : I → Law a b) (hx : Feasible a b x) :
    IntegrablePayments F (charges a x) := by
  constructor
  · intro i
    exact .of_bound (charges_measurable hx i).aestronglyMeasurable _
      ((ae_box F).mono fun _ hr => charges_bound hx hr i)
  intro i t ht
  exact .of_bound ((charges_measurable hx i).comp (measurable_offer i t)).aestronglyMeasurable _
    ((ae_box F).mono fun _ hr => charges_bound hx (hr.update i ht) i)

/-- Under independent linear private values with densities positive almost everywhere on a compact interval, a measurable feasible allocation monotone in each own report earns exactly expected virtual surplus with the ex-post envelope charges. -/
theorem charges_revenue (F : I → Law a b) (hf : ∀ i, (F i).Positive)
    (hx : Feasible a b x) (hd : Dominant a b x (charges a x)) :
    expected F (charges a x) = surplus F x := by
  have hp := charges_integrable F hx
  rw [revenue_identity F hf hx hp (hd.bic F hx hp)]
  simp [interim, offers_charges, envelope, integral_const_mul]

end
end Vohra.Continuous
