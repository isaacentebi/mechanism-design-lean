module

public import Vohra.Continuous.Grid

@[expose] public section

/-! Section 6.2.7, p. 134.  A finite normalized envelope with *lower*
endpoint values is the continuous envelope of the step allocation.  Shifting
all values to the upper endpoints adds one cell width per unit sold. -/

namespace Vohra.Continuous.Grid
open MeasureTheory Set Function IC
open Vohra.Optimal (Rule offers price nextType)
noncomputable section

variable {n : ℕ} {I : Type} {q : Fin (n + 1) → ℝ}

theorem shift_price (q : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    price high q k = price low q k + mesh n * q k := by
  simp only [Optimal.price_eq, high, add_sub_add_right_eq_sub]
  ring

theorem bottom_price (q : Fin (n + 1) → ℝ) : price low q (index n 0) = 0 := by
  rw [Optimal.price_eq]
  have he : Finset.univ.filter (fun j => j < index n 0) = ∅ := by
    ext j
    simp [index]
  rw [he, Finset.sum_empty]
  simp [low, index]

/-- On equal unit-interval cells, assigning every type in a cell its finite nondecreasing quantity and charging the normalized finite lower-endpoint price makes honest reporting optimal even between grid points. -/
theorem step_truthful (hq : Monotone q) :
    HonestOn (Icc 0 1) (q ∘ index n) (price low q ∘ index n) := by
  intro t ht s _
  let k := index n t
  let j := index n s
  change t * q j - price low q j ≤ t * q k - price low q k
  have hh := Optimal.price_IC (low_strict n) hq
  by_cases hj : j ≤ k
  · have h := hh k j
    change low k * q j - price low q j ≤ low k * q k - price low q k at h
    have ht' : low k ≤ t := (contains n ht).1
    linarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (hq hj))]
  have hj' := lt_of_not_ge hj
  have h := hh (nextType k) j
  change low (nextType k) * q j - price low q j ≤
    low (nextType k) * q (nextType k) - price low q (nextType k) at h
  have he : price low q (nextType k) - price low q k =
      low (nextType k) * q (nextType k) - low (nextType k) * q k :=
    Optimal.charge_step (Optimal.linear low) q k
  have ht' : t ≤ low (nextType k) := (contains n ht).2.trans (gap (Optimal.lt_next hj'))
  linarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (hq hj'.le))]

/-- For a nondecreasing grid quantity, the normalized lower-endpoint price in a unit-interval cell equals the continuous envelope charge at every bid in that cell. -/
theorem step_price (hq : Monotone q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    price low q (index n t) = envelope (q ∘ index n) 0 0 t := by
  have he := ((payment_formula ordConnected_Icc (left_mem_Icc.mpr zero_le_one)).mp
    (step_truthful hq)).2 t ht
  simpa only [comp_apply, bottom_price, zero_mul, sub_zero, envelope] using he

variable [DecidableEq I] {x : Rule I (Fin (n + 1))}

theorem lift_offers (x : Rule I (Fin (n + 1))) (i : I) (r : I → ℝ) :
    offers (lift x) i r = offers x i (index n ∘ r) ∘ index n := by
  funext t
  have he : index n ∘ update r i t = update (index n ∘ r) i (index n t) := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    simp [update_of_ne hj]
  simp only [offers, lift, he, comp_apply]

theorem lift_dominant (hm : Optimal.MonotoneRule x) :
    Dominant 0 1 (lift x) (charges 0 (lift x)) := by
  apply charges_dominant
  intro i r _
  rw [lift_offers]
  exact ((hm i _).comp (index_mono n)).monotoneOn _

theorem lift_price_eq (hm : Optimal.MonotoneRule x) {r : I → ℝ} (hr : InBox 0 1 r) (i : I) :
    lift (Optimal.charges (fun _ => low) x) r i = charges 0 (lift x) r i := by
  unfold charges
  rw [lift_offers]
  exact step_price (hm i (index n ∘ r)) (hr i)

variable [Fintype I]

/-- For independent unit-interval densities positive almost everywhere, averaging any grid rule over continuous opponents after mapping them to cells gives exactly its finite interim value. -/
theorem lift_interim (F : I → Law 0 1) (hf : ∀ i, (F i).Positive)
    (p : Rule I (Fin (n + 1))) (i : I) (t : ℝ) :
    interim F (lift p) i t = (prior F hf n).interim p i (index n t) := by
  have h := lift_expected F hf (n := n)
    (fun r j => if j = i then offers p i r (index n t) else 0)
  simp only [interim, lift_offers, comp_apply]
  simpa [expected, lift, Optimal.Prior.expected, Optimal.Prior.interim] using h

/-- Every finite grid rule extended by cells has integrable transfers both jointly and after fixing any own report. -/
theorem lift_integrable (F : I → Law 0 1) (p : Rule I (Fin (n + 1))) :
    IntegrablePayments F (lift p) := by
  have hb (i : I) : ∃ C : ℝ, ∀ r : I → ℝ, ‖lift p r i‖ ≤ C := by
    obtain ⟨z,_,hz⟩ := Finset.exists_max_image (Finset.univ : Finset (I → Fin (n+1)))
      (fun z => ‖p z i‖) Finset.univ_nonempty
    exact ⟨‖p z i‖, fun r => hz (index n ∘ r) (Finset.mem_univ _)⟩
  constructor
  · intro i
    obtain ⟨C,hC⟩ := hb i
    exact .of_bound (lift_measurable p i).aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  intro i t _
  obtain ⟨C,hC⟩ := hb i
  exact .of_bound ((lift_measurable p i).comp (measurable_offer i t)).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun r => hC (update r i t))

theorem shift_expected (P : Optimal.Prior I (Fin (n + 1))) (x : Rule I (Fin (n + 1))) :
    P.expected (Optimal.charges (fun _ => high) x) =
    P.expected (Optimal.charges (fun _ => low) x) + mesh n * P.expected x := by
  simp only [Optimal.Prior.expected, Optimal.charges, shift_price, Finset.sum_add_distrib,
    mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [offers, update_eq_self]
  ring

theorem expected_quantity (P : Optimal.Prior I (Fin (n + 1))) (hx : Optimal.Feasible x) :
    P.expected x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun r _ =>
      mul_nonneg (P.prob_pos r).le (Finset.sum_nonneg fun i _ => hx.1 r i)
  exact (Finset.sum_le_sum (s := Finset.univ) fun r _ =>
    mul_le_of_le_one_right (P.prob_pos r).le (hx.2 r)).trans_eq P.prob_sum

/-- For finitely many bidders earning private value times winning chance minus payment, with
independent values having densities positive almost everywhere on [0,1], equal cells with exact
probabilities and an allocation of at most one item nondecreasing in each own report, normalized
right-endpoint envelope revenue equals expected continuous virtual surplus for the allocation
held constant within cells plus cell width times sale probability. -/
theorem grid_revenue (F : I → Law 0 1) (hf : ∀ i, (F i).Positive)
    (hx : Optimal.Feasible x) (hm : Optimal.MonotoneRule x) :
    (prior F hf n).expected (Optimal.charges (fun _ => high) x) =
      surplus F (lift x) + mesh n * (prior F hf n).expected x := by
  rw [shift_expected, ← lift_expected, ← charges_revenue F hf (lift_feasible hx) (lift_dominant hm)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_box F] with r hr
  exact Finset.sum_congr rfl fun i _ => lift_price_eq hm hr i

end
end Vohra.Continuous.Grid
