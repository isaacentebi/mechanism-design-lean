module

public import Vohra.CapacityMore.Measurable
public import Vohra.CapacityMore.Charges

@[expose] public section

/-! Page 158. The continuous analogue of Theorem 6.5.11 uses the
conditional density at the reported capacity and the integral envelope
along the reported capacity row. Scores can be specified at null
reports in any way preserving measurability and joint monotonicity. -/

namespace Vohra.Capacity.Interval
open MeasureTheory Set Function
open Optimal (Rule offers)
noncomputable section

variable {a b C Q : ℝ} {I : Type} [Fintype I] {w : I → Report → ℝ}

def auction (w : I → Report → ℝ) (Q : ℝ) : Rule I Report :=
  fun r => Priority.serve Q (fun i => w i (r i)) (fun i => (r i).2)

theorem feasible (hq : 0 ≤ Q) (hw : ∀ i, Measurable (w i)) :
    Feasible a b C Q (auction w Q) := by
  constructor
  · exact Priority.measurable (X := I → Report) Q
      (w := fun r i => w i (r i)) (c := fun r i => (r i).2)
      (fun i => (hw i).comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i))
  exact fun r hr => Priority.feasible hq _ (fun i => (hr i).2.1)

/-- For nonnegative supply and real capacities, serving nonnegative scores in descending order with higher capacities first at ties maximizes score-weighted quantity among all nonnegative deliveries within capacity and supply. -/
theorem profile_best (hq : 0 ≤ Q) (w : I → Report → ℝ) {r : I → Report} (y : I → ℝ)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ (r i).2) (hs : ∑ i, y i ≤ Q) :
    ∑ i, w i (r i) * y i ≤ ∑ i, w i (r i) * auction w Q r i :=
  Priority.optimal hq _ y hy hs

variable (F : I → Law a b C)

theorem surplus_best (hq : 0 ≤ Q) (hw : ∀ i, Measurable (w i))
    (he : ∀ i, w i =ᵐ[(F i).μ] (F i).score)
    {x : Rule I Report} (hx : Feasible a b C Q x) : surplus F x ≤ surplus F (auction w Q) := by
  apply integral_mono_ae
    (integrable_finsetSum _ (fun i _ => weighted_integrable F hx i))
    (integrable_finsetSum _ (fun i _ => weighted_integrable F (feasible hq hw) i))
  have hs : ∀ᵐ r ∂joint F, ∀ i, w i (r i) = (F i).score (r i) :=
    ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae
      (μ := fun j => (F j).μ) (i := i)).eventually (he i)
  filter_upwards [ae_box F,hs] with r h e
  simpa only [e] using profile_best hq w _ (hx.2 r h).1 (hx.2 r h).2

variable [DecidableEq I]

theorem auction_monotone (Q : ℝ) (hr : ∀ i, MonotoneOn (w i) (domain a b C))
    (i : I) (r : I → Report) :
    MonotoneOn (offers (auction w Q) i r) (domain a b C) := by
  intro s hs t ht e
  unfold offers auction
  apply Priority.monotone
  · simpa only [update_self] using hr i hs ht e
  · simpa only [update_self] using e.2
  intro j hj
  simp [update_of_ne hj]

/-- With nonnegative supply and measurable scores nondecreasing on the rectangle, each bidder’s expected quantity is nondecreasing in the reported pair. -/
theorem interim_monotone (hq : 0 ≤ Q) (hw : ∀ i, Measurable (w i))
    (hr : ∀ i, MonotoneOn (w i) (domain a b C)) (i : I) :
    MonotoneOn (interim F (auction w Q) i) (domain a b C) := by
  intro s hs t ht e
  exact integral_mono_ae ((feasible hq hw).offers_integrable F i hs)
    ((feasible hq hw).offers_integrable F i ht)
    (Filter.Eventually.of_forall fun r => auction_monotone Q hr i r hs ht e)

structure Optimum (Q : ℝ) (x p : Rule I Report) : Prop where
  feasible : Feasible a b C Q x
  integrable : IntegrablePayments F p
  monotone : ∀ i, MonotoneOn (interim F x i) (domain a b C)
  dominant : Dominant a b C x p
  voluntary : ExPostIR a b C x p
  bic : BIC F x p
  ir : InterimIR F x p
  best : ∀ y z, Feasible a b C Q y → IntegrablePayments F z → BIC F y z →
    InterimIR F y z → expected F z ≤ expected F p

/-- For finitely many independent bidders with arbitrary capacity laws on [0, C], jointly
measurable conditional densities of private unit value positive almost everywhere on a common
compact interval for almost every capacity, risk-neutral quasilinear payoffs up to capacity and no
overstating capacity, if measurable versions of conditional virtual scores never fall in either
coordinate throughout the report rectangle, allocating nonnegative divisible supply by descending
nonnegative scores with integral envelope charges and ties settled by higher capacity then equal
shares is dominant-strategy truthful, ex-post voluntary and revenue-maximizing among Bayesian
truthful rules with interim participation at zero, measurable nonnegative deliveries within supply
and reported capacity and payments integrable overall and at every fixed report. -/
theorem optimal_version (hq : 0 ≤ Q) (hf : ∀ i, (F i).Positive)
    (hw : ∀ i, Measurable (w i)) (hr : ∀ i, MonotoneOn (w i) (domain a b C))
    (he : ∀ i, w i =ᵐ[(F i).μ] (F i).score) :
    Optimum F Q (auction w Q) (charges a (auction w Q)) := by
  have hx : Feasible a b C Q (auction w Q) := feasible hq hw
  have hp := charges_integrable F hx
  have hd : Dominant a b C (auction w Q) (charges a (auction w Q)) :=
    charges_dominant fun i r _ => auction_monotone Q hr i r
  have hi := charges_voluntary hx
  refine ⟨hx,hp,interim_monotone F hq hw hr,hd,hi,hd.bic F hx hp,hi.interim F hx hp,?_⟩
  intro y z hy hz ht hir
  rw [charges_revenue F hf hx hd]
  exact (revenue_bound F hf hy hz ht hir).trans (surplus_best F hq hw he hy)

/-- For finitely many independent bidders with arbitrary capacity laws on [0, C], jointly
measurable conditional densities of private unit value positive almost everywhere on a common
compact interval for almost every capacity, risk-neutral quasilinear payoffs up to capacity and no
overstating capacity, if conditional virtual scores never fall in either coordinate throughout the
report rectangle, allocating nonnegative divisible supply by descending nonnegative scores with
integral envelope charges and ties settled by higher capacity then equal shares is
dominant-strategy truthful, ex-post voluntary and revenue-maximizing among Bayesian truthful rules
with interim participation at zero, measurable nonnegative deliveries within supply and reported
capacity and payments integrable overall and at every fixed report. -/
theorem optimal (hq : 0 ≤ Q) (hf : ∀ i, (F i).Positive) (hr : ∀ i, (F i).Regular) :
    let x := auction (fun i => (F i).score) Q
    Optimum F Q x (charges a x) :=
  optimal_version F hq hf (fun i => (F i).score_measurable) hr
    (fun _ => Filter.EventuallyEq.rfl)

/-- For finitely many bidders using the same score function of unit value and capacity, serving
nonnegative scores from highest to lowest with ties favoring higher capacity then equal shares and
charging integral envelope prices from a common starting value makes both deliveries and payments
independent of bidder names. -/
theorem anonymous (a Q : ℝ) (v : Report → ℝ) (e : Equiv.Perm I) (r : I → Report) (i : I) :
    let x := auction (I := I) (fun _ => v) Q
    x (r ∘ e) i = x r (e i) ∧ charges a x (r ∘ e) i = charges a x r (e i) := by
  intro x
  have hx (b : I → Report) : x (b ∘ e) i = x b (e i) :=
    Priority.permute Q (fun i => v (b i)) (fun i => (b i).2) i e
  have he : offers x i (r ∘ e) = offers x (e i) r := by
    funext t
    unfold offers
    rw [← update_comp_eq_of_injective r e.injective i t]
    exact hx _
  refine ⟨hx r,?_⟩
  rw [charges,charges,he]
  rfl

end
end Vohra.Capacity.Interval
