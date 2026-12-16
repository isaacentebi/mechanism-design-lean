module

public import Vohra.ContinuousIron.Interim

@[expose] public section

namespace Vohra.ContinuousIron
open MeasureTheory Set Vohra.Continuous
open Vohra.Optimal (Rule)
noncomputable section

variable {a b : ℝ} {I : Type} [Fintype I] [DecidableEq I]
    (F : I → Law a b) {w : I → ℝ → ℝ} {x p : Rule I ℝ}

def scoreSurplus (w : I → ℝ → ℝ) (x : Rule I ℝ) :=
  ∫ r, ∑ i, w i (r i) * x r i ∂joint F

omit [DecidableEq I] in
theorem score_integrable (hw : ∀ i, Score (w i)) (hx : Feasible a b x) :
    Integrable (fun r => ∑ i, w i (r i) * x r i) (joint F) :=
  integrable_finsetSum _ fun i _ => weighted_integrable F hx i (hw i).integrable

theorem score_eq (hw : ∀ i, Integrable (w i) (F i).μ) (hx : Feasible a b x) :
    scoreSurplus F w x = ∑ i, ∫ t, w i t * interim F x i t ∂(F i).μ := by
  unfold scoreSurplus
  rw [integral_finsetSum _ (fun i _ => weighted_integrable F hx i (hw i))]
  exact Finset.sum_congr rfl fun i _ => weighted_eq F hx i (hw i)

theorem score_eq_extend (hw : ∀ i, Integrable (w i) (F i).μ) (hx : Feasible a b x) :
    scoreSurplus F w x = ∑ i, ∫ t, w i t * extend a b (interim F x) i t ∂(F i).μ := by
  rw [score_eq F hw hx]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [(F i).ae_mem] with t ht
  rw [extend_eq _ _ ht]

/-- With independent densities positive almost everywhere, ironing the
virtual values cannot lower expected virtual surplus at any feasible
one-object allocation with Bayesian truthful payments. -/
theorem surplus_le (hf : ∀ i, (F i).Positive)
    (hw : ∀ i, Ironed (F i).μ (F i).virtual (w i)) (hx : Feasible a b x)
    (hc : BIC F x p) : surplus F x ≤ scoreSurplus F w x := by
  change scoreSurplus F (fun i => (F i).virtual) x ≤ _
  rw [score_eq_extend F (w := fun i => (F i).virtual)
        (fun i => (F i).virtual_integrable (hf i)) hx,
      score_eq_extend F (w := w) (fun i => (hw i).score.integrable) hx]
  refine Finset.sum_le_sum fun i _ => ?_
  have hq := extend_score F hx hc i
  have hu := (hw i).upper _ hq
  rw [residual_eq ((F i).virtual_integrable (hf i)) (hw i).score hq] at hu
  exact sub_nonpos.mp hu

/-- With independent densities positive almost everywhere, the auction
sharing the highest strictly positive ironed score has equal expected
surplus under the raw virtual values and the ironed scores. -/
theorem sale_exact (hf : ∀ i, (F i).Positive)
    (hw : ∀ i, Ironed (F i).μ (F i).virtual (w i)) :
    surplus F (sale w) = scoreSurplus F w (sale w) := by
  have hs := fun i => (hw i).score
  have hx : Feasible a b (sale w) := sale_feasible hs
  change scoreSurplus F (fun i => (F i).virtual) (sale w) = _
  rw [score_eq F (w := fun i => (F i).virtual)
        (fun i => (F i).virtual_integrable (hf i)) hx,
      score_eq F (w := w) (fun i => (hw i).score.integrable) hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hq := sale_interim_score F hs i
  have he := (hw i).pools _ hq (sale_pooled F w i)
  rw [residual_eq ((F i).virtual_integrable (hf i)) (hw i).score hq] at he
  exact sub_eq_zero.mp he

/-- For independent linear private values with densities positive almost
everywhere on a compact interval, the highest strictly positive ironed
score rule maximizes expected virtual surplus among all feasible one-item
allocations admitting Bayesian truthful charges. -/
theorem best_surplus (hf : ∀ i, (F i).Positive)
    (hw : ∀ i, Ironed (F i).μ (F i).virtual (w i)) (hx : Feasible a b x)
    (hc : BIC F x p) : surplus F x ≤ surplus F (sale w) := by
  have hs := fun i => (hw i).score
  rw [sale_exact F hf hw]
  apply (surplus_le F hf hw hx hc).trans
  apply integral_mono_ae (score_integrable F hs hx) (score_integrable F hs (sale_feasible hs))
  exact (ae_box F).mono fun r hr => sale_best w hs r (x r) (hx.2 r hr).1 (hx.2 r hr).2

end
end Vohra.ContinuousIron
