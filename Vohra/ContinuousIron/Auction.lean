module

public import Vohra.ContinuousIron.Bound

@[expose] public section

/-! Section 6.2.7.  The continuous Myerson auction for independent
densities, without assuming virtual values increase. -/

namespace Vohra.Continuous
open MeasureTheory Set ContinuousIron
noncomputable section

variable {a b : ℝ} {I : Type} [Fintype I] [DecidableEq I] (F : I → Law a b)

/-- With independent risk-neutral linear private values on a compact
interval and densities positive almost everywhere, sharing one object
at the highest strictly positive ironed score and charging the envelope
is dominant-strategy truthful, voluntary at every profile in lottery
expectation and revenue-optimal among feasible Bayesian truthful and
interim-voluntary auctions with integrable charges. -/
theorem myerson_ironed (hf : ∀ i, (F i).Positive) {w : I → ℝ → ℝ}
    (hw : ∀ i, Ironed (F i).μ (F i).virtual (w i)) :
    OptimalAuction F (sale w) (charges a (sale w)) := by
  have hs := fun i => (hw i).score
  have hx : Feasible a b (sale w) := sale_feasible hs
  have hp := charges_integrable F hx
  have hd : Dominant a b (sale w) (charges a (sale w)) :=
    charges_dominant fun i r _ => (sale_mono hs i r).monotoneOn _
  have hr := charges_IR hx
  refine ⟨hx,hp,hd,hr,hd.bic F hx hp,hr.interim F hx hp,?_⟩
  intro y z hy hz h hIR
  rw [charges_revenue F hf hx hd]
  exact (revenue_bound F hf hy hz h hIR).trans (best_surplus F hf hw hy h)

/-- For finitely many independent risk-neutral bidders with quasilinear
linear private values and possibly different densities positive almost
everywhere on one compact interval, ironed scores exist and the resulting
one-item auction with envelope payments attains the best expected revenue
among feasible Bayesian truthful and interim-voluntary auctions with
integrable charges, even for irregular distributions. -/
theorem myerson (hf : ∀ i, (F i).Positive) :
    ∃ w : I → ℝ → ℝ, (∀ i, Ironed (F i).μ (F i).virtual (w i)) ∧
      OptimalAuction F (sale w) (charges a (sale w)) := by
  choose w hw using fun i => virtual_ironed (F i) (hf i)
  exact ⟨w,hw,myerson_ironed F hf hw⟩

end
end Vohra.Continuous
