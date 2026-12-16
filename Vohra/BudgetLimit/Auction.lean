module

public import Vohra.BudgetLimit.Optimal
public import Vohra.PoolLottery.All

@[expose] public section

namespace Vohra.BudgetLimit
open MeasureTheory Set PoolLottery
open Vohra.Optimal (Rule)
open Vohra.Continuous (BIC InterimIR IntegrablePayments expected InBox interim)
noncomputable section

variable {F : Law} {r c b : ℝ} {I : Type} [Fintype I] [DecidableEq I]

/-- The nondecreasing hazard condition written as a nonincreasing
survival-to-density ratio guarantees strictly increasing virtual values
for continuous positive nonincreasing densities on the unit interval. -/
theorem of_hazard (cont : ContinuousOn F.pdf unit) (pos : ∀ t ∈ unit, 0 < F.pdf t)
    (dec : AntitoneOn F.pdf unit)
    (mhr : AntitoneOn (fun t => (1 - F.cdf t) / F.pdf t) unit) : Regular F :=
  ⟨cont,pos,dec,by
    intro x hx y hy h
    unfold Vohra.Continuous.Law.virtual
    linarith [mhr hx hy h.le]⟩

/-- A rival can treat bidders differently and subsidize a report,
but it must meet the common cap before averaging over other reports. -/
structure Rival (F : Law) (b : ℝ) (x p : Rule I ℝ) : Prop where
  feasible : Continuous.Feasible 0 1 x
  integrable : IntegrablePayments (fun _ => F) p
  honest : BIC (fun _ => F) x p
  participation : InterimIR (fun _ => F) x p
  budget : ∀ t, InBox 0 1 t → ∀ i, p t i ≤ b

structure Best (F : Law) (b : ℝ) (x p : Rule I ℝ) : Prop extends Rival F b x p where
  anonymous : Border.Anonymous x ∧ Border.Anonymous p
  no_subsidies : ∀ t i, 0 ≤ p t i
  best : ∀ y q : Rule I ℝ, Rival F b y q → expected (fun _ => F) q ≤ expected (fun _ => F) p


/-- With one item, finitely many i.i.d. risk-neutral bidders, linear
private values on [0,1] with positive continuous nonincreasing density
and strictly increasing virtual values, and any cutoffs meeting the
budget and reserve conditions, the anonymous pooled lottery with
own-report charges wins at the prescribed interim rates and maximizes
revenue against every feasible Bayesian truthful interim-voluntary
auction with integrable charges under the same hard budget. -/
theorem best_auction (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (h : Regular F) (cut : Cutoffs F (Fintype.card I) b r c) :
    let A := chance F (Fintype.card I) r c
    let x := allocation I r c
    let p := collect I A
    Best F b x p ∧ (∀ i t, t ∈ unit → interim (fun _ => F) x i t = A t) ∧
      expected (fun _ => F) p = (Fintype.card I : ℝ) * revenue F A := by
  intro A x p
  have feas := (optimal h Fintype.card_pos cut).1
  obtain ⟨hx,hp,hic,hir,cap,eq⟩ := implement I h cut.low cut.le cut.high feas
  refine ⟨⟨⟨hx,hp,hic,hir,cap⟩, ⟨(allocation_feasible I r c).2,collect_anonymous I A⟩,
    fun t i => (collect_bound feas.mono feas.budget t i).1, ?_⟩,
    fun i _ ht => interim_eq F cut.low cut.le cut.high i ht, eq⟩
  intro y q alt
  exact (auction_bound h cut alt.feasible alt.integrable alt.honest alt.participation
    alt.budget).trans_eq eq.symm

/-- For any common nonnegative budget and nonempty finite i.i.d. bidders
with the regular density above, a revenue-maximizing one-item Bayesian
truthful interim-voluntary auction exists and is given by the pooled rule
(6.30) with own-report envelope charges between zero and the cap. -/
theorem exists_best (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (h : Regular F) (hb : 0 ≤ b) :
    ∃ r c, Cutoffs F (Fintype.card I) b r c ∧
      Best F b (allocation I r c) (collect I (chance F (Fintype.card I) r c)) := by
  obtain ⟨r,c,cut⟩ := CutoffExistence.exists_cutoffs h
    (Fintype.card_pos (α := I)) hb
  exact ⟨r,c,cut,(best_auction I h cut).1⟩

end
end Vohra.BudgetLimit
