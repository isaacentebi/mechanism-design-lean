module

public import Vohra.Optimal.Ironing

@[expose] public section

/-! Chapter 6.2.4. The ironed auction is optimal against all feasible Bayesian
mechanisms, with no regularity or symmetry restriction on bidders' priors. -/

namespace Vohra.Optimal
open Finset
noncomputable section
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [LinearOrder T]
    {F : Prior I T} {v w : I → T → ℝ}

omit [LinearOrder T] in
theorem pooled_interim (F : Prior I T) (w : I → T → ℝ) (i : I) :
    Pooled (w i) (F.interim (award w) i) := by
  intro s t he
  exact sum_congr rfl fun r _ => congrArg (F.prob r * ·) (award_equal w i r he)

/-- For finitely many bidders maximizing expected private value minus payment with strictly
increasing values and independent full-support draws on a common finite ordered type set, any
ironing of their virtual values yields an optimal one-object auction among Bayesian truthful
lotteries with unrestricted payments and interim participation at zero by using discrete envelope
charges, fair highest nonnegative ties and withholding if nobody qualifies. -/
theorem ironed_optimal (hv : ∀ i, StrictMono (v i))
    (hw : ∀ i, Ironed (F.mass i) (scores F v i) (w i)) :
    OptimalAuction F v (award w) (charges v (award w)) := by
  have hf := award_feasible w
  have hd := charges_dominant hv (award_monotone fun i => (hw i).mono)
  have hr := charges_IR hv hf
  refine ⟨hf,hd,hr,hd.bic F,hr.interim F,?_⟩
  intro y z hy hz hzr
  have hyM := (bic_monotone hv).mp ⟨z,hz⟩
  calc
    F.expected z ≤ F.weighted (scores F v) y := revenue_bound hz hzr
    _ ≤ F.weighted w y := by
      rw [F.weighted_eq, F.weighted_eq]
      exact sum_le_sum fun i _ => (hw i).bound _ (hyM i)
    _ ≤ F.weighted w (award w) := weighted_best F w hy
    _ = F.weighted (scores F v) (award w) := by
      rw [F.weighted_eq, F.weighted_eq]
      exact sum_congr rfl fun i _ => (hw i).exact_on_pools _ (pooled_interim F w i)
    _ = F.expected (charges v (award w)) := (revenue_identity F v _).symm

/-- For finitely many bidders maximizing expected private value minus payment with strictly
increasing values and independent full-support draws on a common finite ordered type set, some
ironing makes a fair draw for one object among the highest nonnegative scores, with withholding if
none qualify and discrete envelope charges, truthful and voluntary at every profile and
revenue-maximizing among Bayesian truthful lotteries with unrestricted payments and interim
participation at zero (§§6.2.2–6.2.4). -/
theorem myerson (F : Prior I T) {v : I → T → ℝ} (hv : ∀ i, StrictMono (v i)) :
    ∃ w, (∀ i, Ironed (F.mass i) (scores F v i) (w i)) ∧
      OptimalAuction F v (award w) (charges v (award w)) := by
  choose w hw using fun i => ironing_exists (F.pos i) (scores F v i)
  exact ⟨w, hw, ironed_optimal hv hw⟩

end
end Vohra.Optimal
