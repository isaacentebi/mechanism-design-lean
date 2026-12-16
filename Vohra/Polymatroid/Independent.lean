module

public import Vohra.Polymatroid.Matching

@[expose] public section

/-! The common-interim proof uses the extreme points of (6.11).
For different interim vectors, separation and bidder-by-bidder ironing
give a lottery over monotone score tables directly. -/

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [LinearOrder T]
    {F : Prior I T} {x p : Rule I T}

def vector (F : Prior I T) (x : Rule I T) (b : I × T) := F.interim x b.1 b.2

def scoreVectors (F : Prior I T) : Set (I × T → ℝ) :=
  {u | ∃ w : I → T → ℝ, (∀ i, Monotone (w i)) ∧ vector F (award w) = u}

/-- Under a finite independent prior with positive type probabilities, nondecreasing bidder-specific
scores produce only finitely many interim allocation vectors when the highest nonnegative scores
share equally. -/
theorem finite_scoreVectors (F : Prior I T) : (scoreVectors F).Finite := by
  apply ((finite_awards I T).image (vector F)).subset
  rintro _ ⟨w, _, rfl⟩
  exact ⟨award w, ⟨w, rfl⟩, rfl⟩

/-- For finite independent full-support draws, every feasible nondecreasing vector of interim
chances is a finite lottery over the interim chances from nondecreasing bidder-specific scores and
equal top ties. -/
theorem independent_hull (fx : Feasible x) (mon : ∀ i, Monotone (F.interim x i)) :
    vector F x ∈ convexHull ℝ (scoreVectors F) := by
  apply mem_hull_of_domination (finite_scoreVectors F)
  intro c
  let raw (i : I) (t : T) := c (i, t) / F.mass i t
  choose w hw using fun i => ironing_exists (F.pos i) (raw i)
  have lin (y : Rule I T) : ∑ b, c b * vector F y b = F.weighted raw y := by
    rw [Fintype.sum_prod_type, Prior.weighted_eq]
    refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
    rw [show raw i t = c (i, t) / F.mass i t from rfl, mul_div_cancel₀ _ (F.pos i t).ne']
    rfl
  refine ⟨_, ⟨w, fun i => (hw i).mono, rfl⟩, ?_⟩
  rw [lin, lin]
  calc
    _ ≤ F.weighted w x := by
      rw [Prior.weighted_eq, Prior.weighted_eq]
      exact sum_le_sum fun i _ => (hw i).bound _ (mon i)
    _ ≤ F.weighted w (award w) := weighted_best F w fx
    _ = _ := by
      rw [Prior.weighted_eq, Prior.weighted_eq]
      exact sum_congr rfl fun i _ => (hw i).exact_on_pools _ (pooled_interim F w i)

/-- Under independent finite full-support draws, feasible nondecreasing interim winning chances for
one object have a feasible assignment nondecreasing in each bidder's own report at every profile. -/
theorem independent_assignment (fx : Feasible x) (mon : ∀ i, Monotone (F.interim x i)) :
    ∃ y, Feasible y ∧ MonotoneRule y ∧ F.interim y = F.interim x := by
  obtain ⟨J, inst, q, z, nn, one, hz, eq⟩ :=
    mem_convexHull_iff_exists_fintype.mp (independent_hull fx mon)
  change ∀ j, ∃ w : I → T → ℝ, (∀ i, Monotone (w i)) ∧ vector F (award w) = z j at hz
  choose w hw same using hz
  refine ⟨mix q (fun j => award (w j)), mix_feasible nn one (fun _ => award_feasible _),
    mix_monotone nn (fun j => award_monotone (hw j)), ?_⟩
  funext i t
  rw [mix_interim]
  have e := congrFun eq (i, t)
  simp only [← same] at e
  simpa [vector] using e

/-- For finitely many bidders maximizing expected private value minus payment with strictly
increasing values and independent full-support laws on a common finite ordered type set, every
feasible Bayesian truthful one-object lottery with unrestricted charges and optional withholding
admits a dominant-strategy truthful auction matching each type’s interim chance and payment and
total expected revenue, with participation at zero at every profile if it held for each type in
expectation. -/
theorem independent_match {v : I → T → ℝ} (hv : ∀ i, StrictMono (v i))
    (fx : Feasible x) (hp : BIC F v x p) :
    ∃ y z, Feasible y ∧ Dominant v y z ∧ F.interim y = F.interim x ∧
      F.interim z = F.interim p ∧ F.expected z = F.expected p ∧
      (InterimIR F v x p → ExPostIR v y z) := by
  obtain ⟨y, fy, my, eq⟩ := independent_assignment fx ((bic_monotone hv).mp ⟨p, hp⟩)
  obtain ⟨z, dom, prices, revenue, ir⟩ := match_payments hv hp fy my eq
  exact ⟨y, z, fy, dom, eq, prices, revenue, ir⟩

end
end Vohra.Polymatroid
