module

public import Vohra.Polymatroid.Payments

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [LinearOrder T]
    {F : Prior I T} {v : I → T → ℝ} {x p y : Rule I T}

def collect (v d : I → T → ℝ) (k : I → ℝ) (y : Rule I T) : Rule I T :=
  fun r i => bill (v i) (d i) (offers y i r) (r i) - k i

omit [Fintype I] in
/-- With finitely many ordered types and rival reports fixed, the charge for each possible report
equals the bill on that bidder’s quantity schedule minus the bidder’s fixed adjustment. -/
theorem offers_collect (v d : I → T → ℝ) (k : I → ℝ) (y : Rule I T) (i : I) (r : I → T) :
    offers (collect v d k y) i r = fun t => bill (v i) (d i) (offers y i r) t - k i := by
  funext t
  change bill _ _ (offers y i (Function.update r i t)) ((Function.update r i t) i) - _ = _
  rw [offers_update, Function.update_self]

/-- For finite independent draws with positive type probabilities on ordered types, averaging the
profile charges gives the bill on each bidder’s interim quantities minus that bidder’s fixed
adjustment. -/
theorem interim_collect (F : Prior I T) (v d : I → T → ℝ) (k : I → ℝ) (y : Rule I T) (i : I)
    (t : T) : F.interim (collect v d k y) i t = bill (v i) (d i) (F.interim y i) t - k i := by
  have avg (u : T) (c : ℝ) :
      ∑ r, F.prob r * (c * offers y i r u) = c * F.interim y i u := by
    rw [Prior.interim, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have gap (s : T) : ∑ r, F.prob r * utilityStep (v i) (d i) (offers y i r) s =
      utilityStep (v i) (d i) (F.interim y i) s := by
    simp only [utilityStep, mul_add, sum_add_distrib, avg]
  rw [Prior.interim]
  simp only [offers_collect, bill, mul_sub, sum_sub_distrib, avg, ← sum_mul, F.prob_sum, one_mul]
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (I → T)))]
  simp only [gap]

/-- With independent finite types and strictly increasing values, a feasible rule increasing weakly
in own report with the same interim quantities as a Bayesian truthful auction can reproduce its
interim payments in dominant strategies and turn interim participation into ex-post participation.
-/
theorem match_payments (hv : ∀ i, StrictMono (v i)) (hp : BIC F v x p)
    (fy : Feasible y) (hy : MonotoneRule y) (same : F.interim y = F.interim x) :
    ∃ z, Dominant v y z ∧ F.interim z = F.interim p ∧ F.expected z = F.expected p ∧
      (InterimIR F v x p → ExPostIR v y z) := by
  choose d k rates prices ir using fun i => rates_exist (hv i) (hp i)
  have pay : F.interim (collect v d k y) = F.interim p := by
    funext i t
    rw [interim_collect, same]
    exact prices i t
  refine ⟨collect v d k y, ?_, pay, ?_, ?_⟩
  · intro i r
    rw [offers_collect]
    exact bill_honest (hv i) (rates i) (hy i r) (k i)
  · rw [Prior.expected_eq, Prior.expected_eq, pay]
  · intro hir i r
    rw [offers_collect]
    exact bill_ir (rates i) (fun _ => fy.1 _ _) (ir i (hir i))

/-- With independent identical full-support draws and strictly increasing private values, a finite
Bayesian truthful auction with common interim chances has a dominant-strategy counterpart with
anonymous allocation, identical interim quantities and payments, and ex-post participation if the
original satisfied interim participation. -/
theorem common_match [Nonempty I] {f a : T → ℝ} (law : Common F f)
    (hv : ∀ i, StrictMono (v i)) (fx : Feasible x) (hp : BIC F v x p)
    (common : F.interim x = fun _ => a) :
    ∃ y z, Feasible y ∧ Anonymous y ∧ Dominant v y z ∧ F.interim y = F.interim x ∧
      F.interim z = F.interim p ∧ F.expected z = F.expected p ∧
      (InterimIR F v x p → ExPostIR v y z) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have mono := (bic_monotone hv).mp ⟨p, hp⟩ i
  rw [common] at mono
  have h : a ∈ region (Fintype.card I) f :=
    ⟨(border_tails law mono).mp ⟨x, fx, common⟩, mono⟩
  obtain ⟨J, inst, q, z, _, _, _, fy, anon, my, eq⟩ := assignment_lottery law h
  have same := eq.trans common.symm
  obtain ⟨c, dom, prices, revenue, ir⟩ := match_payments hv hp fy my same
  exact ⟨_, c, fy, anon, dom, same, prices, revenue, ir⟩

end
end Vohra.Polymatroid
