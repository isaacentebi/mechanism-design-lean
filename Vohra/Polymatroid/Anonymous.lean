module

public import Vohra.Polymatroid.Matching

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal Function
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    {F : Prior I T} {f : T → ℝ} {x p : Rule I T}

/-- When finitely many bidders draw independently from the same positive finite type distribution,
any anonymous rule gives all bidders the same interim allocation at each type. -/
theorem common_interim (law : Common F f) (ax : Anonymous x) (i : I) :
    F.interim x = fun _ => F.interim x i := by
  funext j t
  have cmp := relabel_interim law x (Equiv.swap j i) j t
  rw [ax] at cmp
  simpa using cmp

variable [LinearOrder T]

omit [Fintype I] in
/-- For finitely many ordered types, an anonymous allocation with common values, rates and fixed
adjustment yields charges invariant under relabeling bidders. -/
theorem anonymous_collect (ax : Anonymous x) (v d : T → ℝ) (k : ℝ) :
    Anonymous (collect (fun _ => v) (fun _ => d) (fun _ => k) x) := by
  intro e
  funext r i
  have own : offers x (e.symm i) (r ∘ e) = offers x i r := by
    funext t
    have eq := congrFun (congrFun (ax e) (update r i t)) i
    have change : update r i t ∘ e = update (r ∘ e) (e.symm i) t := by
      simpa using update_comp_eq_of_injective r e.injective (e.symm i) t
    unfold relabel at eq
    rw [change] at eq
    exact eq
  simp only [relabel, collect, own, comp_apply, e.apply_symm_apply]

/-- For n ≥ 1 bidders maximizing expected private value minus payment with common strictly
increasing values and independent full-support draws from one finite ordered type distribution, any
Bayesian truthful one-object lottery with anonymous allocation and payments, allowing withholding
and unrestricted charges, admits an anonymous dominant-strategy truthful auction matching each
type’s interim chance and payment and total expected revenue, with participation at every profile if
each type had interim participation at zero. -/
theorem anonymous_match [Nonempty I] {v : T → ℝ} (law : Common F f) (hv : StrictMono v)
    (fx : Feasible x) (ax : Anonymous x) (ap : Anonymous p) (hp : BIC F (fun _ => v) x p) :
    ∃ y z, Feasible y ∧ Anonymous y ∧ Anonymous z ∧ Dominant (fun _ => v) y z ∧
      F.interim y = F.interim x ∧ F.interim z = F.interim p ∧ F.expected z = F.expected p ∧
      (InterimIR F (fun _ => v) x p → ExPostIR (fun _ => v) y z) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨y, _, fy, ay, dom, eq, _⟩ :=
    common_match law (fun _ => hv) fx hp (common_interim law ax i)
  have mono : MonotoneRule y := fun j r => (dom j r).monotone (linear_dd hv)
  obtain ⟨d, k, rates, pay, ir⟩ := rates_exist hv (hp i)
  let z := collect (fun _ => v) (fun _ => d) (fun _ => k) y
  have same : F.interim z = F.interim p := by
    funext j t
    unfold z
    rw [interim_collect, eq, common_interim law ax i, common_interim law ap i]
    exact pay t
  refine ⟨y, z, fy, ay, anonymous_collect ay _ _ _, ?_, eq, same, ?_, ?_⟩
  · intro j r
    unfold z
    rw [offers_collect]
    exact bill_honest hv rates (mono j r) k
  · rw [Prior.expected_eq, Prior.expected_eq, same]
  · intro hir j r
    unfold z
    rw [offers_collect]
    exact bill_ir rates (fun _ => fy.1 _ _) (ir (hir i))

end
end Vohra.Polymatroid
