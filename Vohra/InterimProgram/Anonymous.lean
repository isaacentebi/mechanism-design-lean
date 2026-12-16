module

public import Vohra.InterimProgram.Reduction

@[expose] public section

/-! No finiteness assumption on the feasible set is needed to charge
report prices while preserving the original allocation distribution. -/

namespace Vohra.InterimProgram
open IC SymmetryLaw Finset
noncomputable section

variable {I T A : Type} {M : Mechanism I T A}

/-- Replacing an anonymous finite lottery's charges by a common bill depending only on
the bidder's own report preserves anonymity of the whole rule. -/
theorem anonymous_offer (h : Anonymous M) (p : T → ℝ) :
    Anonymous (offer (allocations M) (fun _ => p)) := by
  intro e g
  let put := fun (m : Direct I T A) (r : I → T) (i : I) => ((m r i).1, p (r i))
  have eq (m : Direct I T A) : permute e (put m) = put (permute e m) := by
    funext r i
    simp [put, permute]
  change M.expect (fun m => g (permute e (put m))) = M.expect (fun m => g (put m))
  simp_rw [eq]
  exact h e (fun m => g (put m))

variable [Fintype I] [DecidableEq I] {D : Lottery T} {v : T → A → ℝ}
  {K : Set (I → A)}

/-- With common independent finite draws, private values and symmetric feasibility,
every Bayesian truthful finite lottery allowing interim participation at zero can use
an anonymous assignment and one fixed price per report without changing expected revenue,
even when the sets of allowed types and allocations are infinite. -/
theorem common_bills (hs : Symmetric K) (h : Admissible K D v M) :
    let p := fun t => (∑ i, payment D M i t) / Fintype.card I
    let N := offer (allocations (symmetrize M)) (fun _ => p)
    Anonymous N ∧ Admissible K D v N ∧ revenue D N = revenue D M := by
  intro p N
  obtain ⟨anon,ha,he,_⟩ := symmetrization hs h
  have ep : payment D (symmetrize M) = fun _ => p :=
    funext fun i => funext fun t => interim_symmetrize D M Prod.snd i t
  refine ⟨anonymous_offer anon p, ⟨ha.feasible,?_,?_⟩,?_⟩
  · simpa only [BIC, N, payment_offer, gross_offer, values_allocations, ep] using ha.truthful
  · simpa only [InterimIR, N, payment_offer, gross_offer, values_allocations, ep] using ha.voluntary
  · rw [revenue_offer, ← ep, ← he, revenue_eq]
    rfl

variable [Fintype T]

/-- With common independent finite type draws and common private values, shortest-path
prices computed for an anonymous allocation lottery agree across bidders at every report. -/
theorem same_rates (h : Anonymous M) (D : Lottery T) (v : T → A → ℝ) (i j : I) :
    rates D v (allocations M) i = rates D v (allocations M) j := by
  apply congrArg bill
  rw [values_allocations]
  exact funext fun t => funext fun r => h.common D (fun z => v t z.1) i j r

/-- With finite bidders and types, common independent draws and private values, replacing
an anonymous Bayesian truthful and interim voluntary lottery's charges by the highest
shortest-path bills preserves its allocation lottery and anonymity while weakly increasing
receipts and retaining both incentive and participation guarantees. -/
theorem anonymous_maximum (ha : Anonymous M) (h : Admissible K D v M) :
    let N := offer (allocations M) (rates D v (allocations M))
    Anonymous N ∧ Admissible K D v N ∧ allocations N = allocations M ∧
      revenue D M ≤ revenue D N ∧ revenue D N = objective D v (allocations M) := by
  intro N
  have eql : revenue D N = objective D v (allocations M) := revenue_offer _ _ _
  refine ⟨?_,implement (forget h),rfl,(upper h).trans_eq eql.symm,eql⟩
  have common : ∃ p, rates D v (allocations M) = fun _ => p := by
    rcases isEmpty_or_nonempty I with _ | hne
    · exact ⟨0,funext fun i => isEmptyElim i⟩
    · obtain ⟨j⟩ := hne
      exact ⟨rates D v (allocations M) j,funext fun i => same_rates ha D v i j⟩
  obtain ⟨p,hp⟩ := common
  unfold N
  rw [hp]
  exact anonymous_offer ha p

end
end Vohra.InterimProgram
