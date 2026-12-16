module

public import Vohra.AuctionExistence.Optimum

@[expose] public section

/-! Page 113 assumes symmetric treatment. The first random relabeling gives
all bidders the same interim charges. Implementing those charges and then
relabeling again keeps the bills fixed while making the entire law anonymous. -/

namespace Vohra.AuctionExistence
open SymmetryLaw Finset
open scoped Classical
noncomputable section

variable {I T A : Type} [Fintype I] [DecidableEq I] {K : Set (I → A)} {D : Lottery T}
  {v : T → A → ℝ} {M : Mechanism I T A}

/-- With common independent draws and finitely many bidders, a common fixed charge for each report
equals every bidder’s interim price and total revenue is the bidder count times the mean charge. -/
theorem fixed_bill (D : Lottery T) {p : T → ℝ} (h : ∀ s r i, (M.draw s r i).2 = p (r i)) :
    payment D M = (fun _ => p) ∧ revenue D M = (Fintype.card I : ℝ) * D.expect p := by
  have hp : payment D M = (fun _ => p) := by
    funext i t
    simp only [payment, interim, atReport, score, Lottery.expect, h, Function.update_self,
      ← sum_mul, M.total, Optimal.Prior.prob_sum, one_mul]
  exact ⟨hp,by rw [revenue_eq, hp, sum_const, card_univ, nsmul_eq_mul]⟩

variable [Fintype T]

/-- With finite sets of bidders and types, common independent draws, common private values and
finite symmetric feasibility, an anonymous lottery charging each report its average price across
bidders can match the revenue of any Bayesian truthful finite lottery with interim participation. -/
theorem anonymous_fixed (hfin : K.Finite) (hs : Symmetric K) (h : Admissible K D v M) :
    ∃ (N : Mechanism I T A) (p : T → ℝ), Anonymous N ∧ Admissible K D v N ∧
      revenue D N = revenue D M ∧ (∀ s r i, (N.draw s r i).2 = p (r i)) ∧
      (∀ t, p t = (∑ i, payment D M i t) / Fintype.card I) := by
  let := hfin.fintype
  let p := fun t => (∑ i, payment D M i t) / Fintype.card I
  have common (i : I) (t : T) : payment D (symmetrize M) i t = p t :=
    interim_symmetrize D M Prod.snd i t
  obtain ⟨_,h₁,e₁,_⟩ := symmetrization hs h
  obtain ⟨hp,ep⟩ := to_program h₁
  obtain ⟨h₂,e₂⟩ := from_program hp
  obtain ⟨ha,h₃,e₃,_⟩ := symmetrization hs h₂
  refine ⟨symmetrize (implement hp),p,ha,h₃,e₃.trans (e₂.trans (ep.trans e₁)),?_,fun _ => rfl⟩
  intro s r i
  change payment D (symmetrize M) (s.1.symm i) ((r ∘ s.1) (s.1.symm i)) = p (r i)
  rw [common, Function.comp_apply, Equiv.apply_symm_apply]

/-- With finite sets of bidders and types, common independent draws, common private values and a
nonempty finite symmetric feasible set, an anonymous auction with one price list maximizes revenue
among all finite lotteries allowing unrestricted transfers subject to Bayesian truthfulness and
interim participation. -/
theorem exists_anonymous (D : Lottery T) (v : T → A → ℝ)
    (hfin : K.Finite) (hne : K.Nonempty) (hs : Symmetric K) :
    ∃ (M : Mechanism I T A) (p : T → ℝ), Anonymous M ∧ Best K D v M ∧
      (∀ s r i, (M.draw s r i).2 = p (r i)) ∧
      revenue D M = (Fintype.card I : ℝ) * D.expect p := by
  obtain ⟨M,⟨ok,best⟩,_⟩ := exists_best D v hfin hne
  obtain ⟨N,p,ha,hn,he,hp,_⟩ := anonymous_fixed hfin hs ok
  exact ⟨N,p,ha,⟨hn,fun L hL => (best L hL).trans_eq he.symm⟩,hp,(fixed_bill D hp).2⟩

end
end Vohra.AuctionExistence
