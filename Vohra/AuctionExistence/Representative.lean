module

public import Vohra.AuctionExistence.Anonymous

@[expose] public section

/-! The representative-bidder version of OAP on pages 112–113.
Before drawing a feasible rule, randomly assign the bidder names to its
roles. One table of expected values and one price list then suffice. -/

namespace Vohra.AuctionExistence
open SymmetryLaw Finset
open scoped Classical
noncomputable section

variable {I T A : Type} [Fintype I] [DecidableEq I] [Fintype T]

/-- Expected value of each true type and report, averaged uniformly over bidder roles. -/
def representative {K : Set (I → A)} [Fintype K] (D : Lottery T) (v : T → A → ℝ)
    (x : Plan T K → ℝ) : IC.Table T ℝ :=
  fun t r => (∑ i, mixed D v x i t r) / Fintype.card I

/-- OAP uses a single price per type and tests a representative bidder's expected utility. -/
structure OAP (K : Set (I → A)) [Fintype K] (D : Lottery T) (v : T → A → ℝ)
    (x : Plan T K → ℝ) (p : T → ℝ) : Prop where
  nonneg : 0 ≤ x
  total : ∑ a, x a = 1
  truthful : IC.Honest (representative D v x) p
  voluntary : IC.IR (representative D v x) p

variable {K : Set (I → A)} [Fintype K] {D : Lottery T} {v : T → A → ℝ}
  {M : Mechanism I T A} {x : Plan T K → ℝ} {p : T → ℝ}

private theorem gross_average (D : Lottery T) (v : T → A → ℝ)
    (h : gross D v M = mixed D v x) (i : I) :
    gross D v (symmetrize M) i = representative D v x := by
  funext t r
  rw [gross, interim_symmetrize]
  change (∑ j, gross D v M j t r) / Fintype.card I = _
  rw [h]
  rfl

/-- With finitely many bidders, common independent draws on finite types, common private values and
finite symmetric feasibility, shuffling a Bayesian truthful finite lottery with interim
participation yields a feasible representative program point whose expected charge equals the
original revenue per bidder. -/
theorem to_oap (hs : Symmetric K) (h : Admissible K D v M) (i : I) :
    OAP K D v (weights h.feasible) (payment D (symmetrize M) i) ∧
    D.expect (payment D (symmetrize M) i) = revenue D M / Fintype.card I := by
  obtain ⟨ha,hv,he,_⟩ := symmetrization hs h
  have g := gross_average D v (mixed_weights h.feasible D v).symm i
  refine ⟨⟨weights_nonneg _,weights_total _,g ▸ hv.truthful i,g ▸ hv.voluntary i⟩,?_⟩
  rw [← ha.per_capita D i, he]

/-- With finitely many bidders, common independent draws on finite types, common private values and
finite symmetric feasibility, each feasible representative program point yields an anonymous lottery
with Bayesian truthfulness, interim participation, the stated price list and total revenue equal to
bidder count times the objective. -/
theorem from_oap (hs : Symmetric K) (h : OAP K D v x p) :
    ∃ M, Anonymous M ∧ Admissible K D v M ∧ (∀ s r i, (M.draw s r i).2 = p (r i)) ∧
      revenue D M = (Fintype.card I : ℝ) * D.expect p := by
  let L := sample h.nonneg h.total (fun _ => p)
  have f : Feasible K L := fun s r => (s.val r).property
  have prices : ∀ s r i, ((symmetrize L).draw s r i).2 = p (r i) := by
    intro s r i
    change p ((r ∘ s.1) (s.1.symm i)) = p (r i)
    rw [Function.comp_apply, Equiv.apply_symm_apply]
  obtain ⟨hp,he⟩ := fixed_bill D prices
  have g (i : I) : gross D v (symmetrize L) i = representative D v x :=
    gross_average D v (sample_gross D v h.nonneg h.total (fun _ => p)) i
  refine ⟨_,symmetrize_anonymous L,⟨symmetrize_feasible hs f,?_,?_⟩,prices,he⟩
  · intro i
    rw [g, hp]
    exact h.truthful
  · intro i
    rw [g, hp]
    exact h.voluntary

variable [Nonempty I]

/-- With a positive finite bidder count, common independent draws on finite types, common private
values and finite symmetric feasibility, the representative program attains exactly the revenues per
bidder of finite lotteries satisfying Bayesian truthfulness and interim participation. -/
theorem oap_iff (hs : Symmetric K) (D : Lottery T) (v : T → A → ℝ) (b : ℝ) :
    (∃ M, Admissible K D v M ∧ revenue D M / Fintype.card I = b) ↔
      ∃ x p, OAP K D v x p ∧ D.expect p = b := by
  constructor
  · rintro ⟨M,h,rfl⟩
    exact ⟨_,_,to_oap hs h (Classical.arbitrary I)⟩
  · rintro ⟨x,p,h,rfl⟩
    obtain ⟨M,_,ok,_,he⟩ := from_oap hs h
    have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact ⟨M,ok,by rw [he,mul_div_cancel_left₀ _ pos.ne']⟩

/-- With a positive finite bidder count, common independent draws on finite types, common private
values and a nonempty finite symmetric feasible set, the representative program attains its maximum
and an anonymous auction using its single price list maximizes total revenue among all finite
lotteries satisfying Bayesian truthfulness and interim participation. -/
theorem oap_optimum (hs : Symmetric K) (hne : K.Nonempty) (D : Lottery T) (v : T → A → ℝ) :
    ∃ x p M, OAP K D v x p ∧ (∀ y q, OAP K D v y q → D.expect q ≤ D.expect p) ∧
      Anonymous M ∧ Best K D v M ∧ (∀ s r i, (M.draw s r i).2 = p (r i)) ∧
      D.expect p = revenue D M / Fintype.card I := by
  obtain ⟨L,_,⟨hl,top⟩,_,_,_⟩ := certified D v hne
  obtain ⟨x,p,h,eq⟩ := (oap_iff hs D v _).mp ⟨L,hl,rfl⟩
  obtain ⟨M,ha,ok,prices,rev⟩ := from_oap hs h
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have tie : revenue D M = revenue D L := by
    rw [rev, eq, mul_div_cancel₀ _ pos.ne']
  refine ⟨x,p,M,h,?_,ha,⟨ok,fun N hN => (top N hN).trans_eq tie.symm⟩,prices,by rw [tie,eq]⟩
  intro y q hq
  obtain ⟨N,hn,en⟩ := (oap_iff hs D v _).mpr ⟨y,q,hq,rfl⟩
  rw [← en, eq]
  exact div_le_div_of_nonneg_right (top N hn) pos.le

end
end Vohra.AuctionExistence
