module

public import Vohra.AuctionExistence.Linear

@[expose] public section

/-! A constant allocation and a sufficiently low common charge give primal
feasibility even for negative values. A finite bound on the rule coefficients
gives dual feasibility. Strong duality then gives an actual maximizing auction. -/

namespace Vohra.AuctionExistence
open SymmetryLaw Finset
open scoped Classical
noncomputable section

variable {I T A : Type} [Fintype I] [DecidableEq I]

/-- A best auction is admissible and earns at least as much as any admissible finite lottery. -/
def Best (K : Set (I → A)) (D : Lottery T) (v : T → A → ℝ) (M : Mechanism I T A) : Prop :=
  Admissible K D v M ∧ ∀ N, Admissible K D v N → revenue D N ≤ revenue D M

variable [Fintype T] {K : Set (I → A)} [Fintype K] (D : Lottery T) (v : T → A → ℝ)

/-- With finite sets of bidders and types and a nonempty finite feasible set, a constant allocation
and a sufficiently low flat price satisfy the auction program even for signed private values. -/
theorem program_nonempty (hne : K.Nonempty) :
    ∃ x b, Program K D v x (fun _ _ => b) := by
  let k : K := ⟨hne.choose,hne.choose_spec⟩
  let a : Plan T K := fun _ => k
  let x : Plan T K → ℝ := fun u => if u = a then 1 else 0
  obtain ⟨b,hb⟩ := (Set.finite_range fun it : I × T => v it.2 (k.val it.1)).bddBelow
  have hm (i : I) (t r : T) : mixed D v x i t r = v t (k.val i) := by
    simp [mixed, x, mul_ite, coefficient, atReport, a, ← sum_mul, Optimal.Prior.prob_sum]
  refine ⟨x,b,?_,?_,?_,?_⟩
  · intro u
    change 0 ≤ x u
    unfold x
    split <;> norm_num
  · simp [x]
  · intro i t r
    rw [hm,hm]
  · intro i t
    rw [hm]
    exact sub_nonneg.mpr (hb ⟨(i,t),rfl⟩)

/-- With finite sets of bidders and types, common independent draws and arbitrary private values on
a nonempty finite feasible set, the auction linear program has a feasible point. -/
theorem primal_ready (hne : K.Nonempty) :
    ∃ z, LP.Primal (matrix K D v) limits z := by
  obtain ⟨x,b,h⟩ := program_nonempty D v hne
  exact ⟨_,(encode_iff D v x (fun _ _ => b)).1.mpr h⟩

omit [Fintype T] in
private theorem payoff_cost (K : Set (I → A)) (k : I × T) :
    returns K D v (.inr k) ≤ 0 := by
  apply sum_nonpos
  intro i _
  apply sum_nonpos
  intro s _
  apply mul_nonpos_of_nonneg_of_nonpos (D.pos s).le
  simp only [priceRow, Pi.sub_apply, grossRow, payoffRow]
  split <;> norm_num

/-- With common independent draws on finite sets of bidders, types and feasible allocations, a
finite upper bound on the rule coefficients gives feasible dual prices even for signed private
values. -/
theorem dual_ready (K : Set (I → A)) [Fintype K] :
    ∃ y, LP.Dual (matrix K D v) (returns K D v) y := by
  obtain ⟨b,hb⟩ := (Set.finite_range fun a : Plan T K => returns K D v (.inl a)).bddAbove
  let y : Row I T → ℝ := fun r => if r = .inl true then max b 0 else 0
  refine ⟨y,?_,?_⟩
  · intro r
    change 0 ≤ y r
    unfold y
    split
    · exact le_max_right _ _
    · exact le_rfl
  · intro j
    have e : ∑ r, y r * matrix K D v r j = max b 0 * totalRow j := by
      simp [y, ite_mul, matrix]
    rw [e]
    rcases j with a | k
    · rw [totalRow,mul_one]
      exact (hb ⟨a,rfl⟩).trans (le_max_left _ _)
    · rw [totalRow,mul_zero]
      exact payoff_cost D v K k

/-- With common independent draws and private values on finite sets of bidders, types and feasible
allocations, each feasible dual vector bounds revenue from every finite lottery satisfying Bayesian
truthfulness and interim participation. -/
theorem dual_upper {y : Row I T → ℝ} (hy : LP.Dual (matrix K D v) (returns K D v) y)
    {M : Mechanism I T A} (h : Admissible K D v M) : revenue D M ≤ LP.dot limits y := by
  obtain ⟨z,hz,he⟩ := (linear_iff D v K _).mp ⟨M,h,rfl⟩
  exact he.symm.trans_le (LP.weak hz hy)

/-- Under common independent draws on finite sets of bidders and types with arbitrary private values
and a nonempty finite feasible set, a Bayesian truthful optimum with interim participation attains a
matching dual bound using fixed report prices and no more draws than there are feasible allocation
rules. -/
theorem certified (hne : K.Nonempty) :
    ∃ (M : Mechanism I T A) (y : Row I T → ℝ), Best K D v M ∧
      LP.Dual (matrix K D v) (returns K D v) y ∧ revenue D M = LP.dot limits y ∧
      Fintype.card M.Seed ≤ Fintype.card (Plan T K) ∧
      ∀ s r i, (M.draw s r i).2 = payment D M i (r i) := by
  obtain ⟨z,y,hz,hy,eq⟩ := LP.strong (primal_ready D v hne) (dual_ready D v K)
  have h := (primal_iff D v z).mp hz
  obtain ⟨ok,he⟩ := from_program h
  have rev : revenue D (implement h) = LP.dot limits y :=
    he.trans ((dot_returns D v z).symm.trans eq)
  refine ⟨implement h,y,⟨ok,fun _ hN => (dual_upper D v hy hN).trans_eq rev.symm⟩,
    hy,rev,?_,?_⟩
  · exact Fintype.card_le_of_injective (fun s : {a // 0 < shares z a} => s.val) Subtype.val_injective
  · rw [implement_payment]
    exact (implement_draw h).2

omit [Fintype K] in
/-- With finite sets of bidders and types, common independent draws and arbitrary real private
values on a nonempty finite feasible set, a Bayesian truthful auction with interim participation and
fixed prices by bidder and report maximizes revenue among all such finite lotteries even with
unrestricted contingent charges. -/
theorem exists_best (hfin : K.Finite) (hne : K.Nonempty) :
    ∃ M, Best K D v M ∧ ∀ s r i, (M.draw s r i).2 = payment D M i (r i) := by
  let := hfin.fintype
  obtain ⟨M,_,h,_,_,_,hp⟩ := certified D v hne
  exact ⟨M,h,hp⟩

end
end Vohra.AuctionExistence
