module

public import Vohra.FiniteBargain.Comparison

@[expose] public section

/-! Two overlapping finite markets from the support convention of
section 6.4.1. Both sides have exactly the same private numbers. -/

namespace Vohra.FiniteBargain.Grid
open Exchange
noncomputable section

/-- With independent uniform costs and values in {1,2}, trading only on strict gains at a price of 3/2 is efficient, exactly balanced, dominant-strategy truthful and voluntary at every profile. -/
theorem two_possible :
    let z : Sheet (Fin 2) (Fin 2) := fun s b => (3/2) * strict 2 s b
    Efficient (cost 2) (value 2) (strict 2) ∧
    Truthful (cost 2) (value 2) (strict 2) (strict 2) (-z) z ∧
    Voluntary (cost 2) (value 2) (strict 2) (strict 2) (-z) z ∧
    Bayesian (uniform 2) (uniform 2) (cost 2) (value 2) (strict 2) (strict 2) (-z) z ∧
    Participation (uniform 2) (uniform 2) (cost 2) (value 2) (strict 2) (strict 2) (-z) z ∧
    (∀ s b, (-z) s b + z s b = 0) ∧ revenue (uniform 2) (uniform 2) (-z) z = 0 := by
  intro z
  have e : z = payment 2 := by
    funext s b
    dsimp [z]
    rw [strict_eq,payment,twicePrice]
    split <;> norm_num
  rw [e]
  have hi := payment_voluntary 2 (by decide)
  exact ⟨strict_efficient _ _,payment_dominant 2 (by decide),hi,payment_bayesian 2 (by decide),
    hi.participation _ _,transfer_balances _ _ _⟩

/-- For independent uniform costs and values from 1 through 6, the least expected subsidy among efficient Bayesian truthful interim-voluntary rules is exactly 5/36, allowing any tie policy and signed transfers. -/
theorem six_minimum_subsidy :
    IsLeast {d : ℝ | ∃ x p q, Efficient (cost 6) (value 6) x ∧
      Bayesian (uniform 6) (uniform 6) (cost 6) (value 6) x x p q ∧
      Participation (uniform 6) (uniform 6) (cost 6) (value 6) x x p q ∧
      d = -revenue (uniform 6) (uniform 6) p q} (5/36) := by
  obtain ⟨⟨x,p,q,hx,ht,hi,e⟩,bound⟩ := maximum 6
  norm_num at e
  refine ⟨⟨x,p,q,hx,ht,hi,by linarith⟩,?_⟩
  rintro _ ⟨y,r,t,hy,hb,hv,rfl⟩
  have le := bound (a := revenue (uniform 6) (uniform 6) r t) ⟨y,r,t,hy,hb,hv,rfl⟩
  norm_num at le
  linarith

/-- Page 3 has a finite impossibility example with identical uniform supports from 1 to 6, where efficient Bayesian truthful interim-voluntary trade cannot be financed even in expectation. -/
theorem six_impossible :
    ¬ ∃ x p q, Efficient (cost 6) (value 6) x ∧
      Bayesian (uniform 6) (uniform 6) (cost 6) (value 6) x x p q ∧
      Participation (uniform 6) (uniform 6) (cost 6) (value 6) x x p q ∧
      0 ≤ revenue (uniform 6) (uniform 6) p q := by
  rintro ⟨x,p,q,hx,ht,hi,hr⟩
  have le : 6 ≤ 5 := (funding_iff 6).mp ⟨x,hx,hx.feasible,p,q,ht,hi,hr⟩
  omega

end
end Vohra.FiniteBargain.Grid
