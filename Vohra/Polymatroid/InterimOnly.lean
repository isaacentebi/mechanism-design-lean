module

public import Vohra.Polymatroid.Anonymous

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal Function
noncomputable section

/-- For two bidders with independent equiprobable private values 1 and 2 who maximize expected value
minus payment, sharing one object equally for free only on matching reports is Bayesian truthful and
voluntary at zero but admits no payments making honesty dominant, while giving each a free 1/4
chance at every profile makes honesty dominant with the same interim outcomes. -/
theorem interim_only :
    let F : Prior Bool Bool := ⟨fun _ _ => 1/2, fun _ _ => by norm_num,
      fun _ => by norm_num [Fintype.sum_bool]⟩
    let v : Bool → Bool → ℝ := fun _ t => if t then 2 else 1
    let x : Rule Bool Bool := fun r _ => if r true = r false then 1/2 else 0
    let y : Rule Bool Bool := fun _ _ => 1/4
    Feasible x ∧ Anonymous x ∧ BIC F v x 0 ∧ InterimIR F v x 0 ∧
      (¬∃ p, Dominant v x p) ∧ Feasible y ∧ Dominant v y 0 ∧ F.interim y = F.interim x := by
  intro F v x y
  have chance (i t : Bool) : F.interim x i t = 1/4 := by
    rw [Prior.interim, ← (Equiv.boolArrowEquivProd Bool).symm.sum_comp]
    cases i <;> cases t <;>
      norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Prior.prob, Fintype.prod_bool, F,
        x, offers, Equiv.boolArrowEquivProd, update]
  have free (i t : Bool) : F.interim 0 i t = 0 := by simp [Prior.interim, offers]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro r j
    unfold x
    split <;> norm_num
  · intro r
    rw [Fintype.sum_bool]
    unfold x
    split <;> norm_num
  · intro e
    funext r i
    have same (z : Bool → Bool) (h : z true = z false) (j k : Bool) : z j = z k := by
      cases j <;> cases k <;> simp [h]
    have eq : (r ∘ e) true = (r ∘ e) false ↔ r true = r false := by
      refine ⟨fun h => ?_, fun h => same r h _ _⟩
      simpa using same (r ∘ e) h (e.symm true) (e.symm false)
    exact if_congr eq rfl rfl
  · intro i t s
    simp [IC.table, linear, chance, free]
  · intro i t
    cases t <;> norm_num [IC.table, linear, chance, free, v]
  · rintro ⟨p, dom⟩
    have lo := dom false (fun _ => false) false true
    have hi := dom false (fun _ => false) true false
    norm_num [IC.table, linear, offers, v, x, update] at lo hi
    linarith
  · intro r j
    norm_num [y]
  · intro r
    norm_num [y]
  · intro i r t s
    simp [IC.table, linear, offers, y]
  · funext i t
    rw [chance]
    simp only [Prior.interim, offers, y, ← sum_mul, F.prob_sum, one_mul]

end
end Vohra.Polymatroid
