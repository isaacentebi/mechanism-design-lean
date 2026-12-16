module

public import Vohra.Correlated.Auction
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! A correlated common prior where all conditional rows differ but the first
is the midpoint of the other two. Whether that obstructs extraction depends
on which value the first type has. -/

namespace Vohra.Correlated.Mixture
open Finset
noncomputable section

abbrev T := Fin 3

def prior : Joint T T where
  mass := ![![1/9,1/9,1/9], ![1/9,1/6,1/18], ![1/9,1/18,1/6]]
  nonneg t s := by fin_cases t <;> fin_cases s <;> norm_num
  total := by norm_num [Fin.sum_univ_three]
  rows t := by fin_cases t <;> norm_num [Fin.sum_univ_three]
  cols s := by fin_cases s <;> norm_num [Fin.sum_univ_three]

theorem symmetric : prior.swap = prior := by
  apply prior.swap_eq
  intro t s
  fin_cases t <;> fin_cases s <;> rfl

theorem rows :
    prior.belief.prob = ![![1/3,1/3,1/3], ![1/3,1/2,1/6], ![1/3,1/6,1/2]] := by
  funext t s
  fin_cases t <;> fin_cases s <;>
    norm_num [Joint.belief,Joint.marginal,prior,Fin.sum_univ_three]

/-- Under the specified symmetric three-type prior, type 0’s conditional distribution of the rival’s
type is the equal mixture of the conditional distributions for types 1 and 2. -/
theorem midpoint : prior.belief.Mixes 0 ![0,1/2,1/2] := by
  refine ⟨?_,rfl,?_⟩
  · intro t
    change 0 ≤ (![0,1/2,1/2] : T → ℝ) t
    fin_cases t <;> norm_num
  · intro s
    rw [rows]
    fin_cases s <;> norm_num [Fin.sum_univ_three]

/-- An exchangeable full-support three-type prior can have distinct conditional laws at every type yet fail the cone condition because one row is the midpoint of two others. -/
theorem distinct_insufficient :
    prior.swap = prior ∧ (∀ t s, 0 < prior.mass t s) ∧
      Function.Injective prior.belief.prob ∧ ¬ prior.belief.Cone := by
  refine ⟨symmetric, ?_, ?_, fun h => h _ _ midpoint⟩
  · intro t s
    fin_cases t <;> fin_cases s <;> norm_num [prior]
  · intro t s eq
    have e := congrFun eq 1
    rw [rows] at e
    fin_cases t <;> fin_cases s <;> first | rfl | norm_num at e

theorem only_midpoint {r : T} {w : T → ℝ} (h : prior.belief.Mixes r w) : r = 0 := by
  have mass := h.mass
  obtain ⟨nn,zero,row⟩ := h
  have e := row 1
  rw [rows] at e
  have a : 0 ≤ w 0 := nn 0
  have b : 0 ≤ w 1 := nn 1
  have c : 0 ≤ w 2 := nn 2
  fin_cases r <;> norm_num [Fin.sum_univ_three] at mass e zero ⊢ <;> linarith

def low : T → ℝ := ![1,2,3]
def score : T → ℝ := ![0,2,3]

-- A low bidder never wins. Higher values win with equal tie chances.
def sale : T → T → ℝ := ![![0,0,0], ![1,1/2,0], ![1,1,1/2]]

private theorem virtual_bound {x p : T → T → ℝ}
    (nn : ∀ t s, 0 ≤ x t s)
    (ic : prior.belief.BIC (linear low x) p)
    (ir : prior.belief.IR (linear low x) p) :
    prior.average p ≤ prior.average (fun t s => score t * x t s) := by
  have a := ic 1 0
  have b := ic 2 0
  have c := ir 0
  norm_num [Beliefs.payoff,Beliefs.mean,rows,low,linear,Fin.sum_univ_three] at a b c
  norm_num [Joint.average,prior,score,Fin.sum_univ_three]
  linarith [nn 0 0, nn 0 1, nn 0 2]

/-- For two bidders maximizing expected private value minus payment with values (1,2,3) and joint
probability rows (2,2,2), (2,3,1), (2,1,3) divided by 18, every Bayesian truthful one-object lottery
with unrestricted contingent charges, optional withholding and interim participation at zero earns
at most 41/18, below the full-information benchmark of 43/18. -/
theorem strict_bound {x y p q : T → T → ℝ} (h : prior.Admissible low low x y p q) :
    prior.revenue p q ≤ 41/18 ∧ (41:ℝ)/18 < prior.benchmark low low := by
  have left := virtual_bound (fun t s => (h.feasible t s).1) h.firstIC h.firstIR
  have ic := h.secondIC
  have ir := h.secondIR
  rw [symmetric] at ic ir
  have right := virtual_bound (fun s t => (h.feasible t s).2.1) ic ir
  have bound : prior.revenue p q ≤ prior.welfare score score x y := by
    unfold Joint.welfare Joint.revenue
    rw [symmetric]
    exact add_le_add left right
  refine ⟨(bound.trans (prior.welfare_bound score score h.feasible).1).trans_eq ?_,?_⟩
  · norm_num [Joint.benchmark,Joint.average,best,prior,score,Fin.sum_univ_three,max_def]
  · norm_num [Joint.benchmark,Joint.average,best,prior,low,Fin.sum_univ_three,max_def]

/-- For two bidders maximizing expected private value minus payment with values (1,2,3) and joint
probability rows (2,2,2), (2,3,1), (2,1,3) divided by 18, withholding one object in a low tie and
otherwise favoring the highest report with fair ties earns the Bayesian truthful maximum 41/18 with
unrestricted contingent charges and zero interim payoffs, below the full-information benchmark of
43/18. -/
theorem optimum :
    prior.benchmark low low = 43/18 ∧
    ∃ p, prior.Admissible low low sale sale p p ∧
      prior.belief.ZeroRent (linear low sale) p ∧ prior.revenue p p = 41/18 ∧
      ∀ a b c d, prior.Admissible low low a b c d → prior.revenue c d ≤ prior.revenue p p := by
  have ok : Feasible sale sale := by
    intro t s
    fin_cases t <;> fin_cases s <;> norm_num [sale]
  have possible : ∃ p, prior.belief.Extracts (linear low sale) p := by
    apply (Beliefs.extraction_iff _ _).mpr
    intro r w h
    obtain rfl := only_midpoint h
    norm_num [Beliefs.mean,linear,sale,Fin.sum_univ_three]
  obtain ⟨p,hp⟩ := possible
  have ir : prior.swap.belief.IR (linear low sale) p := by rw [symmetric]; exact hp.ir
  have zero : prior.swap.belief.ZeroRent (linear low sale) p := by rw [symmetric]; exact hp.zero
  have rev : prior.revenue p p = 41/18 := by
    rw [(Joint.revenue_bound hp.ir ir).2.mpr ⟨hp.zero,zero⟩,Joint.welfare,Joint.revenue_eq]
    norm_num [Joint.average,prior,low,sale,Fin.sum_univ_three]
  refine ⟨?_,p,⟨ok,hp.bic,hp.ir,by rw [symmetric]; exact hp.bic,ir⟩,hp.zero,rev,?_⟩
  · norm_num [Joint.benchmark,Joint.average,best,prior,low,Fin.sum_univ_three,max_def]
  · intro _ _ _ _ h
    exact (strict_bound h).1.trans_eq rev.symm

def high : T → ℝ := ![3,1,2]

/-- For two bidders with private values (3,1,2) and joint probability rows (2,2,2), (2,3,1), (2,1,3)
divided by 18, the highest type’s beliefs are the average of the others but every table of winning
probabilities admits unrestricted contingent charges making honesty optimal at zero expected value
minus payment for each type. -/
theorem cone_not_necessary :
    ¬ prior.belief.Cone ∧
    ∀ x : T → T → ℝ, (∀ r s, 0 ≤ x r s ∧ x r s ≤ 1) →
      ∃ p, prior.belief.Extracts (linear high x) p := by
  refine ⟨distinct_insufficient.2.2.2, (Beliefs.all_allocations_iff _ _).mpr ?_⟩
  intro r w h s
  obtain rfl := only_midpoint h
  rw [← h.2.2 s,sum_mul]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (h.1 t) (prior.belief.nonneg t s))
  fin_cases t <;> norm_num [high]

end
end Vohra.Correlated.Mixture
