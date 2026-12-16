module

public import Vohra.Exchange.Auction
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Two independent problems with the displayed bound on p. 140.
The first two bidders draw high with probability one half. The third
draws high with probability three quarters. -/

namespace Vohra.Exchange.ThreeBidders
open Finset Optimal Border
noncomputable section

def law : Prior (Fin 3) (Fin 2) where
  mass i t := if i = 2 then (if t = 0 then 1/4 else 3/4) else 1/2
  pos i t := by split_ifs <;> norm_num
  total i := by
    by_cases h : i = 2 <;> norm_num [Fin.sum_univ_two, h]

def first (i : Fin 3) (_ : Fin 2) : ℝ := if i = 0 then 1 else 0

def promise (i : Fin 3) (t : Fin 2) : ℝ :=
  if i = 2 then 0 else if t = 0 then 0 else 7/8

/-- With one object and three independent bidders whose high types have probabilities 1/2, 1/2 and
3/4 and whose other types are low, always serving the first bidder is feasible and monotone but
the printed test counts types at the high cutoff as missing it and bounds a promised 1/2 by zero. -/
theorem inclusive_cdf_fails :
    Reduced law first ∧ (∀ i, Monotone (first i)) ∧
    (∑ i, mass (law.mass i) (first i) (tail 1)) = 1/2 ∧
    1 - (∏ i, ∑ t with t ≤ (1 : Fin 2), law.mass i t) = 0 := by
  let x : Rule (Fin 3) (Fin 2) := fun _ i => if i = 0 then 1 else 0
  refine ⟨⟨x, ⟨?_, ?_⟩, ?_⟩, fun _ => monotone_const, ?_, ?_⟩
  · intro r i
    unfold x
    split <;> simp
  · intro r
    simp [x]
  · funext i t
    simp [Prior.interim, offers, x, first, law.prob_sum]
  · simp only [Fin.sum_univ_three, mass, tail, sum_filter, Fin.sum_univ_two]
    norm_num [law, first]
  · simp only [Fin.prod_univ_three, sum_filter, Fin.sum_univ_two]
    norm_num [law]

private theorem tail_mass (i : Fin 3) (r : Fin 2) :
    mass (law.mass i) (promise i) (tail r) = if i = 2 then 0 else 7/16 := by
  by_cases e : i = 2
  · simp [e, mass, promise]
  simp only [mass, tail, sum_filter, Fin.sum_univ_two]
  fin_cases r <;> norm_num [law, promise, e]

private theorem misses (i : Fin 3) (r : Fin 2) :
    outside (law.mass i) (tail r) ≤ 1/2 := by
  rw [outside_tail, sum_filter, Fin.sum_univ_two]
  by_cases e : i = 2 <;> fin_cases r <;> norm_num [e, law]

/-- With one object and three independent bidders whose high types have probabilities 1/2, 1/2 and
3/4 and whose other types are low, promising a 7/8 chance only to each of the first two bidders
when high passes every nonempty inclusive upper-tail test yet requires 7/8 expected wins on an
event of probability 3/4. -/
theorem empty_tail_needed :
    (∀ i t, 0 ≤ promise i t ∧ promise i t ≤ 1) ∧ (∀ i, Monotone (promise i)) ∧
    (∀ r : Fin 3 → Fin 2, ∑ i, mass (law.mass i) (promise i) (tail (r i)) ≤
      1 - ∏ i, outside (law.mass i) (tail (r i))) ∧ ¬Reduced law promise := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i t
    unfold promise
    split_ifs <;> norm_num
  · intro i t s h
    by_cases e : i = 2
    · simp [promise, e]
    fin_cases t <;> fin_cases s <;> norm_num at h <;> norm_num [promise, e]
  · intro r
    have le : (∏ i, outside (law.mass i) (tail (r i))) ≤ ∏ _ : Fin 3, (1/2 : ℝ) :=
      prod_le_prod₀ (fun i _ => sum_nonneg fun t _ => (law.pos i t).le) (fun i _ => misses i (r i))
    apply le_trans _ (sub_le_sub_left le 1)
    norm_num [tail_mass, Fin.sum_univ_three]
  · intro h
    let s : Fin 3 → Finset (Fin 2) := fun i => if i = 2 then ∅ else {1}
    have k := (independent_iff.mp h).2 s
    have e : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    norm_num [s, Fin.sum_univ_three, Fin.prod_univ_three, mass, outside, e, law, promise,
      Fin.sum_univ_two] at k

end
end Vohra.Exchange.ThreeBidders
