module

public import Vohra.DiscreteCases.ZeroScore
public import Vohra.Polymatroid.Anonymous

@[expose] public section

/-! Pages 110–114. The two bidder names and their two possible reports are
both encoded by Bool. The prior and values are those of DiscreteCases.ZeroScore,
so false denotes value 1 and true denotes value 2. -/

namespace Vohra.AnonymousTies
open Finset Function Optimal Optimal.Reserve Border DiscreteCases
noncomputable section

/-- At every profile each bidder either gets the whole object or gets nothing. -/
def Deterministic (x : Rule Bool Bool) : Prop := ∀ r i, x r i = 0 ∨ x r i = 1

/-- The two bidders face the same expected outcome at each own report. -/
def EqualInterim (x : Rule Bool Bool) : Prop := fair.interim x true = fair.interim x false

variable {x p : Rule Bool Bool}

/-- In this independent fair market, invariance under relabeling implies equal interim treatment. -/
theorem anonymous_interim (ha : Anonymous x) : EqualInterim x :=
  congrFun (Polymatroid.common_interim common ha false) true

/-- On either tie an anonymous rule must treat the two bidders identically. -/
theorem equal_on_ties (ha : Anonymous x) (t : Bool) :
    x (fun _ => t) true = x (fun _ => t) false := by
  simpa [relabel, comp_def] using
    congrFun (congrFun (ha (Equiv.swap false true)) (fun _ => t)) false

/-- A feasible deterministic anonymous allocation of one object must withhold it on either tie. -/
theorem withhold (hf : Feasible x) (hd : Deterministic x) (ha : Anonymous x)
    (t i : Bool) : x (fun _ => t) i = 0 := by
  have cap := hf.2 (fun _ => t)
  rw [Fintype.sum_bool, equal_on_ties ha t] at cap
  have zero : x (fun _ => t) false = 0 := by
    rcases hd (fun _ => t) false with h | h
    · exact h
    · linarith
  cases i
  · exact zero
  · exact (equal_on_ties ha t).trans zero

/-- With two independent fair values 1 and 2, interim participation alone caps total expected
revenue at 1 for any feasible deterministic anonymous allocation, even with arbitrary charges. -/
theorem anonymous_bound (hf : Feasible x) (hd : Deterministic x) (ha : Anonymous x)
    (hr : InterimIR fair value x p) : fair.expected p ≤ 1 := by
  have point (r : Bool → Bool) :
      ∑ i, value i (r i) * x r i ≤ if r true = r false then 0 else 2 := by
    split
    · rename_i e
      have eq : r = fun _ => r false := by funext i; cases i <;> simp [e]
      rw [eq]
      simp [withhold hf hd ha]
    · calc
        _ ≤ ∑ i, 2 * x r i := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hf.1 r i)
          cases h : r i <;> norm_num [value]
        _ ≤ 2 := by rw [← mul_sum]; linarith [hf.2 r]
  calc
    _ ≤ fair.weighted value x := by
      rw [Prior.expected_eq, Prior.weighted_eq]
      refine sum_le_sum fun i _ => sum_le_sum fun t _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (hr i t)) (fair.pos i t).le
    _ ≤ ∑ r : Bool → Bool, fair.prob r * (if r true = r false then 0 else 2) :=
      sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (point r) (fair.prob_pos r).le
    _ = 1 := by
      rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp]
      norm_num [Fintype.sum_prod_type, Fintype.sum_bool, fair, half, Prior.prob,
        Fintype.prod_bool, Equiv.boolArrowEquivProd]

/-- At a given report each bidder faces a tie and a different rival report with equal chances. -/
theorem interim_average (x : Rule Bool Bool) (i t : Bool) :
    fair.interim x i t =
      (x (fun _ => t) i + x (fun j => if j = i then t else !t) i) / 2 := by
  unfold Prior.interim offers
  rw [← fair.resample (!i) (fun r => x (update r i t) i)]
  have pair (r : Bool → Bool) (s : Bool) :
      update (update r (!i) s) i t = fun j => if j = i then t else s := by
    funext j
    by_cases h : j = i
    · simp [h]
    · simp [Bool.eq_not_of_ne h]
  simp only [pair, ← sum_mul, fair.prob_sum, one_mul, Fintype.sum_bool]
  cases t <;> simp [fair, half] <;> ring

/-- If high reports have equal interim chances, truthful voluntary revenue is at most 1 plus
either bidder's chance in a high tie, even for randomized allocations. -/
theorem equal_high_bound (hf : Feasible x)
    (same : fair.interim x true true = fair.interim x false true)
    (hb : BIC fair value x p) (hr : InterimIR fair value x p) (i : Bool) :
    fair.expected p ≤ 1 + x (fun _ => true) i := by
  have bound := revenue_bound hb hr
  rw [Prior.weighted_eq, fair_scores] at bound
  simp only [Fintype.sum_bool, vector, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul,
    add_zero] at bound
  change fair.expected p ≤ 1/2 * 2 * fair.interim x true true +
    1/2 * 2 * fair.interim x false true at bound
  have hi : fair.expected p ≤ 2 * fair.interim x i true := by cases i <;> linarith
  rw [interim_average] at hi
  have one (r : Bool → Bool) : x r i ≤ 1 :=
    (single_le_sum (f := x r) (fun j _ => hf.1 r j) (mem_univ i)).trans (hf.2 r)
  linarith [one (fun j => if j = i then true else !true)]

/-- Equal high-report chances alone still cap deterministic revenue at 1 when truth is Bayesian
optimal and participation holds at zero, even if allocations and payments depend on names. -/
theorem interim_bound (hf : Feasible x) (hd : Deterministic x)
    (same : fair.interim x true true = fair.interim x false true)
    (hb : BIC fair value x p) (hr : InterimIR fair value x p) : fair.expected p ≤ 1 := by
  have cap := hf.2 (fun _ => true)
  rw [Fintype.sum_bool] at cap
  rcases hd (fun _ => true) true with h | h
  · linarith [equal_high_bound hf same hb hr true]
  · linarith [equal_high_bound hf same hb hr false]

/-- At revenue 3/2 even equal interim chances for high reports force a fair draw on the high tie
in any feasible Bayesian truthful auction with interim participation. -/
theorem split_required (hf : Feasible x)
    (same : fair.interim x true true = fair.interim x false true)
    (hb : BIC fair value x p) (hr : InterimIR fair value x p)
    (rev : fair.expected p = 3/2) (i : Bool) : x (fun _ => true) i = 1/2 := by
  have cap := hf.2 (fun _ => true)
  rw [Fintype.sum_bool] at cap
  cases i <;> linarith [equal_high_bound hf same hb hr true, equal_high_bound hf same hb hr false]

end
end Vohra.AnonymousTies
