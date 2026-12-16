module

public import Vohra.Correlated.Auction
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Example 13, pp. 112–113. The dummy report is available but has probability
zero. Rows of the interim table are true types, columns are reports. -/

namespace Vohra.Correlated.Example13
open IC Network
attribute [local instance] Network.complete
noncomputable section

abbrev T := Fin 3

def law : T → ℝ := ![0, 1/2, 1/2]

def share (r s : T) : ℝ :=
  if r = 0 then 0 else if s < r then 1 else if r = s then 1/2 else 0

def gross (t r s : T) := (t.val : ℝ) * share r s

def U := interim law gross

def price : T → ℝ := ![0, 1/4, 5/4]

def perBidder (p : T → ℝ) := ∑ t, law t * p t

/-- With two fair positive types and a zero-mass opt-out, the high-report rule with equal positive tie chances is feasible and sells unless both reports are zero. -/
theorem allocation :
    (∀ t, 0 ≤ law t) ∧ (∑ t, law t) = 1 ∧ Feasible share share ∧
      ∀ t s, share t s + share s t = if t = 0 ∧ s = 0 then 0 else 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    fin_cases t <;> norm_num [law]
  · norm_num [law,Fin.sum_univ_three]
  · intro t s
    fin_cases t <;> fin_cases s <;> norm_num [share,Fin.lt_def]
  · intro t s
    fin_cases t <;> fin_cases s <;> norm_num [share,Fin.lt_def]

/-- With fair independent draws from 1 and 2, the printed table of expected gross values has true types down the rows and reports across the columns. -/
theorem table_values :
    U = ![![0,0,0], ![0,1/4,3/4], ![0,1/2,3/2]] := by
  funext t r
  fin_cases t <;> fin_cases r <;>
    norm_num [U,interim,law,gross,share,Fin.sum_univ_three,Fin.lt_def]

def Constraints (p : T → ℝ) : Prop :=
  p 1 - p 0 ≤ 1/4 ∧ p 0 - p 1 ≤ 0 ∧ p 0 - p 2 ≤ 0 ∧
  p 2 - p 0 ≤ 3/2 ∧ p 2 - p 1 ≤ 1 ∧ p 1 - p 2 ≤ -1/2 ∧ p 0 = 0

/-- For two bidders with independent equiprobable values 1 and 2, one object going to the highest
positive report with fair ties and dummy report 0 costing zero on average, the six inequalities in
Example 13 are equivalent to honesty and participation at zero for expected value minus price. -/
theorem constraints_iff (p : T → ℝ) :
    Constraints p ↔ Honest U p ∧ IR U p ∧ p 0 = 0 := by
  rw [table_values]
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩
    refine ⟨?_,?_,g⟩
    · intro t r
      fin_cases t <;> fin_cases r <;> norm_num <;> linarith
    · intro t
      fin_cases t <;> norm_num <;> linarith
  · rintro ⟨h,_,g⟩
    have a := h 1 0
    have b := h 0 1
    have c := h 0 2
    have d := h 2 0
    have e := h 2 1
    have f := h 1 2
    norm_num at a b c d e f
    unfold Constraints
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, g⟩

/-- With a rival equally likely to report 1 or 2 and the highest positive report winning with fair
ties, interim charges 0, 1/4 and 5/4 for reports 0, 1 and 2 make honesty optimal, leave nonnegative
expected payoffs and allow free withdrawal. -/
theorem truthful : Honest U price ∧ IR U price ∧ price 0 = 0 :=
  (constraints_iff _).mp (by norm_num [Constraints,price])

theorem greatest {p : T → ℝ} (h : Honest U p) (e : p 0 = 0) : p ≤ price := by
  have a := h 1 0
  have b := h 2 1
  norm_num [table_values] at a b
  intro t
  fin_cases t <;> norm_num [price] <;> linarith

/-- For the fixed allocation in Example 13 the actual shortest distances from the dummy are 0, 1/4 and 5/4 in report-to-truth order. -/
theorem distances : Network.dist (arc U) 0 = price := by
  have h := honest_iff.mp truthful.1
  obtain ⟨hd,h0,bound⟩ := potential_bounds (connected_complete T) h.noNegative 0
  apply le_antisymm (greatest (honest_iff.mpr hd) h0)
  intro t
  simpa only [truthful.2.2, sub_zero] using (bound price h t).2

/-- The two successive edges from zero realize the shortest distance to type two, while the direct edge costs 3/2. -/
theorem tree : arc U 0 1 = Network.dist (arc U) 0 1 ∧
    arc U 0 1 + arc U 1 2 = Network.dist (arc U) 0 2 ∧ arc U 0 2 = 3/2 := by
  rw [distances]
  norm_num [arc,table_values,price]

theorem perBidder_eq (p : T → ℝ) : perBidder p = (p 1 + p 2)/2 := by
  norm_num [perBidder,law,Fin.sum_univ_three]
  ring

/-- Low-type participation and the high type's comparison with claiming one already bound per-bidder revenue by 3/4, with equality only at the two printed prices. -/
theorem upper (p : T → ℝ) (ir : 0 ≤ U 1 1 - p 1)
    (ic : U 2 1 - p 1 ≤ U 2 2 - p 2) :
    perBidder p ≤ 3/4 ∧ (perBidder p = 3/4 ↔ p 1 = 1/4 ∧ p 2 = 5/4) := by
  norm_num [table_values] at ir ic
  rw [perBidder_eq]
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨a,b⟩
    linarith

/-- When two bidders independently value one object at 1 or 2 with equal chances and the highest
positive report wins with fair ties, unrestricted contingent charges making honesty and
participation at zero optimal for expected value minus price and charging dummy report 0 nothing on
average earn at most 3/4 per bidder, with equality exactly at expected prices 1/4 and 5/4 (Example
13). -/
theorem optimum (p : T → T → ℝ) (ic : Bayesian law gross p)
    (ir : IR U (expectedPay law p)) (zero : expectedPay law p 0 = 0) :
    perBidder (expectedPay law p) ≤ 3/4 ∧
      (perBidder (expectedPay law p) = 3/4 ↔ expectedPay law p = price) := by
  have h : Honest U (expectedPay law p) := (bayesian_interim _ _ _).mp ic
  obtain ⟨le,eq⟩ := upper _ (ir 1) (h 2 1)
  refine ⟨le,eq.trans ?_⟩
  constructor
  · rintro ⟨a,b⟩
    funext t
    fin_cases t <;> first | exact zero | exact a | exact b
  · intro e
    norm_num [e,price]

/-- A charge conditional on both reports, averaged over any tie lottery. -/
def charge : T → T → ℝ := ![![0,0,0], ![1,1/2,0], ![1,3/2,1]]

/-- For two risk-neutral bidders with independent equiprobable private values 1 and 2, awarding one
object to the highest positive report with fair ties admits charges depending on both reports that
average 0, 1/4 and 5/4 for reports 0, 1 and 2 and make honest participation optimal for value minus
payment against every rival report, including opt-out (Example 13). -/
theorem implementation :
    Feasible share share ∧ expectedPay law charge = price ∧ Bayesian law gross charge ∧
      (∀ s, Honest (fun t r => gross t r s) (fun r => charge r s)) ∧
      (∀ s, IR (fun t r => gross t r s) (fun r => charge r s)) := by
  have eq : expectedPay law charge = price := by
    funext t
    fin_cases t <;> norm_num [expectedPay,law,charge,price,Fin.sum_univ_three]
  refine ⟨allocation.2.2.1,eq,(bayesian_interim _ _ _).mpr ?_,?_,?_⟩
  · rw [eq]
    exact truthful.1
  · intro s t r
    fin_cases s <;> fin_cases t <;> fin_cases r <;>
      norm_num [gross,share,charge,Fin.lt_def]
  · intro s t
    fin_cases s <;> fin_cases t <;> norm_num [gross,share,charge,Fin.lt_def]

/-- When two bidders independently value one object at 1 or 2 with equal chances, the highest
positive report wins with fair ties and expected charges are 0, 1/4 and 5/4 for reports 0, 1 and 2,
truthful expected net payoffs are 0 and 1/4 for the real types, revenue is 3/4 per bidder or 3/2
total and expected gross value totals 7/4. -/
theorem numbers :
    U 1 1 - price 1 = 0 ∧ U 2 2 - price 2 = 1/4 ∧
      perBidder price = 3/4 ∧ 2 * perBidder price = 3/2 ∧
      2 * perBidder (fun t => U t t) = 7/4 := by
  norm_num [perBidder_eq,table_values,price]

/-- Charging the interim price unconditionally in Example 13 makes a losing type one lose 1/4 against type two and strictly prefer opting out in that state. -/
theorem flat_charge_fails :
    gross 1 1 2 - price 1 = -1/4 ∧ gross 1 1 2 - price 1 < gross 1 0 2 - price 0 := by
  norm_num [gross,share,price,Fin.lt_def]

end
end Vohra.Correlated.Example13
