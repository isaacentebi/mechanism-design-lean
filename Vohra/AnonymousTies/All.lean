module

public import Vohra.AnonymousTies.Auctions

@[expose] public section

/-! We compare equal interim outcomes on page 111 with invariance under
relabeling at every profile on page 114. -/

namespace Vohra.AnonymousTies
open Optimal Border DiscreteCases
open Optimal.Reserve (value)
noncomputable section

/-- The first bidder wins on equal reports and the other wins on different reports. -/
def byMatch : Rule Bool Bool := fun r i => if i = (r true == r false) then 1 else 0

/-- Each bidder wins with probability one half at either report even though one bidder wins all ties. -/
theorem match_chance (i t : Bool) : fair.interim byMatch i t = 1/2 := by
  rw [interim_average]
  cases i <;> cases t <;> norm_num [byMatch]

/-- Awarding equal reports to one bidder and different reports to the other at a winner's price
of 1 is deterministic, feasible, Bayesian truthful and voluntary with equal interim chances and
charges and total revenue 1, yet the allocation depends on names. -/
theorem equal_interim_example :
    Deterministic byMatch ∧ Feasible byMatch ∧ ¬Anonymous byMatch ∧ EqualInterim byMatch ∧
    BIC fair value byMatch byMatch ∧ InterimIR fair value byMatch byMatch ∧
    fair.expected byMatch = 1 := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro r i
    unfold byMatch
    split <;> simp
  · intro r i
    unfold byMatch
    split <;> norm_num
  · intro r
    cases h : (r true == r false) <;> norm_num [Fintype.sum_bool, byMatch, h]
  · intro ha
    have := equal_on_ties ha true
    norm_num [byMatch] at this
  · funext t
    rw [match_chance, match_chance]
  · intro i t s
    simp [IC.table, linear, match_chance]
  · intro i t
    cases t <;> norm_num [IC.table, linear, match_chance, value]
  · simp only [Prior.expected_eq, match_chance]
    norm_num [Fintype.sum_bool, fair, half]

/-- The winner under the same allocation pays their own reported value. -/
def ownBid : Rule Bool Bool := fun r i => value i (r i) * byMatch r i

/-- With equal interim chances and charges alone, making the winner pay their report permits
participation at every profile and collects 3/2 under honest reports but violates Bayesian truth. -/
theorem interim_without_truth :
    Deterministic byMatch ∧ Feasible byMatch ∧ ¬Anonymous byMatch ∧
    EqualInterim byMatch ∧ EqualInterim ownBid ∧
    ExPostIR value byMatch ownBid ∧ InterimIR fair value byMatch ownBid ∧
    fair.expected ownBid = 3/2 ∧ ¬BIC fair value byMatch ownBid := by
  obtain ⟨hd, hf, ha, he, _⟩ := equal_interim_example
  have pay (i t : Bool) : fair.interim ownBid i t = value i t / 2 := by
    rw [interim_average]
    cases i <;> cases t <;> norm_num [ownBid, byMatch, value]
  have ir : ExPostIR value byMatch ownBid := by
    intro i r t
    simp [IC.table, linear, offers, ownBid]
  have rev : fair.expected ownBid = 3/2 := by
    simp only [Prior.expected_eq, pay]
    norm_num [Fintype.sum_bool, fair, half, value]
  refine ⟨hd, hf, ha, he, ?_, ir, ir.interim fair, rev, ?_⟩
  · funext t
    rw [pay, pay]
    rfl
  · intro bic
    have ub := interim_bound hf hd (congrFun he true) bic (ir.interim fair)
    linarith

end
end Vohra.AnonymousTies
