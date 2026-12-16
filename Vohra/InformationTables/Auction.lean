module

public import Vohra.InterimProgram.Example
public import Vohra.Profiles.Basic

@[expose] public section

/-! Example 13, pp. 112–113.  The two bidders face the same allocation rule
at all nine report profiles under three different ways of collecting payment. -/

namespace Vohra.InformationTables
open Profiles Correlated

def rival (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- Outcomes in order are no sale, A wins, B wins, and a fair lottery. -/
def market : Market 2 3 4 where
  value i t a := if a = 3 then t.val / 2 else if a.val = i.val + 1 then t.val else 0
  give r := if r 1 < r 0 then 1 else if r 0 < r 1 then 2 else if r 0 = 0 then 0 else 3

def basePrice : Fin 3 → Fin 3 → ℚ := ![![0,0,0], ![1,1/2,0], ![1,3/2,1]]

def shiftedPrice (t s : Fin 3) : ℚ :=
  basePrice t s + (if t = 2 ∧ s = 1 then 1/4 else if t = 2 ∧ s = 2 then -(1/4) else 0)

def flatPrice (t _ : Fin 3) : ℚ := InterimProgram.Example.voluntary t

def charges (p : Fin 3 → Fin 3 → ℚ) : Charges 2 3 := fun i r => p (r i) (r (rival i))

def base := charges basePrice
def shifted := charges shiftedPrice
def flat := charges flatPrice

/-- When the highest positive report wins with fair ties, each bidder's gross value in the
four-outcome market equals their true value times their winning probability at every profile. -/
theorem gross_eq (i : Fin 2) (r : Profile 2 3) (t : Fin 3) :
    market.realValue i t (market.give r) = Example13.gross t (r i) (r (rival i)) := by
  fin_cases i <;>
    norm_num [Market.realValue, market, rival, Example13.gross, Example13.share] <;>
    generalize r 0 = a <;> generalize r 1 = b <;>
    fin_cases a <;> fin_cases b <;> norm_num [Fin.lt_def] <;> ring

/-- With two bidders reporting zero, one or two, the base table charges each bidder
the contingent payment from Example 13 at every profile, including withdrawal. -/
theorem base_eq (i : Fin 2) (r : Profile 2 3) :
    realCharges base i r = Example13.charge (r i) (r (rival i)) := by
  unfold realCharges base charges
  generalize r i = a
  generalize r (rival i) = b
  fin_cases a <;> fin_cases b <;> norm_num [basePrice, Example13.charge]

/-- With two bidders reporting zero, one or two, the shifted table adds a quarter to the
base charge for two against one and subtracts a quarter for two against two. -/
theorem shifted_eq (i : Fin 2) (r : Profile 2 3) :
    realCharges shifted i r = Example13.charge (r i) (r (rival i)) +
      (if r i = 2 ∧ r (rival i) = 1 then 1/4 else if r i = 2 ∧ r (rival i) = 2 then -(1/4) else 0) := by
  rw [← base_eq]
  unfold realCharges shifted base charges shiftedPrice
  rw [Rat.cast_add]
  split_ifs <;> norm_num

/-- With two bidders reporting zero, one or two, the flat table charges each bidder
the interim price in Example 13 regardless of their rival's report. -/
theorem flat_eq (i : Fin 2) (r : Profile 2 3) :
    realCharges flat i r = Example13.price (r i) :=
  InterimProgram.Example.schedules.2.1 (r i)

end Vohra.InformationTables
