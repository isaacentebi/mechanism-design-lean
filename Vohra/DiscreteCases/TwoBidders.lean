module

public import Vohra.Optimal.Myerson
public import Vohra.Optimal.Reserve

@[expose] public section

/-! Chapter 6 diagnostics. Both bidders have the values 1 and 2, encoded by
false and true. Each entry of a payment rule averages over the tie lottery
at a fixed report profile. -/

namespace Vohra.DiscreteCases
open Finset Function Optimal Optimal.Reserve
noncomputable section

def vector (lo hi : ℝ) (t : Bool) := if t then hi else lo

def rule (g : Bool → Bool → ℝ) : Rule Bool Bool :=
  fun r i => g (r i) (r (!i))

/-- The higher report wins and equal reports split the object, except that
each low report receives probability d in a low tie. -/
def lottery (d : ℝ) : Rule Bool Bool :=
  rule fun t u => if t then vector 1 (1/2) u else vector d 0 u

def bill (d : ℝ) : Rule Bool Bool :=
  rule fun t u => if t then vector (2-d) 1 u else vector d 0 u

theorem increasing (i : Bool) : StrictMono (value i) := by
  intro t s h
  cases t <;> cases s <;> norm_num [value, show ¬true < false by decide] at *

theorem next_low : nextType false = true := by
  have h := lt_next (by decide : false < true)
  cases e : nextType false <;> simp [e] at *

theorem offers_rule (g : Bool → Bool → ℝ) (i : Bool) (r : Bool → Bool) (t : Bool) :
    offers (rule g) i r t = g t (r (!i)) := by
  simp [offers, rule]

theorem interim_rule (F : Prior Bool Bool) (g : Bool → Bool → ℝ) (i t : Bool) :
    F.interim (rule g) i t =
      F.mass (!i) false * g t false + F.mass (!i) true * g t true := by
  simp only [Prior.interim, offers_rule]
  rw [← F.resample (!i) (fun r => g t (r (!i)))]
  simp [← sum_mul, F.prob_sum, add_comm]

/-- For either bidder's values 1 and 2, the normalized discrete envelope
charges a sole high report 2 minus its chance of winning a low tie. -/
theorem envelope (d : ℝ) : charges value (lottery d) = bill d := by
  funext r i
  simp only [charges, price_eq, lottery, offers_rule, bill, rule, sum_filter,
    Fintype.sum_bool, next_low]
  cases h : r i <;> cases k : r (!i) <;> norm_num [value, vector]

theorem feasible {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1/2) : Feasible (lottery d) := by
  constructor
  · intro r i
    cases h : r i <;> cases k : r (!i) <;> norm_num [lottery, rule, vector, hd, h, k]
  intro r
  cases h : r true <;> cases k : r false <;>
    norm_num [Fintype.sum_bool, lottery, rule, vector, h, k]
  linarith

theorem monotone {d : ℝ} (hu : d ≤ 1/2) : MonotoneRule (lottery d) := by
  intro i r t s h
  cases t <;> cases s <;> cases h' : r (!i) <;>
    norm_num [lottery, offers_rule, vector, h', show ¬true ≤ false by decide] at *
  linarith

/-- With two bidders valued 1 or 2 and a low-tie chance between zero and one
half per bidder, the lottery and envelope are feasible, truthful in dominant
strategies and individually rational at each profile. -/
theorem truthful {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1/2) :
    Feasible (lottery d) ∧ Dominant value (lottery d) (bill d) ∧
      ExPostIR value (lottery d) (bill d) := by
  rw [← envelope]
  exact ⟨feasible hd hu, charges_dominant increasing (monotone hu),
    charges_IR increasing (feasible hd hu)⟩

/-- With two bidders and two increasing nonnegative scores the highest-score
lottery awards the object for sure, splitting both kinds of ties equally. -/
theorem award_vector {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    award (fun _ : Bool => vector a b) = lottery (1/2) := by
  have all : (univ : Finset Bool) = {true, false} := by decide
  have hb := ha.trans hab.le
  funext r i
  cases i <;> cases h : r true <;> cases k : r false <;>
    norm_num [award, share, winners, lottery, rule, vector, h, k, all,
      Bool.forall_bool, filter_insert, filter_singleton, ha, hb, hab.le, hab.not_ge, hab]

/-- For two independent bidders with values 1 and 2, increasing nonnegative
virtual values common to both bidders make the full lottery and its envelope
optimal even among Bayesian truthful, interim voluntary auctions. -/
theorem optimal_full {F : Prior Bool Bool} {a : ℝ}
    (hs : scores F value = fun _ => vector a 2) (ha : 0 ≤ a) (hb : a < 2) :
    OptimalAuction F value (lottery (1/2)) (bill (1/2)) := by
  have reg : ∀ i, Monotone (scores F value i) := by
    rw [hs]
    intro i t s h
    cases t <;> cases s <;> simp [vector, hb.le, show ¬true ≤ false by decide] at *
  have best := myerson_regular F increasing reg
  rwa [hs, award_vector ha hb, envelope] at best

end
end Vohra.DiscreteCases
