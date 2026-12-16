module

public import Vohra.AuctionExistence.Realization
public import Vohra.LP.Duality

@[expose] public section

/-! Standard form of the auction LP. The nonnegative variables are rule
probabilities and truthful interim payoffs. The charge for a report equals
the expected gross value of its own type minus that type's payoff, so the
charge itself has no sign restriction. -/

namespace Vohra.AuctionExistence
open SymmetryLaw Finset
open scoped Classical
noncomputable section

variable {I T A : Type}

/-- Columns describe either a rule probability or a bidder's truthful payoff at a type. -/
abbrev Column (T : Type) (K : Set (I → A)) := Plan T K ⊕ I × T

/-- Two rows normalize total probability and the other rows test deviations. -/
abbrev Row (I T : Type) := Bool ⊕ I × T × T

variable {K : Set (I → A)}

def shares (z : Column T K → ℝ) (a : Plan T K) := z (.inl a)

def totalRow : Column T K → ℝ
  | .inl _ => 1
  | .inr _ => 0

def payoffRow (K : Set (I → A)) (i : I) (t : T) (j : Column T K) : ℝ :=
  if j = .inr (i,t) then 1 else 0

def limits : Row I T → ℝ
  | .inl true => 1
  | .inl false => -1
  | .inr _ => 0

variable [Fintype I] [DecidableEq I]

def grossRow (K : Set (I → A)) (D : Lottery T) (v : T → A → ℝ) (i : I) (t r : T) :
    Column T K → ℝ
  | .inl a => coefficient D v i t r a
  | .inr _ => 0

def priceRow (K : Set (I → A)) (D : Lottery T) (v : T → A → ℝ) (i : I) (r : T) :=
  grossRow K D v i r r - payoffRow K i r

/-- A deviation row gives the expected gain from the lie relative to truthful reporting. -/
def matrix (K : Set (I → A)) (D : Lottery T) (v : T → A → ℝ) : Row I T → Column T K → ℝ
  | .inl true => totalRow
  | .inl false => -totalRow
  | .inr (i,t,r) => grossRow K D v i t r - priceRow K D v i r - payoffRow K i t

/-- The objective coefficients weight each price by the probability of its report under truth. -/
def returns (K : Set (I → A)) (D : Lottery T) (v : T → A → ℝ) (j : Column T K) :=
  ∑ i, D.expect fun t => priceRow K D v i t j

variable [Fintype T] [Fintype K]

/-- Recover each signed interim price from the outcome distribution and the truthful payoff. -/
def prices (D : Lottery T) (v : T → A → ℝ) (z : Column T K → ℝ) (i : I) (t : T) :=
  mixed D v (shares z) i t t - z (.inr (i,t))

/-- Encode a rule distribution and interim prices by the distribution and truthful net payoffs. -/
def encode (D : Lottery T) (v : T → A → ℝ) (x : Plan T K → ℝ) (p : I → T → ℝ) :
    Column T K → ℝ
  | .inl a => x a
  | .inr (i,t) => mixed D v x i t t - p i t

variable (D : Lottery T) (v : T → A → ℝ) (z : Column T K → ℝ)

private theorem dot_sub {B : Type} [Fintype B] (u w y : B → ℝ) :
    LP.dot (u - w) y = LP.dot u y - LP.dot w y := by
  simp [LP.dot, sub_mul, sum_sub_distrib]

private theorem dot_total : LP.dot totalRow z = ∑ a, shares z a := by
  simp [LP.dot, Fintype.sum_sum_type, totalRow, shares]

private theorem dot_payoff (i : I) (t : T) :
    LP.dot (payoffRow K i t) z = z (.inr (i,t)) := by
  simp [LP.dot, payoffRow, ite_mul]

private theorem dot_gross (i : I) (t r : T) :
    LP.dot (grossRow K D v i t r) z = mixed D v (shares z) i t r := by
  simp [LP.dot, Fintype.sum_sum_type, grossRow, shares, mixed]

/-- With common independent draws on finite sets of bidders, types and feasible allocations, the
price row applied to rule weights and payoffs gives the corresponding interim price. -/
theorem dot_price (i : I) (t : T) :
    LP.dot (priceRow K D v i t) z = prices D v z i t := by
  rw [priceRow, dot_sub, dot_gross, dot_payoff]
  rfl

/-- With common independent draws on finite sets of bidders, types and feasible allocations, the
linear objective equals the total expected revenue at the recovered interim prices. -/
theorem dot_returns : LP.dot (returns K D v) z = receipts D (prices D v z) := by
  simp only [receipts, Lottery.expect, ← dot_price, LP.dot, returns, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [mul_sum, mul_assoc]

private theorem deviation_iff (i : I) (t r : T) :
    LP.dot (matrix K D v (.inr (i,t,r))) z ≤ limits (.inr (i,t,r)) ↔
      mixed D v (shares z) i t r - prices D v z i r ≤
      mixed D v (shares z) i t t - prices D v z i t := by
  rw [matrix, limits, dot_sub, dot_sub, dot_gross, dot_price, dot_payoff, sub_nonpos]
  simp only [prices, sub_sub_cancel]

/-- With common independent draws and private values on finite sets of bidders, types and feasible
allocations, the linear constraints are equivalent to normalized rule probabilities, truthfulness
and voluntary participation at the recovered interim prices. -/
theorem primal_iff : LP.Primal (matrix K D v) limits z ↔
    Program K D v (shares z) (prices D v z) := by
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨fun a => hn (.inl a), ?_, fun i t r => (deviation_iff D v z i t r).mp
      (h (.inr (i,t,r))), ?_⟩
    · have h₁ : LP.dot totalRow z ≤ 1 := h (.inl true)
      have h₂ : LP.dot (-totalRow) z ≤ -1 := h (.inl false)
      rw [LP.dot_neg] at h₂
      rw [← dot_total]
      exact le_antisymm h₁ (neg_le_neg_iff.mp h₂)
    · intro i t
      simp only [prices, sub_sub_cancel]
      exact hn (.inr (i,t))
  · intro h
    constructor
    · rintro (a | ⟨i,t⟩)
      · exact h.nonneg a
      · change 0 ≤ z (.inr (i,t))
        simpa only [prices, sub_sub_cancel] using h.voluntary i t
    · rintro (_|⟨i,t,r⟩)
      · rename_i b
        cases b
        · change LP.dot (-totalRow) z ≤ -1
          rw [LP.dot_neg, dot_total, h.total]
        · change LP.dot totalRow z ≤ 1
          rw [dot_total, h.total]
      · exact (deviation_iff D v z i t r).mpr (h.truthful i t r)

/-- With common independent draws on finite sets of bidders, types and feasible allocations,
encoding arbitrary interim charges as truthful payoffs preserves both feasibility and expected
revenue. -/
theorem encode_iff (x : Plan T K → ℝ) (p : I → T → ℝ) :
    (LP.Primal (matrix K D v) limits (encode D v x p) ↔ Program K D v x p) ∧
    LP.dot (returns K D v) (encode D v x p) = receipts D p := by
  have hs : shares (encode D v x p) = x := rfl
  have hp : prices D v (encode D v x p) = p := by
    funext i t
    rw [prices, hs, encode, sub_sub_cancel]
  rw [primal_iff, dot_returns, hs, hp]
  exact ⟨Iff.rfl, rfl⟩

/-- With common independent draws and arbitrary private values on finite sets of bidders, types and
feasible allocations, the finite linear program has exactly the revenues attainable by finite
lotteries with Bayesian truthfulness and interim participation. -/
theorem linear_iff (K : Set (I → A)) [Fintype K] (b : ℝ) :
    (∃ M, Admissible K D v M ∧ revenue D M = b) ↔
      ∃ z, LP.Primal (matrix K D v) limits z ∧ LP.dot (returns K D v) z = b := by
  rw [attainable_iff]
  constructor
  · rintro ⟨x,p,h,rfl⟩
    have e := encode_iff D v x p
    exact ⟨_, e.1.mpr h, e.2⟩
  · rintro ⟨y,h,rfl⟩
    exact ⟨_, _, (primal_iff D v y).mp h, (dot_returns D v y).symm⟩

end
end Vohra.AuctionExistence
