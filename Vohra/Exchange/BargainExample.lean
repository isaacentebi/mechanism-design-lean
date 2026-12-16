module

public import Vohra.Exchange.Optimal
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! A diagnostic for pp. 140–141 on the book's two-type grid. The seller's
types are -2 and -1, the buyer's are 1 and 2, all equally likely. -/

namespace Vohra.Exchange.TwoTypes
open Finset Optimal
noncomputable section

def coin : Law (Fin 2) where
  mass _ := 1/2
  pos _ := by norm_num
  total := by norm_num [Fin.sum_univ_two]

def cost (s : Fin 2) : ℝ := if s = 0 then 2 else 1
def value (b : Fin 2) : ℝ := if b = 0 then 1 else 2
def sale (s b : Fin 2) : ℝ := if s = 1 ∧ b = 1 then 1 else 0
def payment (s b : Fin 2) : ℝ := -sale s b
def charge (s b : Fin 2) : ℝ := 2 * sale s b

private theorem next_zero : nextType (0 : Fin 2) = 1 :=
  le_antisymm (next_le (by decide)) (lt_next (s := (0 : Fin 2)) (t := 1) (by decide))

private theorem next_one : nextType (1 : Fin 2) = 1 :=
  le_antisymm (Fin.le_last _) (le_next _)

private def u (s : Fin 2) : ℝ := if s = 0 then -3 else -1
private def w (b : Fin 2) : ℝ := if b = 0 then 0 else 2

private theorem seller_score : virtual coin.mass (-cost) = u := by
  funext t
  simp only [virtual, tailMass, sum_filter, Fin.sum_univ_two]
  fin_cases t <;> norm_num [u, cost, coin, next_zero, next_one]

private theorem buyer_score : virtual coin.mass value = w := by
  funext t
  simp only [virtual, tailMass, sum_filter, Fin.sum_univ_two]
  fin_cases t <;> norm_num [w, value, coin, next_zero, next_one]

/-- For one object, a seller’s private cost and a buyer’s private value independently uniform on
{1, 2} and risk-neutral quasilinear payoffs, trading only at cost 1 and value 2 for those
respective prices earns the maximum 1/4 under Bayesian truthfulness, unrestricted transfers and
interim participation relative to no trade, yet violates the printed requirement that surrender
and receipt chances sum to at most one. -/
theorem real_optimum :
    OptimalBroker coin coin cost value sale payment charge ∧
    revenue coin coin payment charge = 1/4 ∧ ¬Printed sale sale := by
  have hc : StrictAnti cost := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h
    norm_num [cost]
  have hv : StrictMono value := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h
    norm_num [value]
  have hu : Monotone (virtual coin.mass (-cost)) := by
    rw [seller_score]
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [u]
  have hw : Monotone (virtual coin.mass value) := by
    rw [buyer_score]
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [w]
  have alloc : trade u w = sale := by
    funext s b
    fin_cases s <;> fin_cases b <;> norm_num [trade, u, w, sale]
  have pay : sellerCharge cost sale = payment := by
    funext s b
    fin_cases s <;> fin_cases b <;> norm_num [sellerCharge, payment, price_eq, cost,
      sale, sum_filter, Fin.sum_univ_two, next_zero, next_one]
  have collect : buyerCharge value sale = charge := by
    funext s b
    fin_cases s <;> fin_cases b <;> norm_num [buyerCharge, charge, price_eq, value,
      sale, sum_filter, Fin.sum_univ_two, next_zero, next_one]
  have ok := (regular_broker (F := coin) (G := coin) hc hv hu hw).1
  rw [seller_score, buyer_score, alloc, pay, collect] at ok
  refine ⟨ok, ?_, fun h => ?_⟩
  · norm_num [revenue, Law.jointMean, Fin.sum_univ_two, coin, payment, charge, sale]
  · have impossible := h.2.2 1 1
    norm_num [sale] at impossible

/-- With one object, a seller’s private cost and a buyer’s private value independently uniform on
{1, 2} and risk-neutral quasilinear payoffs, letting the seller keep the object for free while
giving it to the buyer for 1 is truthful and voluntary at every profile and passes the printed
test that surrender and receipt chances sum to at most one, yet is impossible even with disposal. -/
theorem creation :
    Printed (0 : Sheet (Fin 2) (Fin 2)) 1 ∧
    Truthful cost value 0 1 0 1 ∧ Voluntary cost value 0 1 0 1 ∧
    Bayesian coin coin cost value 0 1 0 1 ∧ Participation coin coin cost value 0 1 0 1 ∧
    revenue coin coin 0 1 = 1 ∧ ¬Possible (0 : Sheet (Fin 2) (Fin 2)) 1 := by
  have ht : Truthful cost value 0 1 0 1 := ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩
  have hr : Voluntary cost value 0 1 0 1 := by
    refine ⟨fun b s => ?_, fun s b => ?_⟩
    · simp [IC.table, linear]
    · fin_cases b <;> norm_num [IC.table, linear, value]
  refine ⟨by simp [Printed, Probability], ht, hr, ht.bayesian coin coin, hr.participation coin coin,
    ?_, fun h => ?_⟩
  · norm_num [revenue, Law.jointMean, Fin.sum_univ_two, coin]
  · have impossible := (h 0 0).2.1
    norm_num at impossible

/-- With one object, a seller’s private cost and a buyer’s private value independently uniform on
{1, 2}, risk-neutral quasilinear payoffs, unrestricted transfers, Bayesian truthfulness and
interim participation relative to no trade, limiting the sum of surrender and receipt chances to
one allows a maximum revenue of 1, four times the feasible 1/4, by charging the buyer 1 for an
object the seller keeps. -/
theorem printed_maximum :
    Printed (0 : Sheet (Fin 2) (Fin 2)) 1 ∧
    Bayesian coin coin cost value 0 1 0 1 ∧ Participation coin coin cost value 0 1 0 1 ∧
    revenue coin coin 0 1 = 4 * revenue coin coin payment charge ∧
    ∀ x y p q, Printed x y → Bayesian coin coin cost value x y p q →
      Participation coin coin cost value x y p q → revenue coin coin p q ≤ revenue coin coin 0 1 := by
  obtain ⟨h, _, _, hb, hi, e, _⟩ := creation
  refine ⟨h, hb, hi, by rw [e, real_optimum.2.1]; norm_num, ?_⟩
  intro x y p q valid hp hr
  have hx := (interim_bounds coin coin valid.1.possible).1
  have hy := (interim_bounds coin coin valid.2.1.possible).2
  have nn0 := (hx 0).1
  have nn1 := (hx 1).1
  have cap := (hy 1).2
  apply (broker_bound coin coin hp hr).trans
  rw [e, virtualGain, seller_score, buyer_score]
  norm_num [surplus, Fin.sum_univ_two, coin, u, w] at nn0 nn1 cap ⊢
  linarith

/-- With two independent uniform reports per side, promising certain trade only to the higher report on each side gives monotone probabilities with equal totals but no common trade rule. -/
theorem balance_insufficient :
    let a : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    Monotone a ∧ Bounds a a ∧ coin.mean a = 1/2 ∧ ¬DisposalReduced coin coin a a := by
  intro a
  have bound (i) : 0 ≤ a i ∧ a i ≤ 1 := by unfold a; split <;> norm_num
  refine ⟨?_, ⟨bound, bound⟩, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [a]
  · norm_num [Law.mean, coin, Fin.sum_univ_two, a]
  · intro ok
    have test := ((disposal_iff coin coin).mp ok).2 {0} {1}
    have e : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    have k : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    norm_num [Room, Border.mass, Border.outside, e, k, coin, a] at test

end
end Vohra.Exchange.TwoTypes
