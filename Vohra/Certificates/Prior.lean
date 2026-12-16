module

public import Vohra.Regret.Report
public import Vohra.IC.Bayesian
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! A distinction between §4.2 and §4.6. The worst-case reporting
gain can be positive at every possible price schedule even when the
checker’s recommended prices make truth optimal in expectation. -/

namespace Vohra.Certificates.Prior
open Regret Profiles

/-- Matching labels produce outcome 0 and different labels produce 1.
Only the first bidder values any outcome, preferring the opposite label. -/
def demo : Market 2 2 2 :=
  ⟨fun i t a => if i = 0 ∧ t ≠ a then 1 else 0,
    fun r => if r 0 = r 1 then 0 else 1⟩

def price : Charges 2 2 := fun i r => if i = 0 ∧ r 1 = 1 then 1 else 0

/-- In this two-bidder private-value example the least possible worst
gain from a unilateral lie, allowing arbitrary real charges, is 1. -/
theorem limit : Full.limit demo = 1 := by decide +kernel

/-- No real prices make honesty weakly dominant for both quasilinear
bidders under the rule choosing 0 for agreement and 1 for disagreement. -/
theorem impossible : ¬ ∃ p, IC.DSIC demo.realValue demo.give p := by
  rw [← Full.zero_iff,limit]
  norm_num

/-- At the optimal bound of 1 in this example the computed schedule
charges only the first bidder and only when the second reports 1. -/
theorem schedule : Full.readPrices (Full.store demo 1) = price := by
  have check : ∀ i t s : Fin 2,
      Full.readPrices (Full.store demo 1) i ![t,s] = price i ![t,s] := by decide +kernel
  funext i r
  have he : r = ![r 0,r 1] := by funext j; fin_cases j <;> rfl
  rw [he]
  exact check _ _ _

/-- At the computed charges every honest type of each bidder gets at
least the zero outside payoff at every report of the other bidder. -/
theorem ir : Participates demo (realCharges price) := by
  have h := (Full.pay_greatest demo limit.le).1.2
  rwa [← Full.read_store, schedule] at h

/-- At the returned charges either type of the first bidder earns
exactly 1 by switching reports against 0 and loses 1 by switching
against 1, with quasilinear private values. -/
theorem switch (t s : Fin 2) :
    payoff demo price 0 ![t,s] (1-t) - payoff demo price 0 ![t,s] t =
      if s = 0 then 1 else -1 := by
  fin_cases t <;> fin_cases s <;> decide +kernel

noncomputable section

def weights (q : ℝ) : Fin 2 → ℝ := ![q,1-q]

/-- Every q between zero and one gives a probability distribution on
the two reports by assigning probabilities q and 1−q respectively. -/
theorem probabilities {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (∀ s, 0 ≤ weights q s) ∧ ∑ s, weights q s = 1 := by
  constructor
  · intro s
    fin_cases s
    · exact hq.1
    · exact sub_nonneg.mpr hq.2
  · simp [Fin.sum_univ_two,weights]

/-- With private values, risk neutrality and independent types in this
binary example, honesty maximizes expected payoff for both bidders at
the returned charges exactly when the second type is 0 with probability
at most one half, regardless of the distribution of the first type. -/
theorem bayesian {q d : ℝ} (_hq : q ∈ Set.Icc (0 : ℝ) 1) (_hd : d ∈ Set.Icc (0 : ℝ) 1) :
    (IC.Bayesian (weights q)
      (fun t r s : Fin 2 => demo.realValue 0 t (demo.give ![r,s]))
      (fun r s => realCharges price 0 ![r,s]) ∧
    IC.Bayesian (weights d)
      (fun t r s : Fin 2 => demo.realValue 1 t (demo.give ![s,r]))
      (fun r s => realCharges price 1 ![s,r])) ↔ q ≤ 1 / 2 := by
  constructor
  · intro h
    have H := h.1 0 1
    norm_num [Fin.sum_univ_two,weights,Market.realValue,demo,realCharges,price] at H
    linarith
  intro h
  constructor
  · intro t r
    fin_cases t <;> fin_cases r <;>
      norm_num [Fin.sum_univ_two,weights,Market.realValue,demo,realCharges,price] <;> linarith
  · intro t r
    simp [Market.realValue,demo,realCharges,price]

/-- With risk-neutral quasilinear payoffs, independent binary types and
the second bidder reporting 0 with probability q, even arbitrary real
charges cannot improve on max(0, 2q−1) as the worst expected gain from
a unilateral misreport by the first bidder. -/
theorem interim_bound {q : ℝ} (_hq : q ∈ Set.Icc (0 : ℝ) 1) (e : ℝ) :
    (∃ p : Fin 2 → Fin 2 → ℝ, ∀ t r : Fin 2,
      (∑ s, weights q s * (demo.realValue 0 t (demo.give ![r,s]) - p r s)) -
        (∑ s, weights q s * (demo.realValue 0 t (demo.give ![t,s]) - p t s)) ≤ e) ↔
      max 0 (2*q-1) ≤ e := by
  constructor
  · rintro ⟨p,hp⟩
    refine max_le (by simpa using hp 0 0) ?_
    have h := add_le_add (hp 0 1) (hp 1 0)
    norm_num [Fin.sum_univ_two,weights,Market.realValue,demo] at h
    linarith
  intro h
  obtain ⟨he,hq⟩ := max_le_iff.mp h
  refine ⟨fun r s => realCharges price 0 ![r,s],?_⟩
  intro t r
  fin_cases t <;> fin_cases r <;>
    norm_num [Fin.sum_univ_two,weights,Market.realValue,demo,realCharges,price] <;> linarith

end
end Vohra.Certificates.Prior
