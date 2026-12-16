module

public import Vohra.FiniteBargain.Grid

@[expose] public section

/-! Page 3, a finite comparison in the same private information environment.
The party initially liable buys prevention from the other party. A trade
shifts liability to the seller. The seller's report comes first and the
buyer's second. Both cost labels go from low to high under either assignment.
Signed charges to the broker are negative for a receipt. -/

namespace Vohra.Endowment
open Exchange FiniteBargain
noncomputable section

abbrev U := Grid.uniform 2
abbrev Rule := Sheet (Fin 2) (Fin 2)

def rail (i : Fin 2) : ℝ := if i = 0 then 2 else 6
def farm (i : Fin 2) : ℝ := if i = 0 then 1 else 5

/-- Real prevention cost borne by the seller on trade and by the buyer otherwise. -/
def expense (c v : Fin 2 → ℝ) (x : Rule) :=
  U.jointMean U (fun s b => c s * x s b + v b * (1 - x s b))

/-- For independent uniform railroad costs 2 or 6 and farmer costs 1 or 5, keeping the
original assignment costs 4 on average with the railroad liable and 3 with the farmer liable. -/
theorem fallback : expense farm rail 0 = 4 ∧ expense rail farm 0 = 3 := by
  norm_num [expense, Law.jointMean, U, Grid.uniform, Fin.sum_univ_two, farm, rail]

/-- For independent uniform railroad costs 2 or 6 and farmer costs 1 or 5, any lottery
over which party prevents damage costs at least 9/4 on average under either assignment,
with equality exactly when the cheaper party always does the work. -/
theorem efficient_cost {x : Rule} (hx : Probability x) :
    9/4 ≤ expense farm rail x ∧ 9/4 ≤ expense rail farm x ∧
    (Efficient farm rail x ↔ expense farm rail x = 9/4) ∧
    (Efficient rail farm x ↔ expense rail farm x = 9/4) := by
  rw [efficient_iff_expected U U hx, efficient_iff_expected U U hx, surplus_eq, surplus_eq]
  norm_num [expense, benchmark, Law.jointMean, U, Grid.uniform, Fin.sum_univ_two, farm, rail]
  have a := hx 0 0
  have b := hx 0 1
  have c := hx 1 0
  have d := hx 1 1
  refine ⟨?_, ?_, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> linarith

/-- When the liable railroad buys prevention from the farmer and their respective costs are
independently uniform on {2,6} and {1,5}, quasilinear payoffs, Bayesian truth and interim
participation relative to no trade imply that mean prevention cost is at least 7/3 plus
one third of mean broker revenue. -/
theorem rail_bound {x p q : Rule} (hx : Probability x) (h : Bayesian U U farm rail x x p q)
    (hi : Participation U U farm rail x x p q) :
    7/3 + revenue U U p q / 3 ≤ expense farm rail x := by
  -- The low-cost seller and high-value buyer can imitate the opposite types.
  have s := h.1 0 1
  have b := h.2 1 0
  have es := hi.1 1
  have eb := hi.2 0
  norm_num [IC.table, Optimal.linear, expense, revenue, Law.rows, Law.cols, Law.mean,
    Law.jointMean, U, Grid.uniform, Fin.sum_univ_two, farm, rail] at s b es eb ⊢
  linarith [(hx 0 1).2, (hx 1 0).1]

/-- For a mean subsidy d from 0 to 1/4, trade on the gain of 5 and randomize on gains of 1. -/
def lottery (d : ℝ) (s b : Fin 2) : ℝ :=
  if s = b then (5 + 4*d)/6 else if s = 0 then 1 else 0

/-- The mean transfer at a report pair is the chance of trade times the price on a sale. -/
def amount (d extra : ℝ) (s b : Fin 2) : ℝ :=
  lottery d s b * (if s = b then (if s = 0 then 2 else 5) else 7/2 + extra)

/-- With the liable railroad buying prevention from the farmer at independent uniform costs
2 or 6 and 1 or 5 respectively, any subsidy d from 0 to 1/4 funds a quasilinear Bayesian
truthful lottery with nonnegative payoffs at each pair, exact mean deficit d and mean
prevention cost (7 − d)/3. -/
theorem contract {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1/4) :
    Probability (lottery d) ∧
    Bayesian U U farm rail (lottery d) (lottery d) (-amount d (2*d)) (amount d (-2*d)) ∧
    Voluntary farm rail (lottery d) (lottery d) (-amount d (2*d)) (amount d (-2*d)) ∧
    -revenue U U (-amount d (2*d)) (amount d (-2*d)) = d ∧
    expense farm rail (lottery d) = (7 - d)/3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Probability, Fin.forall_fin_two, lottery]
    constructor <;> linarith
  · rw [bayesian_iff]
    norm_num [Fin.forall_fin_two, Fin.sum_univ_two, U, Grid.uniform, farm, rail, amount, lottery]
    repeat' first | constructor | linarith
  · norm_num [Voluntary, IC.IR, IC.table, Optimal.linear, Fin.forall_fin_two, farm, rail,
      amount, lottery]
    repeat' first | constructor | linarith
  · norm_num [revenue, Law.jointMean, U, Grid.uniform, Fin.sum_univ_two, amount, lottery]
    ring
  · norm_num [expense, Law.jointMean, U, Grid.uniform, Fin.sum_univ_two, farm, rail, lottery]
    ring

/-- With the liable railroad buying prevention from the farmer, independent uniform costs
2 or 6 and 1 or 5 respectively, quasilinear payoffs, unrestricted transfers, Bayesian truth
and interim participation relative to no trade, the least mean subsidy for always assigning
the cheaper party is 1/4. -/
theorem minimum_subsidy :
    IsLeast {d : ℝ | ∃ x p q, Efficient farm rail x ∧ Bayesian U U farm rail x x p q ∧
      Participation U U farm rail x x p q ∧ -revenue U U p q = d} (1/4) := by
  obtain ⟨hx, h, hi, e, cost⟩ := contract (d := 1/4) (by norm_num) le_rfl
  refine ⟨⟨_, _, _, (efficient_cost hx).2.2.1.mpr (by rw [cost]; norm_num), h,
    hi.participation U U, e⟩, ?_⟩
  rintro _ ⟨x, p, q, he, ht, hv, rfl⟩
  linarith [(efficient_cost he.feasible).2.2.1.mp he, rail_bound he.feasible ht hv]

/-- With the liable railroad buying prevention from the farmer, independent uniform costs
2 or 6 and 1 or 5 respectively, quasilinear payoffs, unrestricted transfers, Bayesian truth
and interim participation relative to no trade, a mean subsidy cap d from 0 to 1/4 gives
minimum mean prevention cost (7 − d)/3. -/
theorem rail_minimum {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1/4) :
    IsLeast {z : ℝ | ∃ x p q, Probability x ∧ Bayesian U U farm rail x x p q ∧
      Participation U U farm rail x x p q ∧ -revenue U U p q ≤ d ∧ expense farm rail x = z}
      ((7 - d)/3) := by
  obtain ⟨hx, h, hi, e, cost⟩ := contract hd hu
  refine ⟨⟨_, _, _, hx, h, hi.participation U U, e.le, cost⟩, ?_⟩
  rintro _ ⟨x, p, q, ha, ht, hv, hf, rfl⟩
  linarith [rail_bound ha ht hv]

def sale := strictTrade rail farm
def price (s b : Fin 2) := 3 * sale s b

/-- When the liable farmer with cost 1 or 5 buys prevention from the railroad with cost
2 or 6, trading at price 3 only at buyer cost 5 and seller cost 2 is efficient, balanced,
dominant-strategy truthful and voluntary at every pair for quasilinear payoffs. -/
theorem farmer_contract :
    Efficient rail farm sale ∧ Truthful rail farm sale sale (-price) price ∧
    Voluntary rail farm sale sale (-price) price ∧ ∀ s b, (-price) s b + price s b = 0 := by
  refine ⟨strict_efficient _ _, ?_, ?_, (transfer_balances U U price).1⟩ <;>
    norm_num [Truthful, Voluntary, IC.Honest, IC.IR, IC.table, Optimal.linear,
      Fin.forall_fin_two, rail, farm, price, sale, strictTrade]

/-- With independent uniform railroad costs 2 or 6 and farmer costs 1 or 5, quasilinear
payoffs, Bayesian truth, interim participation relative to no trade and no expected subsidy,
minimum expected prevention cost is 7/3 when the railroad buys and 9/4 when the farmer buys,
both attainable by a single balanced payment per report pair. -/
theorem comparison :
    Balanced U U farm rail (lottery 0) ∧ expense farm rail (lottery 0) = 7/3 ∧
    Balanced U U rail farm sale ∧ expense rail farm sale = 9/4 ∧
    IsLeast {z : ℝ | ∃ x, Funded U U farm rail x ∧ expense farm rail x = z} (7/3) ∧
    IsLeast {z : ℝ | ∃ x, Funded U U rail farm x ∧ expense rail farm x = z} (9/4) := by
  obtain ⟨hx, ht, hi, _, hc⟩ := contract (d := 0) le_rfl (by norm_num)
  norm_num at ht hi hc
  have hr : Balanced U U farm rail (lottery 0) := ⟨hx, _, ht, hi.participation U U⟩
  obtain ⟨he, h, hp, _⟩ := farmer_contract
  have hf : Balanced U U rail farm sale :=
    ⟨he.feasible, price, h.bayesian U U, hp.participation U U⟩
  have cost := (efficient_cost he.feasible).2.2.2.mp he
  refine ⟨hr, hc, hf, cost, ⟨⟨_, (funded_iff_balanced U U).mpr hr, hc⟩, ?_⟩,
    ⟨⟨_, (funded_iff_balanced U U).mpr hf, cost⟩, ?_⟩⟩
  · rintro _ ⟨x, ⟨ha, p, q, hb, hv, hz⟩, rfl⟩
    linarith [rail_bound ha hb hv]
  rintro _ ⟨x, h, rfl⟩
  exact (efficient_cost h.1).2.1

end
end Vohra.Endowment
