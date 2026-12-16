module

public import Vohra.CapacityMore.MonotoneAuction

@[expose] public section

/-! Page 158. The score-adjustment problem has a value computable by
one descending fill per profile. Minimizing this upper bound selects
exactly those transfers for which compatible tie choices exist. -/

namespace Vohra.Capacity.Ironing
open Border
open Optimal (Prior Rule)
noncomputable section

variable {I : Type} {r k : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
  {F : Prior I (Bid r k)} {f v : Menu r k} {Q : ℝ} {x : Rule I (Bid r k)}
  {m : Pair r k → ℝ}

def bound (F : Prior I (Bid r k)) (Q : ℝ) (f v : Menu r k) (m : Pair r k → ℝ) :=
  objective F (adjusted f v m) (allocate Q (fun _ => adjusted f v m))

theorem Certificate.value (law : Common F f) (hq : 0 ≤ Q) (h : Certificate F f v Q m x) :
    objective F v x = bound F Q f v m := by
  rw [← h.exact law]
  exact le_antisymm (weighted_best F hq _ h.feasible)
    ((profile_iff (F := F) hq h.feasible).mpr h.best _ (Capacity.feasible hq _))

theorem upper (law : Common F f) (hq : 0 ≤ Q) (hm : 0 ≤ m) (v : Menu r k)
    (hx : Feasible Q x) (hi : ∀ i, Monotone (F.interim x i)) :
    objective F v x ≤ bound F Q f v m :=
  ((objective_bound law hm v (total_monotone hi)).1).trans (weighted_best F hq _ hx)

/-- For a positive finite number of independent bidders with a common full-support law on finite
grids of integer values and capacities starting at 1, any initial scores and nonnegative divisible
supply, nonnegative shifts of score weight to types no lower in either coordinate minimize
expected surplus from serving the highest nonnegative adjusted scores first exactly when some
anonymous choice among profile optima gives nondecreasing interim quantities in both coordinates
and equal interim quantities to each pair linked by a positive shift. -/
theorem minimize_iff (law : Common F f) (hq : 0 ≤ Q) :
    (0 ≤ m ∧ ∀ n, 0 ≤ n → bound F Q f v m ≤ bound F Q f v n) ↔
      ∃ x, Certificate F f v Q m x := by
  constructor
  · rintro ⟨hn,hmin⟩
    obtain ⟨u,x,hx⟩ := ironing_exists law hq v
    have cap : bound F Q f v m ≤ objective F v x :=
      (hmin u hx.nonnegative).trans_eq (hx.value law hq).symm
    have ok := objective_bound law hn v (total_monotone hx.monotone)
    have best (y : Rule I (Bid r k)) (hy : Feasible Q y) :
        objective F (adjusted f v m) y ≤ objective F v x :=
      (weighted_best F hq _ hy).trans cap
    have hp := ok.2.mp (le_antisymm (best _ hx.feasible) ok.1)
    refine ⟨x,hn,hx.feasible,hx.anonymous,hx.monotone,individual_pool law hx.anonymous hp,?_⟩
    exact (profile_iff (F := F) hq hx.feasible).mp fun y hy => (best y hy).trans ok.1
  rintro ⟨x,h⟩
  refine ⟨h.nonnegative,fun n hn => ?_⟩
  rw [← h.value law hq]
  exact upper law hq hn v h.feasible h.monotone

/-- For a positive finite number of independent bidders with a common full-support law on finite
grids of private integer unit values and capacities starting at 1, risk-neutral quasilinear
payoffs up to capacity, no overstating capacity and nonnegative divisible supply, maximum revenue
under Bayesian truthfulness, interim participation at zero and interim quantities nondecreasing in
both coordinates equals the minimum expected surplus from serving nonnegative scores in descending
order after shifting conditional virtual score weight from lower to higher comparable types. -/
theorem minimum_revenue_bound (law : Common F f) (hq : 0 ≤ Q) :
    ∃ (m : Pair r k → ℝ) (x : Rule I (Bid r k)), Certificate F f (score f) Q m x ∧
      MonotoneOptimum F Q x (prices F x) ∧ F.expected (prices F x) = bound F Q f (score f) m ∧
      ∀ n, 0 ≤ n → F.expected (prices F x) ≤ bound F Q f (score f) n := by
  obtain ⟨m,x,h,o⟩ := auction law hq
  refine ⟨m,x,h,o,?_⟩
  rw [prices_value law x, h.value law hq]
  exact ⟨rfl,((minimize_iff law hq).mpr ⟨x,h⟩).2⟩

end
end Vohra.Capacity.Ironing
