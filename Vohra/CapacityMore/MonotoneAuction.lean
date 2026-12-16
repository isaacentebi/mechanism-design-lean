module

public import Vohra.CapacityMore.Ironing

@[expose] public section

/-! Page 158. Implement the optimum of the monotone program by pricing
the interim menus. No profile-by-profile incentive claim is needed. -/

namespace Vohra.Capacity.Ironing
open Finset Border
open Optimal (Prior Rule)
noncomputable section

variable {I : Type} {r k : ℕ} [Fintype I] [DecidableEq I]
  {F : Prior I (Bid r k)} {f : Menu r k} {Q : ℝ} {x : Rule I (Bid r k)}
  {m : Pair r k → ℝ}

def prices (F : Prior I (Bid r k)) (x : Rule I (Bid r k)) : Rule I (Bid r k) :=
  fun b i => tariff (F.interim x i) (b i)

theorem prices_interim (F : Prior I (Bid r k)) (x : Rule I (Bid r k)) (i : I) :
    F.interim (prices F x) i = tariff (F.interim x i) := by
  funext t
  simp [Optimal.Prior.interim, Optimal.offers, prices, ← sum_mul, F.prob_sum]

theorem prices_anonymous (law : Common F f) (h : Anonymous x) : Anonymous (prices F x) := by
  intro e
  funext b i
  simp only [relabel, prices, same_interim law h (e.symm i) i,
    Function.comp_apply, Equiv.apply_symm_apply]

theorem prices_value (law : Common F f) (x : Rule I (Bid r k)) :
    F.expected (prices F x) = objective F (score f) x := by
  rw [F.expected_eq, objective, F.weighted_eq]
  apply sum_congr rfl
  intro i _
  rw [prices_interim, revenue_identity (F.pos i), law i]

def MonotoneOptimum (F : Prior I (Bid r k)) (Q : ℝ) (x p : Rule I (Bid r k)) :=
  Feasible Q x ∧ Anonymous x ∧ Anonymous p ∧ (∀ i, Monotone (F.interim x i)) ∧
  BIC F x p ∧ InterimIR F x p ∧
  ∀ y z, Feasible Q y → (∀ i, Monotone (F.interim y i)) →
    BIC F y z → InterimIR F y z → F.expected z ≤ F.expected p

variable [Nonempty I]

/-- With i.i.d. full-support type draws, no capacity inflation, nonnegative divisible supply and zero outside option, any solution certified by the joint score adjustments and pooling conditions maximizes revenue among Bayesian truthful, interim-voluntary rules with monotone interim allocations. -/
theorem Certificate.auction (law : Common F f) (hq : 0 ≤ Q)
    (h : Certificate F f (score f) Q m x) : MonotoneOptimum F Q x (prices F x) := by
  have it (i : I) := tariff_implements (interim_bounds F h.feasible i).1
    (interim_bounds F h.feasible i).2 (h.monotone i)
  refine ⟨h.feasible,h.anonymous,prices_anonymous law h.anonymous,h.monotone,?_,?_,?_⟩
  · intro i
    rw [prices_interim]
    exact (it i).1
  · intro i
    rw [prices_interim]
    exact (it i).2.1
  intro y z hy hm ht hr
  have hb := expected_bound (F := F) (p := z) hy (fun i _ _ => ht i _ _ le_rfl)
    (fun i => first_participation (interim_bounds F hy i).1 (hr i))
  have hs : scores F = fun _ => score f := funext fun i => congrArg score (law i)
  rw [hs] at hb
  rw [prices_value law]
  exact hb.trans (h.optimal law hq hy hm)

/-- For a positive finite number of independent bidders with a common full-support law on finite
grids of private integer unit values and capacities starting at 1, risk-neutral quasilinear
payoffs up to capacity, no overstating capacity and nonnegative divisible supply, shifting
conditional virtual score weight to higher comparable types and choosing ties suitably yields an
anonymous auction with interim envelope prices that maximizes revenue under Bayesian truthfulness,
interim participation at zero and interim quantities nondecreasing in both coordinates. -/
theorem auction (law : Common F f) (hq : 0 ≤ Q) :
    ∃ m x, Certificate F f (score f) Q m x ∧ MonotoneOptimum F Q x (prices F x) := by
  obtain ⟨m,x,h⟩ := ironing_exists law hq (score f)
  exact ⟨m,x,h,h.auction law hq⟩

end
end Vohra.Capacity.Ironing
