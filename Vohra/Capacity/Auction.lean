module

public import Vohra.Capacity.Allocation

@[expose] public section

/-! Section 6.5.2, pp. 157–159. Scores are computed separately for
each bidder from that bidder's joint law of value and capacity. The
full profile is integrated under the product of those laws. -/

namespace Vohra.Capacity
open Optimal Function Finset
noncomputable section

variable {I : Type} {r k : ℕ} [Fintype I] [DecidableEq I]
  {Q : ℝ} {x p : Rule I (Bid r k)} {F : Prior I (Bid r k)}

def charges (x : Rule I (Bid r k)) : Rule I (Bid r k) :=
  fun b i => tariff (offers x i b) (b i)

def scores (F : Prior I (Bid r k)) (i : I) := score (F.mass i)

def BIC (F : Prior I (Bid r k)) (x p : Rule I (Bid r k)) :=
  ∀ i, Truthful (F.interim x i) (F.interim p i)

def InterimIR (F : Prior I (Bid r k)) (x p : Rule I (Bid r k)) :=
  ∀ i, Voluntary (F.interim x i) (F.interim p i)

def payoff (F : Prior I (Bid r k)) (x p : Rule I (Bid r k)) (i : I) (t s : Bid r k) :=
  ∑ b, F.prob b * (value t (offers x i b s) - offers p i b s)

theorem offer_bounds (hx : Feasible Q x) (i : I) (b : I → Bid r k) :
    Bounded (offers x i b) ∧ ∀ t, 0 ≤ offers x i b t := by
  refine ⟨fun t => ?_,fun t => ((hx (update b i t)).1 i).1⟩
  simpa only [offers, update_self] using ((hx (update b i t)).1 i).2

theorem interim_bounds (F : Prior I (Bid r k)) (hx : Feasible Q x) (i : I) :
    Bounded (F.interim x i) ∧ ∀ t, 0 ≤ F.interim x i t := by
  refine ⟨fun t => ?_, F.interim_nonneg (fun b j => ((hx b).1 j).1) i⟩
  calc
    _ ≤ ∑ b, F.prob b * level t.2 := sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left ((offer_bounds hx i b).1 t) (F.prob_pos b).le
    _ = _ := by rw [← sum_mul, F.prob_sum, one_mul]

/-- For any feasible rule under independent draws, a report no higher than the true capacity has expected gross value equal to the value of its mean quantity, and its expected charge subtracts linearly. -/
theorem payoff_eq (F : Prior I (Bid r k)) (hx : Feasible Q x) (p : Rule I (Bid r k))
    (i : I) (t s : Bid r k) (h : s.2 ≤ t.2) :
    payoff F x p i t s = value t (F.interim x i s) - F.interim p i s := by
  have he (b : I → Bid r k) : value t (offers x i b s) = level t.1 * offers x i b s :=
    value_eq (offer_bounds hx i b).1 h
  rw [value_eq (interim_bounds F hx i).1 h]
  simp only [payoff, he, mul_sub, sum_sub_distrib, Prior.interim, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Under independent draws and feasibility, interim truthfulness and voluntary participation mean exactly that honest expected utility beats every permitted lie and the zero outside option. -/
theorem interim_iff (hx : Feasible Q x) :
    BIC F x p ∧ InterimIR F x p ↔
      (∀ i t s, s.2 ≤ t.2 → payoff F x p i t s ≤ payoff F x p i t t) ∧
      ∀ i t, 0 ≤ payoff F x p i t t := by
  constructor
  · rintro ⟨ht,hr⟩
    constructor
    · intro i t s h
      rw [payoff_eq F hx p i t s h, payoff_eq F hx p i t t le_rfl]
      exact ht i t s h
    intro i t
    rw [payoff_eq F hx p i t t le_rfl]
    exact hr i t
  rintro ⟨ht,hr⟩
  constructor
  · intro i t s h
    specialize ht i t s h
    rw [payoff_eq F hx p i t s h, payoff_eq F hx p i t t le_rfl] at ht
    exact ht
  intro i t
  specialize hr i t
  rw [payoff_eq F hx p i t t le_rfl] at hr
  exact hr

omit [Fintype I] in
theorem offers_charges (x : Rule I (Bid r k)) (i : I) (b : I → Bid r k) :
    offers (charges x) i b = tariff (offers x i b) := by
  funext t
  change tariff (offers x i (update b i t)) (update b i t i) = _
  rw [offers_update, update_self]

/-- For independent bidders with positive probabilities on the finite value and capacity grid,
averaging the tariff charges from any quantity rule gives the tariff applied to each bidder’s
interim quantities. -/
theorem interim_charges (F : Prior I (Bid r k)) (x : Rule I (Bid r k)) (i : I) :
    F.interim (charges x) i = tariff (F.interim x i) := by
  funext t
  obtain ⟨v,j⟩ := t
  simp only [Prior.interim, offers_charges, tariff_eq, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [sum_comm]

/-- For finite independent positive joint laws, the total expected revenue from the normalized profile charges equals expected conditional virtual surplus. -/
theorem expected_identity (F : Prior I (Bid r k)) (x : Rule I (Bid r k)) :
    F.expected (charges x) = F.weighted (scores F) x := by
  rw [F.expected_eq, F.weighted_eq]
  apply sum_congr rfl
  intro i _
  rw [interim_charges]
  exact revenue_identity (F.pos i) _

/-- For finitely many independent risk-neutral bidders with full support on finite grids of
private integer unit values and capacities starting at 1 and quasilinear payoffs up to true
capacity, nonnegative deliveries within supply and reported capacity yield at most expected
conditional virtual surplus in revenue if each bidder passes the interim one-step downward value
checks and value 1 gets at least zero expected payoff at each capacity (6.5.12). -/
theorem expected_bound (hx : Feasible Q x)
    (hd : ∀ i, HDown (F.interim x i) (F.interim p i))
    (hp : ∀ i j, F.interim p i (0,j) ≤ F.interim x i (0,j)) :
    F.expected p ≤ F.weighted (scores F) x := by
  rw [F.expected_eq, F.weighted_eq]
  exact sum_le_sum fun i _ =>
    revenue_bound (F.pos i) (interim_bounds F hx i).1 (hd i) (hp i)

private theorem bottoms (ha : Bounded (F.interim x i))
    (hv : VDown (F.interim x i) (F.interim p i))
    (h0 : F.interim p i (0,0) ≤ F.interim x i (0,0)) (j : Fin (k + 1)) :
    F.interim p i (0,j) ≤ F.interim x i (0,j) := by
  induction j using Fin.induction with
  | zero => exact h0
  | succ j ih =>
    have h := hv 0 j
    rw [prefers_iff ha j.castSucc_le_succ, level_zero, one_mul, one_mul] at h
    linarith

/-- The downward relaxation with the dummy outside option at (1,1) already enforces lowest-value participation at each capacity. -/
def Downward (F : Prior I (Bid r k)) (x p : Rule I (Bid r k)) :=
  ∀ i, HDown (F.interim x i) (F.interim p i) ∧ VDown (F.interim x i) (F.interim p i) ∧
    F.interim p i (0,0) ≤ F.interim x i (0,0)

theorem downward_of_bic (hx : Feasible Q x) (ht : BIC F x p) (hr : InterimIR F x p) :
    Downward F x p :=
  fun i => ⟨fun _ _ => ht i _ _ le_rfl, fun _ j => ht i _ _ j.castSucc_le_succ,
    first_participation (interim_bounds F hx i).1 (hr i) _⟩

structure Optimum (F : Prior I (Bid r k)) (Q : ℝ) (x p : Rule I (Bid r k)) : Prop where
  feasible : Feasible Q x
  monotone : ∀ i, Monotone (F.interim x i)
  dominant : ∀ i b, Truthful (offers x i b) (offers p i b)
  voluntary : ∀ i b, Voluntary (offers x i b) (offers p i b)
  bic : BIC F x p
  ir : InterimIR F x p
  relaxed : ∀ y z, Feasible Q y → Downward F y z → F.expected z ≤ F.expected p

/-- The optimum for the downward relaxation beats every feasible Bayesian truthful and interim-voluntary competitor, with no restriction on the competitor's monotonicity. -/
theorem Optimum.best (h : Optimum F Q x p) (y z : Rule I (Bid r k))
    (hy : Feasible Q y) (ht : BIC F y z) (hr : InterimIR F y z) :
    F.expected z ≤ F.expected p :=
  h.relaxed y z hy (downward_of_bic hy ht hr)

/-- For finitely many independent bidders with full support on finite grids of private integer
unit values and capacities starting at 1, risk-neutral quasilinear payoffs up to capacity and no
overstating capacity, if each bidder’s conditional virtual values never fall in either coordinate,
allocating nonnegative divisible supply by descending nonnegative scores with envelope charges and
ties settled by higher value, higher capacity then equal shares is dominant-strategy truthful,
ex-post voluntary and revenue-maximizing even against feasible rules facing only adjacent downward
checks on both coordinates and interim participation at zero for type (1, 1) (6.5.11). -/
theorem optimal (F : Prior I (Bid r k)) (hq : 0 ≤ Q) (h : ∀ i, Monotone (scores F i)) :
    Optimum F Q (allocate Q (scores F)) (charges (allocate Q (scores F))) := by
  have hf := feasible hq (scores F)
  have im := interim_monotone F Q h
  have ex (i : I) (b : I → Bid r k) := tariff_implements (offer_bounds hf i b).1
    (offer_bounds hf i b).2 (allocate_monotone Q h i b)
  have it (i : I) := tariff_implements (interim_bounds F hf i).1 (interim_bounds F hf i).2 (im i)
  refine ⟨hf,im,?_,?_,?_,?_,?_⟩
  · intro i b
    rw [offers_charges]
    exact (ex i b).1
  · intro i b
    rw [offers_charges]
    exact (ex i b).2.1
  · intro i
    rw [interim_charges]
    exact (it i).1
  · intro i
    rw [interim_charges]
    exact (it i).2.1
  intro y z hy hz
  have init (i : I) := bottoms (interim_bounds F hy i).1 (hz i).2.1 (hz i).2.2
  rw [expected_identity]
  exact (expected_bound hy (fun i => (hz i).1) init).trans (weighted_best F hq _ hy)

end
end Vohra.Capacity
