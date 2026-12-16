module

public import Vohra.Capacity.Paths
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Section 6.5.2, pp. 156–159. When f is a joint law, the sum of its
j-th column is the probability of capacity j. Subtract the cumulative
mass from that column total to obtain the upper tail. -/

namespace Vohra.Capacity
open Optimal Finset
noncomputable section

variable {r k : ℕ} {A P f : Menu r k}

def mass (f : Menu r k) (j : Fin (k + 1)) := ∑ i, f (i,j)

def cumulative (f : Menu r k) (t : Bid r k) := ∑ i with i ≤ t.1, f (i,t.2)

def score (f : Menu r k) (t : Bid r k) :=
  level t.1 - tailMass (column f t.2) t.1 / f t

theorem score_eq (f : Menu r k) (i : Fin (r + 1)) (j : Fin (k + 1)) :
    score f (i,j) = virtual (column f j) level i := by
  unfold score virtual
  rcases (le_next i).eq_or_lt with he | h
  · have hz : tailMass (column f j) i = 0 := by
      apply sum_eq_zero
      intro a ha
      exact ((lt_next (mem_filter.mp ha).2).ne he).elim
    simp [hz]
  rw [level_step h, one_mul]
  rfl

/-- With joint type weights, the virtual value subtracts the mass above this value at the same capacity divided by the joint weight of this type. -/
theorem score_joint (f : Menu r k) (t : Bid r k) :
    score f t = level t.1 - (mass f t.2 - cumulative f t) / f t := by
  have h := sum_filter_add_sum_filter_not univ (fun i => t.1 < i) (column f t.2)
  simp only [not_lt] at h
  have e : tailMass (column f t.2) t.1 = mass f t.2 - cumulative f t :=
    eq_sub_of_add_eq h
  rw [score, e]

/-- With positive joint type masses, normalizing both the cumulative and point mass within each capacity gives the usual conditional virtual value. -/
theorem score_conditional (hf : ∀ t, 0 < f t) (t : Bid r k) :
    score f t = level t.1 - (1 - cumulative f t / mass f t.2) / (f t / mass f t.2) := by
  have hm : 0 < mass f t.2 := sum_pos (fun i _ => hf (i,t.2)) univ_nonempty
  rw [score_joint]
  have hp := hf t
  field_simp

/-- If the ratio of upper column mass to own mass is nonincreasing in both coordinates, the conditional virtual value is nondecreasing. -/
theorem regular_of_hazard
    (h : Antitone (fun t => tailMass (column f t.2) t.1 / f t)) :
    Monotone (score f) := by
  intro s t hst
  exact sub_le_sub (level_strict.monotone hst.1) (h hst)

/-- For independent value and capacity components, any positive capacity law works when the value's tail-to-mass ratio is nonincreasing. -/
theorem independent_regular {g : Fin (r + 1) → ℝ} {a : Fin (k + 1) → ℝ}
    (ha : ∀ j, 0 < a j) (h : Antitone (fun i => tailMass g i / g i)) :
    Monotone (score (fun t : Bid r k => g t.1 * a t.2)) := by
  apply regular_of_hazard
  intro s t hst
  simp only [tailMass, column, ← sum_mul, mul_div_mul_right _ _ (ha _).ne']
  exact h hst.1

/-- On finite grids of integer unit values and capacities starting at 1 with positive joint
weights, any quantity table gives the same weighted total for discrete envelope charges as for
quantities times conditional virtual values, which count only higher values at the same capacity
in the upper tail. -/
theorem revenue_identity (hf : ∀ t, 0 < f t) (A : Menu r k) :
    ∑ t, f t * tariff A t = ∑ t, f t * score f t * A t := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro j _
  simp only [score_eq]
  exact virtual_identity (f := column f j) (fun i => hf (i,j)) level (column A j)

/-- On finite grids of private integer unit values and capacities starting at 1 with positive
joint weights, risk-neutral quasilinear payoffs up to true capacity and interim quantities at most
reported capacity, deterring one-step value understatements and giving value 1 at least zero
payoff at each capacity bounds weighted revenue by conditional virtual surplus even when
quantities fall (6.5.12). -/
theorem revenue_bound (hf : ∀ t, 0 < f t) (ha : Bounded A)
    (hd : HDown A P) (h0 : ∀ j, P (0,j) ≤ A (0,j)) :
    ∑ t, f t * P t ≤ ∑ t, f t * score f t * A t := by
  rw [← revenue_identity hf]
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (tariff_upper ha hd h0 t) (hf t).le

/-- On finite grids of private integer unit values and capacities starting at 1 with positive
joint weights and risk-neutral quasilinear payoffs up to true capacity, for any fixed nonnegative
interim quantities within reported capacity, the largest weighted payment under only one-step
downward value checks and participation at zero equals virtual surplus computed using only higher
values at the same capacity in each upper tail (6.63). -/
theorem relaxed_optimum (hf : ∀ t, 0 < f t) (ha : Bounded A) (hn : ∀ t, 0 ≤ A t) :
    IsGreatest {z : ℝ | ∃ P, HDown A P ∧ Voluntary A P ∧ z = ∑ t, f t * P t}
      (∑ t, f t * score f t * A t) := by
  refine ⟨⟨tariff A, fun i j => (tariff_bind ha i j).ge,
    tariff_voluntary ha hn, (revenue_identity hf A).symm⟩, ?_⟩
  rintro _ ⟨P,hd,hp,rfl⟩
  exact revenue_bound hf ha hd (first_participation ha hp)

/-- On finite grids of private integer unit values and capacities starting at 1 with positive
joint weights, risk-neutral quasilinear payoffs up to true capacity and interim quantities within
reported capacity that never fall in either coordinate, maximizing weighted revenue subject only
to one-step downward checks on both coordinates and participation at zero for type (1, 1) uniquely
fixes every charge at its discrete envelope price (6.5.10). -/
theorem unique_maximizer (hf : ∀ t, 0 < f t) (ha : Bounded A)
    (hm : Monotone A) (hh : HDown A P) (hv : VDown A P) (h0 : P (0,0) ≤ A (0,0))
    (opt : ∀ p, HDown A p → VDown A p → p (0,0) ≤ A (0,0) →
      ∑ t, f t * p t ≤ ∑ t, f t * P t) : P = tariff A := by
  have hc : ∀ i, Monotone (fun j => A (i,j)) := fun _ _ _ h => hm ⟨le_rfl,h⟩
  have ub := downward_bound ha hc ⟨hh,hv⟩ h0
  have h := grid_iff.mp (tariff_potential ha hc)
  have he := opt _ h.1 h.2 (tariff_bottom _ _).le
  funext t
  apply le_antisymm (ub t)
  by_contra! hlt
  exact (not_lt.mpr he) (sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (ub a) (hf a).le)
    ⟨t,mem_univ _,mul_lt_mul_of_pos_left hlt (hf t)⟩)

end
end Vohra.Capacity
