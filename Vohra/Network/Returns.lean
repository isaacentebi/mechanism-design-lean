module

public import Vohra.Network.Duality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Page 32, Example 3. Holding cash has gross factor one.
All gross factors used on the path must be strictly positive. -/
namespace Vohra.Network.Returns
open Quiver Flow
noncomputable section

variable {V : Type} [Quiver.{0} V] {s t : V} {f : V → V → ℝ}

def charge (f : V → V → ℝ) (i j : V) := -Real.log (f i j)

/-- If each allowed ordered pair in a directed network has a positive gross return factor
and its cost is minus the natural logarithm of that factor, the product of factors along
any finite walk is the exponential of minus its total cost. -/
theorem compound (pos : ∀ ⦃i j⦄, (i ⟶ j) → 0 < f i j) (p : Path s t) :
    p.weightOfEPs f = Real.exp (-(cost (charge f) p)) := by
  induction p with
  | nil => simp [Path.weightOfEPs_nil]
  | cons p e ih =>
    rw [Path.weightOfEPs_cons, cost_cons, charge, neg_add, neg_neg,
      Real.exp_add, Real.exp_log (pos e), ih]

/-- When each allowed ordered pair in a directed network costs minus the natural logarithm
of its positive gross return factor, exponentiating a finite walk’s total cost gives the
reciprocal of its compounded factor. -/
theorem reciprocal (pos : ∀ ⦃i j⦄, (i ⟶ j) → 0 < f i j) (p : Path s t) :
    Real.exp (cost (charge f) p) = (p.weightOfEPs f)⁻¹ := by
  rw [compound pos, Real.exp_neg, inv_inv]

/-- For cash earning zero interest, the absolute value of minus the natural logarithm of
the gross factor is zero, whereas the reciprocal of the factor is one. -/
theorem cash_counterexample : |-(Real.log 1)| ≠ (1:ℝ)⁻¹ := by simp

/-- If every allowed ordered pair in a directed network costs minus the natural logarithm
of its positive gross return factor, one finite walk costs no more than another between the
same endpoints exactly when it yields at least as large a compounded factor. -/
theorem cost_iff (pos : ∀ ⦃i j⦄, (i ⟶ j) → 0 < f i j) (p q : Path s t) :
    cost (charge f) p ≤ cost (charge f) q ↔ q.weightOfEPs f ≤ p.weightOfEPs f := by
  rw [compound pos p, compound pos q, Real.exp_le_exp, neg_le_neg_iff]

private theorem advances {time : V → ℕ} (forward : ∀ ⦃i j⦄, (i ⟶ j) → time i < time j)
    (p : Path s t) : time s ≤ time t := by
  induction p with
  | nil => exact le_rfl
  | cons _ e ih => exact ih.trans (forward e).le

/-- In any directed network with nonnegative integer dates increasing strictly along every
arc, every finite closed walk has nonnegative cost for every choice of real costs per
ordered pair. -/
theorem acyclic {time : V → ℕ} (forward : ∀ ⦃i j⦄, (i ⟶ j) → time i < time j)
    (w : V → V → ℝ) : NoNegative w := by
  intro i p
  cases p with
  | nil => simp
  | cons p e => exact ((forward e).not_ge (advances forward p)).elim

/-- In Example 3, if a finite network has strictly increasing nonnegative integer dates
along arcs, a reachable horizon and a positive gross factor per allowed ordered pair, a
simple route maximizes compounded return and sending one unit along it minimizes total cost
among nonnegative real unit flows without capacities when each arc costs minus the natural
logarithm of its factor. -/
theorem best_strategy [Fintype V] [DecidableEq V] {time : V → ℕ}
    (forward : ∀ ⦃i j⦄, (i ⟶ j) → time i < time j)
    (pos : ∀ ⦃i j⦄, (i ⟶ j) → 0 < f i j) (route : Nonempty (Path s t)) :
    ∃ p : Path s t, p.vertices.Nodup ∧ (∀ q : Path s t, q.weightOfEPs f ≤ p.weightOfEPs f) ∧
      incidence (forget p) ∈ unitPoly (arcs V) s t ∧
      ∀ x ∈ unitPoly (arcs V) s t, expense (charge f) (incidence (forget p)) ≤ expense (charge f) x := by
  obtain ⟨p, _, nd, hu, feasible, tight, price, best, _⟩ :=
    strong_duality (acyclic forward (charge f)) route
  refine ⟨p, nd, fun q => (cost_iff pos p q).mp (tight.trans_le (hu.bound q)),
    feasible, fun x hx => price.trans_le (best x hx)⟩

end
end Vohra.Network.Returns
